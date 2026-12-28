import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1578fe)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xfe17c2781f) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1be33c4f85f)) (.fork (leaf 0x19e2444788b) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1de33c6588f)) (.fork (leaf 0x108a0f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x102145) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1a631c61883)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1d239c72869)) (.fork (leaf 0x17a2844e895) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x640a813024043084)) (.fork (leaf 0x1622bc568a9) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1822f45d8ad)) (.fork (leaf 0xd219422825) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1aa2644a893) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf21d439855) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1762bc558a3) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x19e3346588b)) (.fork (leaf 0xf61bc3584b) (leaf 0xced96242))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1de33c5786f)) (.fork (leaf 0x14227c4e821) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x20220438841) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xee19c1b827)) (.fork (leaf 0x1ea2d459835) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 62 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1822e45a8a9)) (.fork (leaf 0xe619431823) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1ea394718c5)) (.fork (leaf 0x16224447889) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xf61cc31833) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x107147) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1d21a433849) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1e23b4668ad)) (.fork (leaf 0x17e2844f88f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c23646b859)) (.fork (leaf 0x1021f43a85d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xba1540e815)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xd219c31847) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ce38c63867)) (.fork (leaf 0x1ae27c4b893) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1111d3)) (.fork (leaf 0x1ea1d432835) (leaf 0x12b826))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x5)) (.fork (leaf 0x1622bc4782f) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfa1b43582d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1e634c59873)) (.fork (leaf 0x1c22844e821) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ba3546685d)) (.fork (leaf 0x19623c45883) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1a233c2884f)) (.fork (leaf 0x17e2e45b897) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2bb)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xd619c32863) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e6394718c3)) (.fork (leaf 0x19e27c4780f) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x1be33c4784f)) (.fork (leaf 0xea1cc31833) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1aa334648c5)) (.fork (leaf 0xd219c32829) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1ee35c69857)) (.fork (leaf 0xfe1ec3986b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1322240c809)) (.fork (leaf 0x1e22c457891) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1ca19422825) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1b635c698c3)) (.fork (leaf 0xf21d432855) (leaf 0x12a824))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x2023fc7c881)) (.fork (leaf 0x15a2ac4682d) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1da3346588d)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1c22844f821) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1ba36c6689d)) (.fork (leaf 0x15224444809) (leaf 0x106605262))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xee1cc1b833)) (.fork (leaf 0x17a2d452835) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(start h 5 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 128 [127, 124, 64] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xe61ac31823) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ea394628a5)) (.fork (leaf 0x16625449883) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e234467851)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1d22e454889) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1d232463889)) (.fork (leaf 0xde1b435863) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1e23bc738af)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1b235464859)) (.fork (leaf 0x1021fc3b86f) (leaf 0x130830))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1422741081d)) (.fork (leaf 0x1762dc59893) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x2023045f8b9)) (.fork (leaf 0xee19c31827) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1422644a889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ba3646a895)) (.fork (leaf 0xfe1dc39837) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xe615429843) (leaf 0x6a054)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1a233c6384f)) (.fork (leaf 0x1de1bc35867) (leaf 0x12589a))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16629c51883) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x19a2744888d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x10915d) (leaf 0xde1ac33863)) (.fork (leaf 0x17e2dc4b837) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(bitC h 45 0 4 (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2b3)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1021842e859) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e639c728e3)) (.fork (leaf 0x15e27c4788b) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1be33c6384f)) (.fork (leaf 0xee1d439833) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1aa324628c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x11e80c))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f23a4738a9)) (.fork (leaf 0x17a2844e81d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1b235c69857)) (.fork (leaf 0x1021e434859) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x12620c09803)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xda19422825) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1aa25449815) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b635469893)) (.fork (leaf 0xea1cc32835) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x2023fc778bf)) (.fork (leaf 0x1622b45582d) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b633c6588b)) (.fork (leaf 0xf61ac2582b) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023c4768d1)) (.fork (leaf 0x1822844f891) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1c23746d89d)) (.fork (leaf 0x14624c41803) (leaf 0x1318b2))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1622b41882d)) (.fork (leaf 0x17a2e45a835) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(start h 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1f22e45a899)) (.fork (leaf 0x1c61ac33863) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1a224446889) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1a233c66891)) (.fork (leaf 0x1e61ec39833) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1d22a453889) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ce35c638c3)) (.fork (leaf 0xf21a432829) (leaf 0x120810))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1be27c4b81f) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f23646b859)) (.fork (leaf 0x1021fc3d877) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xbe15c0f817)) (.fork (leaf 0x1762d459893) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xd219c23827) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ee39c63867)) (.fork (leaf 0x13225c4a889) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1aa34c62895)) (.fork (leaf 0xf21dc33857) (leaf 0xf15db256))) (.fork (.fork (leaf 0xae15429843) (leaf 0x4e01c)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xe21bc3582f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15629451883) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x15a2744688b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x20238440861)) (.fork (leaf 0x16e2cc53837) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1722dc54839)) (.fork (leaf 0xe61ac32863) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ce38c51863)) (.fork (leaf 0x11018f) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1e61ec3b873) (leaf 0x12781e))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1aa33462845)) (.fork (leaf 0x1d21c434867) (leaf 0x11f80e))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1f23a472869)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ae31c4b857)) (.fork (leaf 0x10a17b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x13a2340e80d)) (.fork (leaf 0x1822c456831) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x390360680ca18822024) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x16e27c4c897) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1e636c698c3)) (.fork (leaf 0xfa1d432835) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x2023f478881)) (.fork (leaf 0x1da2f45682d) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1da3446688d)) (.fork (leaf 0xe21b43582d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1822844e891) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1c23746a89d)) (.fork (leaf 0x1922a444809) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xbe15c27847)) (.fork (leaf 0x1ea2d452835) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1ca19431845) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1a62cc49883) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1a233464851)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x15e2b45588b) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d234464889)) (.fork (leaf 0xda1ac3184b) (leaf 0x121892))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1de39c678af)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x2022043e861) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x15a29416825)) (.fork (leaf 0x1e62dc59893) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x2023045c8a1)) (.fork (leaf 0x1ce1dc33827) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1b22844c889) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1dc33857) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x79072)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1de3446788f)) (.fork (leaf 0xfe1bc3382f) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1c62cc51883) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x19a2744680d) (leaf 0x10de14426))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x2023f44087d)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 30] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x18c7112ae)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1021842f85d) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x2023846e8a1)) (.fork (leaf 0x19e27c4888f) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x19e32c4784f)) (.fork (leaf 0x1021c434851) (leaf 0x12689c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1f23d4728d5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1c634c61883)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1e23a473869)) (.fork (leaf 0x1ba2844e88d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1021e43a859) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xb215422815) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1622bc56831) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1ca1a432825) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1aa2744a893) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1b6354698c3)) (.fork (leaf 0xfa1d439855) (leaf 0x1298a2))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1762bc5582b) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b63346588b)) (.fork (leaf 0xf61ac3184b) (leaf 0x122814))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2023c4778d1)) (.fork (leaf 0x1c22844f899) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x14622c41803) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xda1ac1682b)) (.fork (leaf 0x17a2e45a895) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 62 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xd619c31843) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x14224446889) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1c2344678cd)) (.fork (leaf 0xf61cc29833) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1622a453889) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1d21c434865) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1da394668ad)) (.fork (leaf 0x13e25c4781f) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b235c64859)) (.fork (leaf 0x1021f42e83d) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xea1541a815)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xee1a433827) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b235469895)) (.fork (leaf 0xf21dc39857) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xe214427811) (leaf 0x7)) (.fork (leaf 0x1de2bc558a7) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xe21bc35867) (leaf 0x124898))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1101a1) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ba3344e85d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xea1cc2a853)) (.fork (leaf 0x1722dc53897) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2bf)) (leaf 0x1822e45b839)) (.fork (leaf 0xce19431843) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1e639c718c3)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1e61d439853) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ca354648c5)) (.fork (leaf 0xe21a433849) (leaf 0xc4581300))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1e23a472869)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee37c6b857)) (.fork (leaf 0x102a03) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x19222424809)) (.fork (leaf 0x1e22c457831) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17a2d45689d)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11a804))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1d239c63867)) (.fork (leaf 0x13e2644b893) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1b635c69893)) (.fork (leaf 0xf21d42a835) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x2023fc70881)) (.fork (leaf 0x17a2c45688d) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1da374688cd)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x123896))) (.fork (.fork (leaf 0x10a13f) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1c22844e899) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1fa3746d89d)) (.fork (leaf 0x15226444809) (leaf 0x107607262))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x20230440841)) (.fork (leaf 0x1ea2f45a835) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(start h 7 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xda19431845) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ca31452865)) (.fork (leaf 0x16625c49883) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1c2344668c9)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023e47a8e9)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d232462889)) (.fork (leaf 0xde1b43584b) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f23646a859)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x7a0d416825)) (.fork (leaf 0x1762dc59833) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x2023045e8b9)) (.fork (leaf 0x1ce1dc37867) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1b22644a889) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ea3646a895)) (.fork (leaf 0xee1cc33837) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x73066)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1be3446788f)) (.fork (leaf 0xfe1bc3582f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1662ac51883) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10d613424))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x2023c440871)) (.fork (leaf 0x1ee2dc53837) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2b7)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1021842c851) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ce394718a3)) (.fork (leaf 0x19e2bc4788b) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1de37c6788f)) (.fork (leaf 0xf61d439833) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16e2a4538a3) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ca334628c3)) (.fork (leaf 0xf21a433865) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1d239c64869)) (.fork (leaf 0x13a2544681d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1b235c4b857)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x18620c21803)) (.fork (leaf 0x1822c457891) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1ca1d432845) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1de3a473867)) (.fork (leaf 0x1aa2744c895) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e6354698c3)) (.fork (leaf 0xea1cc2a835) (leaf 0xeadce252))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x15a2ac5282d) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1ba334658c5)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x14227c48821) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x18628c41803) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x720dc1a833)) (.fork (leaf 0x1722d44a835) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(start h 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x17e2f45d8ab)) (.fork (leaf 0xe619c31823) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ea3b472865)) (.fork (leaf 0x1a22c448889) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1a233c64851)) (.fork (leaf 0x1e61cc31833) (leaf 0x128820))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1d22a452889) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1ce33c63847)) (.fork (leaf 0x1d21a432849) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x10e1ed)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1021fc3d85f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xee15c1b817)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1ce1a433827) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1722644b889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ea35469855)) (.fork (leaf 0xfe1dc39867) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xae15429813) (leaf 0x5702e)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1be344678c7)) (.fork (leaf 0xde1ac3384f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1c629451883) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1c237c6789f)) (.fork (leaf 0x19a2b44688b) (leaf 0x10c611266))) (.fork (.fork (leaf 0x10315d) (leaf 0xda1ac32863)) (.fork (leaf 0x17e2dc53837) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 93 [94, 95, 85] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(bitC h 45 0 1 (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1722dc4c839)) (.fork (leaf 0xd619431823) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1d2394718c5)) (.fork (leaf 0x12223c46889) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1e61dc39853) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x101147) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x19e324638c3)) (.fork (leaf 0xf21a433829) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1d239454869)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021f43d86d) (leaf 0x12f82e))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xde13c1780f)) (.fork (leaf 0x1e22c456831) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3a43c86b0d41a630849052)) (.fork (leaf 0xea1942a835) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xc214427849) (leaf 0x2023e470881)) (.fork (leaf 0x1622bc558a7) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xda1ac3282d) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ee3cc59873)) (.fork (leaf 0x14227448821) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x15623445883) (leaf 0x10960b414))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xee19c2b847)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40880d) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ca1b434865) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x13a2644a893) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e234466891)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x110a1f)) (.fork (leaf 0x1762b45588b) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x19e334658c3)) (.fork (leaf 0xf61b43582b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1de39c5786f)) (.fork (leaf 0x14227c4e891) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x2022043c861) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x7e0dc17827)) (.fork (leaf 0x1e62ec59893) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x11d88a))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1d239c728c9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xee19c2b837) (leaf 0x12d82a))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x610a212422843084)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1a233c4784f)) (.fork (leaf 0x1de1bc3382f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x10f18d) (leaf 0x10e615428))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 70] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x18bf102ae)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x10aa13) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x2023846f8dd)) (.fork (leaf 0x15e27c4888f) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1de33c6584f)) (.fork (leaf 0x1021c436851) (leaf 0x12681c))) (.fork (.fork (leaf 0x103145) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1a632c61883)) (.fork (leaf 0x398370680ce18823026) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1e23a4738c9)) (.fork (leaf 0x17a2844e88d) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021e43b839) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622bc56891) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1822f45d89d)) (.fork (leaf 0x1ca1a432845) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x16a2744a893) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ae35469893)) (.fork (leaf 0xf21d439835) (leaf 0x129822))) (.fork (.fork (leaf 0x10114b) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1762bc5588b) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b6334658c3)) (.fork (leaf 0xf61bc3582b) (leaf 0xcf597242))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023c4778e9)) (.fork (leaf 0x1822844f899) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x12622c41803) (leaf 0x103e00260))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x620bc1682b)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 62 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1822e45a899)) (.fork (leaf 0xe61ac33863) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ca38c62865)) (.fork (leaf 0x1a224447889) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1a233c668c9)) (.fork (leaf 0x1e61ec39863) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x10c147) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x15229c52889) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1d21a433829) (leaf 0xc758730c))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x14227c4781f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1021f43685d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x13a2540e815)) (.fork (leaf 0x16e2d459893) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1ce1bc34867) (leaf 0x11b806))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ce38c53867)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xf21dc39867) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xc214427811) (leaf 0x85)) (.fork (leaf 0x15e2ac5388f) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfa1b43282d) (leaf 0x124818))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x340380600a113826048020) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fa3746689d)) (.fork (leaf 0x1962ac45883) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xb215c2a853)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2bd)) (leaf 0x1822e45b899)) (.fork (leaf 0xe619c32863) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1e6394718a3)) (.fork (leaf 0x19e2bc4780f) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1de33c4784f)) (.fork (leaf 0x1e61d439863) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d21a433865) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1e23a4728a9)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x1ae34c4b857)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x15222414809)) (.fork (leaf 0x1622bc48831) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17a2ec4e83d)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1ee3a473867)) (.fork (leaf 0x1aa2744a815) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf21d432835) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x2023fc78881)) (.fork (leaf 0x1da2b45582d) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1ba344668c5)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x123816))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1822844e899) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1ba36c6685d)) (.fork (leaf 0x19224444809) (leaf 0x106e06262))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1722dc1c837)) (.fork (leaf 0x17a2d44a835) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(start h 6 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 94 [93, 78, 30] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xd219431845) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ea39462865)) (.fork (leaf 0x1a625449883) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1a233c48851)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023e47b8b9)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a232462889)) (.fork (leaf 0xf61bc3686b) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x17a1041e82d) (leaf 0x1e23bc678af)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23646a899)) (.fork (leaf 0x1021fc3b83f) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x14227c1081f)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x2023045f8a1)) (.fork (leaf 0x1ce19c31827) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1722644a889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1b235462895)) (.fork (leaf 0xee1cc33857) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xe615429813) (leaf 0x72064)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1de37c688cf)) (.fork (leaf 0xfe1bc3584f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1c629c51883) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1be36c6b89f)) (.fork (leaf 0x19a2b44888d) (leaf 0x10d613266))) (.fork (.fork (leaf 0x10c15d) (leaf 0xf61cc35863)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 94] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(bitC h 45 0 5 (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2b5)) (leaf 0x1722dc5a899)) (.fork (leaf 0x1021842e821) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ce394718c3)) (.fork (leaf 0x19e27c4788b) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x19e31c4784f)) (.fork (leaf 0x1e61dc3a873) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1aa334628c3)) (.fork (leaf 0xe21a433865) (leaf 0x11e88c))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1f23a473869)) (.fork (leaf 0x17a2744a88d) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1be3646b857)) (.fork (leaf 0x1021e42c839) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x14620c11803)) (.fork (leaf 0x1622bc54831) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1ca1b432845) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1de3a4738a7)) (.fork (leaf 0x16a2744c895) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1b635469853)) (.fork (leaf 0x1ea1d439865) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1da2b4558a5) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03806c0900a) (leaf 0x1b633c6584b)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xd159b244))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1c22844f891) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x18624c41803) (leaf 0x105603262))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ea2e45a895) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(start h 2 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 9, 5, 29, 45, 77] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1722d44c839)) (.fork (leaf 0xe619c31843) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1a228448889) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1a233c66851)) (.fork (leaf 0xe618c29833) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1722a452889) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1d21e434865) (leaf 0x120890))) (.fork (.fork (leaf 0x104139) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021fc3d86f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x13e25c0f817)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1ce1a433847) (leaf 0xb956b236))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1422644b889) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ea35469895)) (.fork (leaf 0xf21dc2b837) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x4f01e)) (.fork (leaf 0x1de2bc5582f) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1a233c6588f)) (.fork (leaf 0xfe1bc35867) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xa611421803) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16629451883) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1c237c6d89f)) (.fork (leaf 0x19a2744688b) (leaf 0x133836))) (.fork (.fork (leaf 0x2b83703e0600ba1682601c) (leaf 0xd219c32863)) (.fork (leaf 0x17e2dc53897) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 38, 62, 14, 110] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1f22e45b899)) (.fork (leaf 0xd619431843) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1da3a4728e3)) (.fork (leaf 0x11218f) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xee1cc31833) (leaf 0x12789e))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ca33462845)) (.fork (leaf 0xf21a433849) (leaf 0x11f88e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1d239464869)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021f43d875) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1622b448831) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1822fc5d89f)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xb5563234))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1de39c71867)) (.fork (leaf 0x1ae27c4c897) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1e636c69893)) (.fork (leaf 0xfa1d42a835) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023e478881)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1da3746688d)) (.fork (leaf 0xfa1b435865) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1c22844e891) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1c23746689d)) (.fork (leaf 0x11e23445883) (leaf 0x10960b264))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xde19c27847)) (.fork (leaf 0x1ea2d44a835) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xda1a432845) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x720d419825) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1c234466891)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x10ea1b)) (.fork (leaf 0x1762b4558a3) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xf61b43584b) (leaf 0xcd593242))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1de39c6786f)) (.fork (leaf 0x14227c4e899) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x2022043c871) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xea1941a825)) (.fork (leaf 0x1e62ec598a3) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x202304588a1)) (.fork (leaf 0x1ce19c23827) (leaf 0x11d80a))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1b22e44c889) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfe1dc2b837) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xba15429845) (leaf 0x2102202402803004)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1de3446784f)) (.fork (leaf 0xde19c2782f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1be35c6789f)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x10e615266))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x2023fc4087f)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x18ff1862e)) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1021842f851) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19e2bc4888f) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1be33c6388f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1422744681d) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b235c69897)) (.fork (leaf 0x1021e43a839) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x11620c05803)) (.fork (leaf 0x1822c4578a9) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1ca1d436865) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1d239c718c7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xea1cc32855) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x2023fc778df)) (.fork (leaf 0x1622b45588d) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b633c658c3)) (.fork (leaf 0xf61ac3182b) (leaf 0x122894))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x2023c4768e9)) (.fork (leaf 0x14227c4c821) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1c23746d8cd)) (.fork (leaf 0x18622c41803) (leaf 0x131832))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 63 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1722d454839)) (.fork (leaf 0xd619c31823) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1da3a472865)) (.fork (leaf 0x16224446889) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e2344678cd)) (.fork (leaf 0x1e61ec39853) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1722a453889) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ce33c638c3)) (.fork (leaf 0xf21a432849) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1da3946686d)) (.fork (leaf 0x17e27c4b81f) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f23646b899)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1762d4598a3) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1ce1dc34867) (leaf 0xb8569236))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1de39c53867)) (.fork (leaf 0x16e27c4b817) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b235469855)) (.fork (leaf 0xf21dc39837) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x87)) (.fork (leaf 0x15e2ac5382f) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe21bc3584f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x14e29451883) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x19a2444688b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xee1cc2b853)) (.fork (leaf 0x1ee2e45b897) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x63e)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xce19431823) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1e639c718a3)) (.fork (leaf 0x10d18f) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf61dc39833) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ca354668c5)) (.fork (leaf 0xe21a433829) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1f23a4728a9)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1be35c4b857)) (.fork (leaf 0x104a07) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1622b454831) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xb4561234))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1d239c53867)) (.fork (leaf 0x16e2644b893) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b635c69853)) (.fork (leaf 0xfa1d432855) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x2023fc60881)) (.fork (leaf 0x17a2b44682d) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1ba3446688d)) (.fork (leaf 0xe21b435865) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1422744c821) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ba36c4e85d)) (.fork (leaf 0x19226444809) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xea1942a845)) (.fork (leaf 0x16a2944a835) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(finish h)⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xca18c22825) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1a625c49883) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e2344668c9)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023e4748b9)) (.fork (leaf 0x1762bc568ab) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b234464889)) (.fork (leaf 0xf61b435863) (leaf 0x121812))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1fe3bc738af)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1b23544c859)) (.fork (leaf 0x2022043f861) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xda19416825)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x2023045e8a1)) (.fork (leaf 0x1ce1bc33847) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1722844c889) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1aa3144a855)) (.fork (leaf 0xee1cc2b837) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x7506a)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1be3446784f)) (.fork (leaf 0xde1ac2782f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1c62ac51883) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1be36c6789f)) (.fork (leaf 0x15a2744680d) (leaf 0x10de14266))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x2023e440879)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(filled h 52 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2b9)) (leaf 0x1722dc5a839)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ce39471863)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1de37c6784f)) (.fork (leaf 0x1e61ec3a873) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ca354628c3)) (.fork (leaf 0xd219c32849) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1d239c54869)) (.fork (leaf 0x17a2744681d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ee35c698c7)) (.fork (leaf 0xfa1ec3986b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12222408809)) (.fork (leaf 0x1822c457831) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1ca1d432825) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e635469893)) (.fork (leaf 0x1ea1d439835) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x2023fc7e881)) (.fork (leaf 0x17a2b45582d) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x19a32c6288d)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xd259d338))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee3d479873)) (.fork (leaf 0x1822844f821) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x13224444809) (leaf 0x105e04406))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xea1cc1a833)) (.fork (leaf 0x17a2d452895) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(start h 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x17a2ec598ab)) (.fork (leaf 0xe61ac31843) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1da39452865)) (.fork (leaf 0x12e25449883) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c234467851)) (.fork (leaf 0x1e61cc29833) (leaf 0x1288a0))) (.fork (.fork (leaf 0xb212422809) (leaf 0x112a23)) (.fork (leaf 0x1722c454889) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1a232463889)) (.fork (leaf 0x1d21a432829) (leaf 0xca58d240))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1e23bc738cf)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c23646a859)) (.fork (leaf 0x1021fc3d83f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x4207c0e81b)) (.fork (leaf 0x1762dc598a3) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xee1bc33863) (leaf 0xba56d236))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1b22644b889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1aa34c4a855)) (.fork (leaf 0xfe1dc39857) (leaf 0x12c828))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x5d03a)) (.fork (leaf 0x15e29c4782f) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1a233c6388f)) (.fork (leaf 0xde1ac3382f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x15629c51883) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x19a2344580d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x10815d) (leaf 0xea1cc32863)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 93 [94, 89, 85] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f22e45b839)) (.fork (leaf 0x1c61ac32863) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1da39471865)) (.fork (leaf 0x14224447889) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1e61dc39833) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x104147) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16e2bc53827) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d21e434867) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1e23b4728cd)) (.fork (leaf 0x14227c4b88f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1021f43d85d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x7a0d40e815)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14d8ea)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xb6565234))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ee39c71867)) (.fork (leaf 0x16e27c4b893) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x10f1d3)) (.fork (leaf 0x1ea1d432855) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xe214427849) (leaf 0x2023c460881)) (.fork (leaf 0x1de2c4578ab) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1da1b435865) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1e638c69873)) (.fork (leaf 0x1822844e821) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ba3546689d)) (.fork (leaf 0x15623c45883) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xde1ac2784b)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1822f45d8b5)) (.fork (leaf 0xea1a432825) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x16a2644a893) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1a233448851)) (.fork (leaf 0xf21d439865) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1762b45582b) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b633c668cb)) (.fork (leaf 0xde1ac3184b) (leaf 0xce595242))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1c22844f89d) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x20220438861) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xde19c17827)) (.fork (leaf 0x16a2cc4a835) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1a631461883)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1d239c728a9)) (.fork (leaf 0x1422744a88d) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ee1dc33857) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xea15429815) (leaf 0x2402803004003004)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x19e32c6388f)) (.fork (leaf 0xfe1bc2782f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1ea3cc72875)) (.fork (leaf 0x16a2b4528a3) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fe37c6789f)) (.fork (leaf 0x15e2444788b) (leaf 0x134838))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd4e4fb89bc86a324944938b84869f22b45ba4343914a24521a0c45917ae116a19bc18d09de081a19ac917186e2452199cb69109a0c8a198c48317ba1212197c95313de270a196c86310690cae3d98b210ff10ca64ac81e6864f1ecc5bc43258a6a2de2191cb6913a21a4a190cb7308aa1174057848f03d10c760c6847c86371c643b94309878a0f040f4430580122ad458d8b4c86032de45798b1305e50bfe48c8c3312390bce5758b7885e3285450b81e685df24a449181ea85db1a5c5b442eb8efa30643bb42e9825e04c40f442e78a620b8e1bb837503c90b861b9837103c90b7e803901684d709ac73042dd84d6397a16dc26b1cb90b661358e5a8437086c6bd42d7843635e216ac21b1aed0b4e10d8d7485a3086c6b94245848a35b2165c2451ad50b0e1228d68857709146b342ab848a3592125c24b1a9d0aa61258d4c8547092c6a5429f8496352214dc24b1a8d0a5e0058d3e84af095c676429584ae33aa147c25719d10a1e12b8ce6848f091c666424f849e32f2142c24f197509461288cae84830944656421d993e08741208c9085070874646428196ca0c6a13fcb6105fd09f64dd8c3b137d09ee4a989ef137109e63be8c070ef509de36486cb170909d64498a7d117501e603c81e484e304945b5426f9ce622b473a426b9caa000472b4259900e2024405880d03d624ec49e8b8484a7021c03f424d998a331c04bc09716e1092e6a181f71a8909166b08d630e3d08f66a88bb91aa5086e6b781fb1ae108166978d2d1a062ec4682400b99e2002c12a82571a52081466e8ced19fa002c12b82471a5208146958d111a26340c6828cf919d6096466d42059a3634646698bab19a9002e135826f04ae33bc12a8ce104a633441278cc3049a086c11e82450496081400590152026314a005c00b18c108161028c6e8497092c63c4245848a321a11ec23d192d086e10d8ca6849b093465a426f99e23402135c25704aa091c68a8d171a0634146788cfd19da337c12ccccd198a2e8c663421d843a31ec0f78c7c843b087463f425799c607e46724255848e094c667424784aa095c1238241043a32846518c9b191e32446458c7f028a31f212bc251196109561278cbe84a7094c128824d1965094e1278cc084a332a40018caa849f32dc0fa8cb8849b086c1238ca4843708f410d8c94847b091411e8c84848b092c1228c768497092c126901320223142126c00b18bd092e1028c6c848f086c1208c92843708f410d8c82847b091411e8c74848b09141239011201e313a123c00b18b909161028c6a8483086c10e8c80843708f410d8c72847b08f4120900f201a3132120c00b18b508f61028c68843b086c638821d047a402c8048c48847b002c62b421d840a319210dc21b043a40348058c4a843b002c62c421b98ce08165b28c6280172d8462a400980122fec005420380122fe4005420180122fdc00541ff80122fd400541fd80122fa4005400780122f540054005800a2e5400341fb800a2e4c00341f9800a2e440034003800a2e3c003400180022e3400141f780022e2c00141f580022e2400141ef80022e1c00141eb96ce2d8c5c041e996ca2d845bf41e796c62d9c5be41e596c22d945bd41d580162d5c00441d380162d5400441d180162d4c00441cf80162d3c00441cd967e002a0e5cb3300150726564800a838f281400541c39166001a0d4c8b1000d069e4578006834b221400141a39102000a0d0c8770015067e43a800a833b1cc4003419b8e5e001a0ccc729000d065e3928006832b1ba400141938cee001a0c8c673000d063e3388006830719b4003417f8cd6001a0bbc669000d05be31b800282c718d400141618c66000a0afc62f00050576316800682b718ac00341598c52001a0abc627000d053e31080068293177c00141478bba000a0a2c5db0005050e00385d9000904fe00385d7000904b600385d50009047e00385d30009046e00385d10009046600185cd0001044e00185cb0001044600185c90001043e00185c70001042600185c50001041e00185c30001041600485bb0015040e2d7800881ff16b400440ed8b360022075c58b001103a6281800881cf103400440e5880e0022071c33700090386198800481bb0cbc00240d9865a001206ac32b0009033e1948004819b0c9400240cb85e60002061c2f1000103061778000817f0bb400040bd85d6000205dc2e9000102e61738000816f0b7400440b5834e0012059c1a5000902c60d18004815f068400240ad833e001204dc19d000902560cd8004812706640024083832e001203ec195000901ee0b1800080f30584000407782be000203ac15d000101c60ab800080df030c002406d817e0012035c0bd000901a605d800480cf02e40024065816e0012031c0b500090186058800480bf01f4000405d80f6000202dc07900010166038800480ab01bc002404f80da0012024c06900090116033800480870194002404180c6001201ec05f000900ce0198000806300c4000402f805e0002016c02d000100ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x121c5ba4485890a2dd2241c48316e91856001807289a7134c5bb44cd899a2dda268c4d116ed133e2678b768c2307dc37d42e5800e0b9226ac4d516ed180651e8b728bfb28fc5b945fb94822dca2fbc203168117ce5758b788bdf00245a645e595c62de22f1c83916dd178651b8b728bbf2bb45bc45dd95d22de22edcae516f1048e0918b6a824304845b545338a662de22ecc6b316d5175e0fa863a8bab1abc5b545d38d6a2daa2e8c83b16dd16d63588b6a893720d45b7449590622dba151c0090b690a3e24a849b17050946151828f1a6e34e46978d2d040a17441478d37040a34b46978d390d82346c68f8d0919e209422e8cb69026e346468f8d0919e20942147c28f0ba2174c1478cf104a2342c67982870b06093414282410b3a0a0c6448b991915174e1478d051a1233c412845d19a06342467882508b9f2dbc4198c1f106d173619d833d03c9172e4dc8c39137d16965bb85a509a117266d887851b65171e4fb88bf1239171620e81e4866f01640218336824f049c5b545c383de230430685e48b3b167464e43a187423f6a2e0c3a11fb10a3e1478d24849b093466445838b06335a133c2631776099a2dfcdff101e38022decdff102a38022ddc36707fe1ab409145b993a212ac4dd88c503cd16de47285f9007e2da22d9c793044e07ac00281e88b6338ec1b38e388b5f38346ff8bd31c0116b6762892b1d8d16ae5b480f1175e03ba2d4c8631061169646589b889e32aec2788b748b470c5c24345a193d226e22cfc3e9065209f2240caf915e62e121eecb7907062e145798ae886cf2dbc43342978cca1aba138c3dd16f1095638e8772849712045ba424783de1792122cb73091a0d02095cb6b04e22ea4095423d87860efc5c1421b9d8a0d9c763400b847a167c10d8245049e357c125800b19e2091c67c8297040a3432005c297040a09546888d27001635022cfc1b71b1108f66cd8d990b3e08f46c5459f849e356c16582d7055306dc6c3424f8552167c1478d27049e0954689459f9a7a0a3c6918d191a3634ec6978bb31a590a3e1278d0f19e2094610e8cf4849f08741238cfa843b0a3c2cf85a1049e09442ce821c8b430934665459f8b0633622cecc990c26326a2cdce47000e39222ccce81000a3a0a2cace8f11963a422c9c59316d63d1c1ff8f448b273d145008f468b1b16345b98fad154e3eaa2c6cfab09be3eb21d0c3a11fae153c7ea43a196e60e8214acff704063fe212bcfff0012400212ac24719fe095c2c1825519b9091e14a858d049a091a2c6c58319b506de6be8d7f036e2dda137ce7504de2dd418c8e728b17023c5b845898652079c46389b88b0f2dcc20883208b0b1c7442e8800854f37fc1538e008b07334c0558cd48af734b469786dd0dae07aa195c71d10ba0caa2bcc8c513a217ac46f437996f22bac576895906f10e6e2fa89d1073515c60fc81e88ad7106c17c845e8acf27442fa88c311bd1566188833b05e91266405880905dd065e7c684991f1d05763bb819702ba07aa0cbc773032e1dda2abc86d0e2e1dca2aac54f16e514de29b8b788aa72dac43186ae819f0ec406783b68a9f2bfc2a78b788aa32dac358817f0a971af40f54543845608b40f245418d322da229fc1af0a6b05cc10481de8a3b08b403f41cd96e6137420d8454838f123c24881e88343071c0d081cd17091426218842f03c9141e26c84e11705141649c893f03d505fe5b586b102fe1aba281c547083214f2280ca3916e513fe14681e889fb024407844f99f1a2a047c744e384c22e7c13244df89be2dda265c17506810cfe19f84d0898b2ddc2698bdf099912fe2438bbf09010eb61b583ac896f27a44fa8b84873b15dc1ce44b592b626e2194c95b065112ce3d887af0963230c0f344ab92b2230c4dd44a992b626ea1d0c3a116e1129e38e8b7488d313b423444a596de217c3d9883688f72134419447990362e1223aca83150e2e12239c6810d7105de5b486bb02ee1a62238c2ef11c111be6db8dcc852337fc1488e0088db27dc4e24469862e0d6a224cb750e361122094c12916d511965b78737107511865bb842309da10fa227c8ab15720cd21efc41307bd1136277843e87072c541c143f193a20fc2225cb7516421c543fc88010cbe0674224cb7516420bc4223ca6f186629ca222c7010df511065bb84cb17da133a21fc4cb16ed10f67df81ff1f810fde4e883f682ef05dc0c786b88877106429d44399e2a0f1c78b44339f1a3e3c5468a8f03d5105e164812a881b04ac5b5440b86d614d2092cb6b174e0492055c0ab0cce2daa204cee91df9101e7a881fd1ea50fbe7f083ee880b2f9429c4403883214ca1fbc8bf06a50fce41b8b6e87e322fc4de420184023faa1f7c2011fd10e961d28b7087db29ec53c8b8487d72c6c5898b8487bf151c29d43dd8a762f3c29843d794e22dd21e6c6b318061ad217ec2fd07990f56404880287a32c6c4348b4c879b226c5b943af96ea29b46238a70875b151c29a43ab8a9a08bc29b43a98f4e1bea1d3c54d0a6d0e1e5958386874b0e4c5eb839487473e342498f8e87433f542af8fd6873f247c603891c873b08bc29e439b91be30dc46e42019fca08047f3439993a20d4a1c5c7bd0f76079a1c4c2f115c50e1e38e87f887072c745c243798f721edc0f343718d262da21abc8bf065d0d564018c290ff5) (ReplayFast.packedGroup 6 0x1c8e05580a90ba9111e2238b7482bb245448c81a702b91c8639e873b03cd1c3e2f682468e1700e427e464b82d6062420742ed96d2211c35d864b13a20bb20c9c18303261762382c73b08890f5638a83d48df707ac17788a1123d1be65b985fb0bfa224c38481ea8def271c4e783ec8deb282c50681e68de7223431746f18cb2202c2c0c80318361ffa2a7c54f0a8e177210bc5770b021792109c213042e0c22377ca7d14fe07aa376c41f0822108c5b98afd0bb51bae2a6854f0bb5171620d85c489fb2da415a84fc8dd32c845ba46e796e21b542af808d07491b9618a82f487bf0f7c5bc46e182ea077a1d5c3ab16f11b7e11b823503c91b6e17c82f48db3216c41f861c8dab08241068308836306c424a42c185821872369c187081d10ae216842b03c91b460eb8bc303b11b3e0f0855f841208340f444bf897e2dd22a7c54f0abe2dca1f4c3e916e11b2e0488b708d93284450981e68d7f0d4440882ee8d6f06940d186228d6b3c8479184391e123bac77a46b396de1cdc42285e28d632dbc3a184948d5f0a9412e456996ea12342b484868d5b2da407c8ba101e51aae5ba857d031611f2354cf6d1f051a9e7b68f7e85ab3d8479e82d48d433c64795469f9de23c2a34ecef11e091a6e7658ee08d333a8475a42bb9d423aea142c28505751a5e7028e188d2b381470f4693869237ba327cddb1bdd16ce6ed8df485a30b446e641b7836e36a22cdcd8f1b5116660db8da28b2f363c6d145958b1a166c703458d869216646f84349869216546ee434985a216346e742d185560b446dc4073803600740018b6b05d20134094834900e50aae0db82ab1b49094e0fa801305c2094a0dbc29b036e36422c1c78b043e16ca224cb6f0e86218c41843a98e8228340fb87190e060ea221ec1110212112218fcb3d0dc90b7e2cb831e843b0874327424d843a347c12685831a690a6e10e829b05be34821d0c43d074116762ce83a08c9310f4324468f8b3a1922346cf8b1f351a2e7c48f9a8d0f3e2c7cc46859f123e62341cf671ef11a067b38f768cff3cd416d467d9e263c9a33dcf111e4d19e67898f248cef3c4479246759dd23bfa339cec11dad19c67618ed68cdf3b0c76c466d84de3ab2135ce2504d519ae713826a8cd337f470846679bf6384232bcdfd1c25194e6ea8de68017002c6e246518016370a327cd1f05350876327821d19ed193e6798d0a84af3fbc12b42d79fda095a165cfef1fe50aa67f68ff2849f093c6d64283849e36aa005c24f001636ba128c2831b25093e32782a905ae0b2c128824f1ab9193e1418d968c9b0a0c6ca42579fe2095a100cfe304010e867e983a08c933f441d045c19f9e17022d8cfcd0b8110f67d4843c8b3b3e9c21e44299f4a10a22c9cfa308510b767d082dc85b73d0c16d42d99e820b62203cf3f080e164c7a54407880e3d5a137ce7104dd0b4e73782d2858739b416142bb9cd20aea135ce3704d50a7e71a829e850f38cc14342859c5e0a122cdcded0b3337642cacdcb0b1b36d4168cda1055706dc6c6429b9a6609320dbc583036e0b441558d551a620a6a0dbc1b71b01160e68e82df99e6341a120cc8b04810a56644824084af0b7c12b82951ff9095e12b900485bf0b7c2c182951ff5160e12b9002887b10f47de858d1f6510f621e8fc6885310a47dd858d1f6110a621e8fc485bb0b747dc858d1f5d0b7621e8fc285b70b6c2c98f4e85b7101c7ad42d985b2164c7a642d9880e3d6216ac2d50b263d2216ac4071ea909be16a82d904de39fa16cc5991d190b562ca8e9a85a70b4c16a826f1cf90b562cc8e8a85a7165474c42c385860b4c1378e7a85a7166474442c38b2a3a5a15dc2bb058609bc73c42c38b323a1a15dc5951d2909ae13582bb0b62391215dc59b1ca50a7e16e829f0b62390a14fc59b1ca10a1e16d82870b623902143c59b1c9d0a1616c82850b6238fa142c59b1c990a0e14182d504a235641614283836e3612126c24d05a60aec14f8d56849b06dc6c14241850e160c126828504820a0c2ce441f88522dd420f8a0f16e5191e7da84f11f6d191650987030f5a18421ffca0107fe2daa173cb790ae60b9a28ec1f5014614720b2c1f70372061c0b246418002231c453888680ff07d4042807e8c7b2dbc43188308b472dd42b985a28ab300042ac463b83ea031c051807e899720c45b7443b96f2151c21d43ad875a2de2222c1f708890f465b984910995002600483d084eb001413a46398f16087c6978d2d0d8e1b042d9814b16d118de1db8bdd077118d61dd8ba9076918ce0ed8bb503b90496092812886830d045b94631906a2dba062c1f9018914e629c8b788a6314c45bc453b8a762de223ec47d16e90e3e1c78b708c5f000444341ff83fe2b2a316ca3b16e518ae5368b748c5329d45ba462794de2dd2312c0051175188e5358b748b4f29cc5ba42038406169a07ac0f516d118863498b688c3f1a545b4461d906e2dba30dc83316dd0c164fa830485eb000417a445588aa2dca207c1f702c90e361c68b7087230e445b8439387262dc21cbc39716e107f60fe840e872b0e545b8461983f61cca30bc1f500fd03be0778b6881f303e45b440f181e22da2079c0f316d103de07b8b68806b07bc01a4339800a0ce222ec45d16e5114e2298b7288b311645b9445788ae2dca22dc45b16e511fe23f8b74890f))) (q (ReplayFast.packedGroup 6 0x214c159816b081d214e0488b6910a60c22374c1f716de245c57e88471096103c49686e916d22bbc19484490d620c2411e8b6b06ce024c041813305c924be3948494856713645b7871f00e20a2611e82210566078401d8b6913a2211c1328289053a21744008adb04f90f661ec8506920f143c2918529125e2dbc49886510366241a498cb6f03ee16e42e7492f81222da4429830886672da42fa83329203217435846e986122404374492d881e28245ba81810611247635881e6922f059c18449078572241a489c20d0c651fce3f98b68921b2174359490782d601222dcc7bd15c202442dc8b689207211442581da90a72dbc3d98b6f0366059c20780930b9e211c4298264920306040d9840e843f36c46d9821f044e07a247fc3fb0d7702a41d8454b8d76152a47ec1d90136076a2e9cb6b0b6a303c2e948fb917e27444de40ad84be02b4131424b8e3e1c7412548f98c1e16d2477c133026a2e0a457c0e303d1100e5bc854708050e265bc8b21071120be102829b10d634621c6cb71105e0e32447cb71012222bc2ae882f97c60e3a414cb7106d61e662a6838e8f2f27dc4dc464793a60ffc4e1459985fa225431742958b320a54417459996e60a547c3868d11461e62168c6471b3a2da44148d050b3211bc44282d08cff0a543cc459d852a1672326c7970cfd0b56447879705a90b7614a82dc880f1e5c20345958c8e1932142c7d305090b0e3e982c28483191c12085951c3d0b4e3e982d28cdb1f4c33642838c8e0a0a128c64704a106de1208647036d093e323824e8d27191c12086928b1b191c120858c91d30904323859891bb090432385951c31236e323824105a10aae323824105550a6e323824105350816323824104090d263238241069237d2329c00b0ca51a3e14a868e87430a541d04649852a1922214c2950851164e14a85928d07223c3414681911e1a0216cc79705b10b6e3cb8f3705b523664478f62917b223c7b242fd85fa2dc20c5c18b081d22ee4ad89b891730c541d848b796e607a40e382fb08ad01260ec804903bd16a62d48b6e916b2dac08f86030aa10d3e5ba81eb0dde22841eb431986320d3a07bc0f7172e03d20ddcb7709ee06ec21f48b38c1e2ae448a48b19bfe0a9470043d387960f4c5c148af96e202442ae838c915b2c8438e88008d8334bc3608d2c849b2dc477684390499228e7ca8f9709f23df47c0489f899a2fc4267489d93de27123fbc55d0fed226e75c8e9d1d49226614a8f87105a1a343248593112f08042d883ef11151fee3fd8c210ff1225645e88c103cd224654084a316e91946426809116d1002e32386510016208c6ce400b8506002a447cb771eba107c7af46479aa205ec6a942958c8e2dda120c24110522da42fc82948fa71f4c5b847979e763ce43cb89e516d1222e7fa82569113197c2eb48878c121c3a442c5c91b15220e5ba8317110313b423e487f807213740bc81d890fb2b7c56d862290f705bc2ea43df96f215cc1ef4879953a2a6c0f5487787ca0f9c5c146e184121b8243ac9d313751cc6412873103d121ce0558665076921c61ff89f3077521be18783c10c6921ae69781371a5906a60d485a690cf014c42dc039006915065b486bd0be21504604861e8a8315045b4485791ca239c2fc81d910ab2a9c26f8b728d8b0be436241c391c2070c46f46c586260bd21f1c0e307c607a20d4c1a90c451b0e36286c317091fa62be87e8907713742664839816607a241bc2ef03d6224c47347cd8f9a239a1b0c36103d120d6043863a89af135c5c148338f0207aa417cf870d1a1e64416cf951f2e0e8c7bd8f808fef02443fb449196ea06142488330905737fc40c8e00849b3bd410ecf091e39081610e8205049920a614a803f0481209e7528eb881e303d402280f0904b2dc404683c50749208e6d882111b6520860f4855f00761cca40fcb7504962f6c242481b9ede3e0240bcb6b01520482408c81d03d5053e12a871d029d20166d887931b651dee6eb8dde83371c44400819b0ef51fde0bc825e8feb152429e47f382622daa3f7cdff103a38023f6c17908b51fae388880303361dd23f4c31508f91f8604e80c48fbf2464618891a8fbb181448c47d79b621e2c6d947d39cc60bf473247979e720fa479d448d891a1e5a079c2e901e5053e0a7877a8f73201c3dc47cd980223923e5c60f16d51f0e404874e829734bc696814b02a207a23dfc61103cd1ee64068b848f5b3c3479040818102185a3cec4ed09a91e6e7c28f948f331a3c2c982010b620aa41f782d68f2f122c5c1478d901607aa3c2cddf1be51df6307844e8cbb202c32e87fe8ef32dac4fd8b6b0cca183c2ea45e78bce091a0cec711101220020ccc19d033220020acc8df02b2239a2a0c5f10d7a15023bbcb7709ba131232dcb6b0d76196c2ec47718bea2a9446f476f8cc2175a3a3c71d0cca2cac3fc4561909a1d1a2aac5610aa91db65b986ef0df11c8e39183b08ec321142324759939227541f6475783ce1ca412347518ae615fc2f2474f8e2a20023a5c47d07621c7c05583548e8f1cdc41e473f89e2133a399c1db176e0782398cb7105f60f041cb46bf8abe076a226c1af0899055617788170d7d054e0aa815317051cbe3a284948e5b125460e861c8e57196435d86b88bd717ac12347298e861d040f347278e8a1332392c1b303c9) (q (ReplayFast.packedGroup 6 0x2dbc42e876086c33dec2318f7c84373b14763821b06c11e765bb879d178a11824f6c00503d5148e4a385228e6b2dd439a84ed13cf0254243488196de1ecc4e647e181161f8239ac88116e91c0608481110e6a1c0438b872693cb2dd40c6894a8a0b3b142828ec693c71c6c308431d96ea13ec18e49e18ee217924efc5550a8e17ca3fecb19101a1ff23e9ce2b057238a2127c7d3049e27746d3424f849e36fa4eecdb11b662f2c6ce49db9dba3b6c1b78b708e4f1b243df45e18bc2310c28046cd8e4e2dba363c6c70d9a07aa05bc25f016e0982285c5550a1617ca213c22b084e062a4ecc091056a097c4ebcbcd04b9275601f82b503c127365b7885d0e8a12524e5c9d3128603741c7431d96ea15d418e45e7918a179a3cec4230f3918b60da86da84a7258c12945fd96e618b461685fc933302ac18c899907f60ec24e4c20f04162e0a4dbcd8b0b3636ec6de88231b3a165a2f7cb270bdd26d619489b89367024412f477186de2dc2214c88d0ee108667c88428842b085410c83089363254c4f989b8934337fc1508e00872b2dc41ca8ba5072d266e2ad82028cd32de42a485388caf19a432b8dff1c0237dc5e98dea917b2dcc57e8500831f187c0c786208e472de42ed8c290bbd1a0e68c8cf104091a062bb87228c9b193434142db85b61a0a161c2db0d010a1e14382c285070a0c6df47d3849e3702341c8bd0d050b4e45e8f7484df0b4c3e9826f1d5d25ae1698eaa92cf0b4c75442d99e660b6208dc11b134122d62e681e50b8a25aa443cb6f10c6174239cc739110d219e08d88b48db7032443340bd817a02e41c083ba889b11345bb46d98db22dba325c1ab0c95105620a83150db5094e00682528e5b01444cd45ed92aa1dba25ec9590979127e2f68966832f3e347c78197093d106e20d836905f2156232ac72d16dd18fe3d486550c7e175a2cdc5950b3526be5b5809d024d26b6212842703c926ae3d585da907b1ca441e49a98be223924d3c17904b9158642e87b30ac126962118b7493473cc416c49a196e61bbc384862c933f2dac0938b9b025126763268680933703240d6885a932713e45ba49918556236c23788231b390186030806304c509fe17e827e91b33c74203c8d91e5a101a4c7c84d13112636451849493172a547c7483380d601bc13147838f0620ca451c7b10f5e079a3f0c021003e006427f87e0827b008400f8d2f1a5a052c09e8b690d822daa445cb731ed23dbc7c3868d0d1e080444583ef0b62228c2c949898936309c30d490f921e3ac2081c10301fe049a350cec517c23b1a16ac6a105a9261e1b58b70930b2dbc24d8c270c35260e1b58b70930324b4258c8c5096114e65bc853317ce14e24bfc9f70c1e24624becb6f10b2210c30e497b96d627dc2ea49798ffe305c3fe40f781ee2da2132c36b16e101a612f806904c90f8e78a83e31e2d25de6f585bf12eb37cc704497396ea13bc2418bdd129125c62ae809104d120be5b48d05105d078e01d820d03c51f8617487e089ff0a2c27f44858a9a14f206ac47d01aa12124b7c95112aa079a2c3c9550cc6175a26dcb6f07161252147cb730aba0bec2c34135826604d414782e889af136c26b45af9c1e16bc6f58df292db1bbc2d343cd879a2daa4b5c31106d21b6a372c4250dc917a630687390bd2091a4b4c82b0fde07aa24fc49f1705259e39c85c292cb2da417c86ad12c7031c06481e492c322f47b9494f862e18d22fbc849154617da365c6cb128525360488b7092972dd4277847c92932dd42778484928f12845408b74928b2dc417d8916824304845d781229287274c1c9490d863218d2038c07116d207dc486832913a209f24a0c3b717b20ed249fc8c70f2d245e5b8839717420e42038c90d00e2143c293891692770bec0f4491783ee2dc42cf8b7101220e4a23dcb6f0e4211ea486c2bd0f662dba159c10f020e0acc5b7490190be1fe2454c9d31375212e05483b680e301c45b8452390f2000c0f442bd92022dba159c8450e42186a144c7b316422bba074c18908f9020e05580a9065501d6055832a80e3020c26180e90566163c2c8850f0a4614a403a807116de1eac2e7884716d200ec1444071857a2dbc038825f05721ecc2e742bd82d6103a03acb6f122e0af45b785cf0dd2212c03a890c857b0af4184462f915218ba49ccafd15dd245e3d582bd0611162613d89ef11921622157cb69029a0abc077428996de16e449987ab1206173a041c0e90566163c2c8850f0a4614a404184c90511113e4f7844e897b284448342bd82d2103c049826085132dbc49c87ab051216e45b787ab09790a2648b840f05120af249cc16b04be0ae45b787b30b9d24ce0b58931856a097a496c9d11375243648b840e920f230c379485386ca2e0a374cb6f0f5621142e745b98442089411e44bd96de217430e88470b72240a15ecb6f0f5601d442585ce810706cc268407580ea01c402481df01060c22075c2bd04bd03a6159858f0b22143c2918529097a03aa073c0e701d22e0a196c73706590fce4e9838e87b324345b7428996de2432075c4dd09b22dcc07584d902d6103c38f816b16de08f4156825f0f562174359828907e503ae48b840f0dd2098412f80eb01260ab41ec81e88dd32dbc3d586e90b9d16e601d8b688567163c2c8850f0a4614a448384bd16de07dc2dc85cf0ca2) (ReplayFast.packedGroup 6 0x5ec280412182422daa2ffc5ff16d50d3e6818b691b162dac68c86c11321050e0d586d2824302a41648120823f050c08f813f069d2d36256845c95cf3e1444c868d1ede3dac27c8ae69063217c41841db8416076a3ebc2d31f091a5e58886968b5f340c6c587d708de00142d74b4b863228c25a4ceb916692d1e15c85ce806f00dc3194a9d953a0a4470446db80720792341c68305361b6c6814b4583f607a231cc46f132218e46d84b43807607825a0ce21053d2cfe7c688911f1d2cf63cf88470c3922e62b981e505c622e259dcdbb15812ce640289688faf340c5b48d8b08de26443eb857a96530ddc594440b8a9a102a59bc5831b652cd67678ac4966707ec363427784ee1bba598c59708dd2cbe118823303c92b8e118852515c5237e01f88de91131e8c4444b29814a0ec2592cadd1f1d1c2638a8a7f0e12202430c426184c22ed41314b1d88de378258bc55f0c650a0606783b106320a02588c46f0c9d2c3e54e8e0908de22c410f4b0b8b820fba584cea71d712c1e7678ac51de92c161f58aee96072b1c0028968960336c46d9821f03f21e2a54ecde115392bfe002857a95d325847e58ae895f70a1c6f08e1d153b37ac4bb8df315392bde78488d895eb38741434af188de37846f948af877628444574aed86220ec2575cf0d0cfa1ad44ce89a30d0a2584574cf8515cf3e54572c593112d2b8e119852103ca0c4417a479b8d0a258433fc79b0cfd2b7625684af03d12b5e18c83b095ab17c447046e586ea1b920edc2b103b5267e04f899e8da708d436945598ab207922ffc0a90241179e2ff85e695a3218c2d48c2309352a9e5538b728d371a6434d4acd82422daa308c7170c21116622c8b7295972dbc3d38a429557306c5554ac99b3a23a456442478c1a091a564c46f110a2642555c11f027e2aaa10ccf951f02086444b478b8f161e4c0f5442782d6109a563cdff15063802555cb750dde18a422388a10e2a07aa545cdff1c112a06377871307ad294601b8aaa8fcf265c1c347e5950a2a2c5c243d58cbe0f52311c7e70fca188a2acc2e30ab116c62d883ee93b70ae430d45af9502294214ac5af052926465408cf11321222e2d7888a913316bc44c42d199e22a04168467f8b5e19fa34dc9db0d3509066788a81048119d64ed86748813276c20441b799e206da349ccf115021a4a2c6ccf115021632474ccf111d123766788a8111b9236e6788a8111b50aae67882aa840b33c4102446f950211ba1a4ca8119e20d22329ca810ca5002e540800b1baa37a2100c5af04010fbe2d783ee958b276c7724ac39502374a560ca811ba12af64ed8ee695770ab410581de955f1c6c3114aad8c162452555c047006914ce5bc853b17a214ca554cb750e2629fc524478d90121e32553c1790a9211524d7c2c5027226ba44bc5af0c92225a551c2911bd52a865bc827104620b8a54ece0b1bae193a4f0c36b13c12a6e1848b70952b02445b84a918afa2792547c29d17051a5634a828693572de457e89aa9513177462289e091f32dac4fb88f8950f038c05a81e88303197c537415d82fe05720b3c18102ce103a501c17914051a863508eb08b5f16bc5ba8fdd165a3f7a2d7cfdd0afe3f7a10acdf90b5d084e109821504792a0e15282a103d11b4e0b686d29503371c6e487b58f6a2dba366c41f0d99116622e8bbb08b129d62c982d30f35099e27f826694e7013c0f44a339e3a28ca538c9611f0929be46388c903cd29b66fb829f1c1a3882392c1b50e4929ae34b828494cf05b41a04a5d93a223144de45e9919217a252cc69d05a9295e450891a94ab0ee45d683ba94a333c410f813d1321293e6788b6b1a3621ac155482f90aa133a0b2c17102c90a6e678829b105d29364b38ebc8807151c20c840317a214ea3f6cb7309ba1fb2525c17913b10eae2bb836b0a9a0c945f983aa8f5327445b447a78f4e1ea40f34669883219a2467c09116d10a6e14d82050d82346a39cc8c50e71233647781530b6903a65ba842b062e03a2310c8cd119e1882524c3d7186a169a3a3c86d0e8d291e01f88e486432dcc0f482fb064124ee5b4813114451aee2be86ba867324ec184833903d123fe18b857d11fd29161e2809f0c6d290e5b788470b9d0ce60e3833894832dbc3d585ce947f02a45184a3d850e382470e4a3b809e01040914a3993a609f251bc36903c928d61b587d29467101c7b74a3187622f8c1d945df8bbe1792517c24d080d1f4e184886f076e027c0f4439782da1152035c38f00d60e5a143c7d3050d0a163e98284853f1f4c14f466b8fa619aa135c7d304d5114e5b9855d02f2114c5f58454945b0c5c1cf40f396d223f407945df984a177a514c30705e9289e1db83b507fe0c6448f42959ef62dd41698f85052a1a347b7867f1ed613e47ca4a2596ea0c5c2d1809508f905764fb815c840715141014a2396d200ec35646458e2e1912510c36f16e1287e5b787410c7928765bb842309a112ce46284b294372ddc2088a1989ba134250bc18d091128461dd80650761283e2b9857f0be5281e1b7827c940b2de44a985e480ff08cc1bb80a500fd1dee70685af0b7e1dea501c55d04bd28062aa8afd04bd22464a3889103d1137e26f8a1f08aa107e20f8b7693fb18242f545239122148a3bcc77910da2daa4f8c8c90c1a2452315cb750c46310c31547618f3e)))) (q (q (ReplayFast.packedGroup 6 0x1f963f28f8c97eb02144984bf185f6157a5f7cb6b1a3621ac4744bed96e610440e387ec9027204c0aa4beb96ee104427784d297d33a7453b46f3914e1bca4a5c4231295185e044861697cb211c2ae808f134f0ae44d34be3857205e40ec4b1f8f661792539c73311fa29ca502cb79163e28125b2c7710782245a551c309122d21fe1db83ff12291c0615a887e8d2b249c559891a850b34145b48b6b1a3621ac142458d9efa1c045ba4241853616546d38b3b0b2e11bc5b28dd70b1a0904551869497c31ed432a4bdf93421b4a49bc573062e11742e647b98f7224dc12c4bdd8aea0c925edc1c7061a121a498c17912610d76547835d10a5278e17889e297b3213430d46af819200d2045c08b0d5d2f5e1178dea97ab102433b4905920a06025e9c1af0abe081a480c62d03c9214e6ff8e01054e2b1c14e836310a503ae15c80ea8457228c4804165845605924a4cb75031a2522075c9d701d52f460d78a1a815f02bc12e4a19835e28625e6c9f30b952f2e1b385d0978f08c43254a2596ea15cc51245ff96d6015c16485fe97873e7c2c94bbf830a25225dec35b117e24ac473498b93163e3207cc08b01f115be2b78b8297772dd42b98882977308bc2bb832484ef29e453d8276976f08c411985cc8f4f21143d3861a81d32dd42b980e881b3033406c835a8bff2dac1fd85fe87df3c0412686b5080e0b641f74a85950a3e325dac5dd188e176a59cce09053d27b640c89ed150500de106803684b7096c12483248e4f1ca456846298c52306c1eb470d92ce2ce237ec70d0dfa1c9a35ecb690be21af430f4bb3906607a25cfc8bf0f3e2e7a278c4f116ed2ec65b48d05149d2ebe00d8019003a20825d6ced30ce92ea65bc84130ae60c92349c2850d262ea25d5c20506a6346a5d4c5bf14d52e9e2cb81a8953b10643bb41998ff206644004a779d6216b434d4199830606622abc7ef11622af20aec85d16d6183c2ab818102b9086e10d81f90a0925ee0d189148b4f228453b41a99bae37ac5608785153906662d381a9033207aa3e5c7cb12f52e965b58d1b0281117e26e81790aba117a31cc96900062b1a12bcb6b1a3218e2100c20104ad1e4e3c98774901321743cf88089747232c26649fb8cbe17523bec9fb0ef92e8645589fb116505fe307817e8bd718342f54b9f93ee217c37882ef0df6181417f4b9d9e3a0b625cdca9f14f217ea0aecb6b10c627dc0ae477390c61dca149c29305c92e664b58ebc92ef00ec319463b846e18ea101c2bf04052026388880912ed2e5e2848558972b0ea40f347bf8e521efa2f7c9f90bdd2e4e6088802972300e42d549078dea241c0f341419bd6375c6ce8d8b1a060a6c2cb8b690281109e0d98426873b15341b5839c828316bc3278140971f10245618b5c909715dc4254b7f8e52079c306885d04a90b5e5b580c716fd0aa615482d696fb2dd438e8b7c95572dd4555811e95432dbc3d588470b9d06065b5818112f50e9e1b583a685cf15cc55082e695cb0ac43564977900630440ce478992ee2bd2363cd2f0d8e34b23c3c7870f122e120a0ca6b105622c45728d2f1a5a15ec0a08005158d221e4238886971b08142cb4b399d7a2c3e7698ac2953b2a745878e0908de001459c42638a9a024413141539a5e054c6964b8b9d3a2cda5c4c72915112e1e1b5823d076d2e06504828896ff02940944b7d96ea2cac455862a95d72cb45754b659bae377c2d98a9c967b3c3c79042239b62088c6d94b37857616b459a42859bae16345358aa305092a3e6ff8e01054e2a3a572cd8b14d60a143f78abd966e36c2291cf8d0a463e3a3c5cdb10f1636ca380c2d311163e141d18f950d1a2b92074c013001e03a2129c013002a094a335c1190f6e1c02137c66b04dd09ae135826e8cdb19ac33642cb84d619b2100c20105950aa610082a88ceb2af433a4b2d957a3bea561cabd1df10a0e1418ac2849f093c561429f9c460a7a560cdbd158115fe2bf8b2d16e9289e4a08a2695a32d945b74a91967a2dba418c83116dd102e2058b7895132b445b74a4995222dd24feca8916f1100e2018b7887570eac5bc45998e8627f208dc12d02350a3e010801d051d108608981190b31050e21081428f5f29245ba407f818e01fa3b0c76116dd0cc61988b748e0b1ebc506871b0e0910561b48414950f01bc54347b1807604c4106804b0c290e1e3d8866310ba0e1a5bdc233010a097a5b6c0850c751b4e6978d2d0da6052a3f2c7e51f1d2406332890091bb0ae430d428591ba0a125b3c08f01892c965928f8c950b2a147c74b57965621745ab4b6590ba1e7c24a49af935e2daa143c17b04bd0906120828696c7151c29c4b619252181c4904b5f91de1ab25aec6771e1a267479089a31ef62dd45b98f6909f21e6a33fc6850cfd2d6e23785b291333dbc44c47738c121dca1f7c9611ede3e147c08f951f22164c1f74b59965619944368b578e3a1fea10ec21d05b12d5649d830883bb077c5cb81dc936f26dc5604ac59da22b125a9c85d09292d462df8e08969f0c3c31a4b3385de25fa594cd2f028234b231cc46f0c7236ca2e0cd2f1a5a2ccc0a543ef87420b7410085c105960fbc12b445d87f62ca222bcb7308ba2edc22b4ad795ae0f5a34bc6f10f8607aa31ccd8b0c7115c634b8284895f3e347c78433095e12b42b846d3800a1b1a360c73303c2) (q (ReplayFast.packedGroup 6 0x23c2eac3c5072504de2ea81370d712efe1ff85ca8c77021c31d4b6590be2ad42f74b5f96d60fec0914b33861a0c72582cf0f0cfa2674342868f040216c42c98f951f0a25844d18ae588723c82539c5550a9a17ca008c01700220b8c2bb83b0899b215426649e787fe26f24d9cb3b0b9226da4bbc74516dd259645f8b329273279c23e462f911a18ba48ecb6913a215023d2c31911560ed2179cb790f4a2c84179491994122dca481cb7517b607a2480cb75062e1cd245ecb75157218aa120c24115e90ede1ff89ef076d1c66458821e8e07025c04883328dcb2dd40f481c7177d0d0e4f783428ca30ae4328825e8d5f1eac49c45c3808a00f4091452981e20c22287cb7105f62d92260cb6b12c60794028812a8497274413e414596de026431e402d917e00b2099c09112661b82016cb710a52143c0168133125a2da415a8091015a098c29389bb0d96272c03786e50f2e2daa099cae112b625645b78b52820301fc37040f392ee07a2038c2b5136500b65b787ab117e170c5b7802d05fa03cc26e8855117e092c5b484bb178a136438c87ab028a14642c7859109822dc42e585cf00e20ffc15c803901921abc356813302022e1a2e1cb6b0f2e256444844c196e62b7c5b888bd0e060ca40f7807084972dcc4968adf098103ce5b787ab12022dbc3d585cf05722a845b486e90b862dac1258719028a149c28c852913a62dc4129886f0e4a22fc0388039019203ca480c27d12b2256c394885d0929170e4fb8b6f0f56287c22483290b95092e5b88b7504962dac2e1802d117e0bec26e81450a522a845b4871904a61c945b787ab0b9e1ba403882b9001e00e44b2812f14e5170e016824b16d62a845b4871905fa2dbc3d5814516e62bf41d48a090b9e212441f88bf173601c40f783290b422c12125cb6f0f56287c22489f70652172a038c24b0a4e143c28c852904a6170c0f283b700e20ffc04689bd13a60e4a320c2f103ce0ca432048fd9196134243ec08d01ed1c664f789530b951b96174814500e207a44b18a228dc3173448045e3835e1b822bcc8550b69132606e80cd10e113062bc88bd0e060ca204cc74509a1020604c8080872f2dcc26e8385872e2dca1a4cafd0d922bba125c09f014a092a016cb71070a132425d88cb15422da45b787ab028a149c28784c1005200c42f18385005a00c401484c911962a845b48b6f0f56149c287858f0b2225644ad8b65122e224439483c316d60d245aa82e905722f2c09545e395422da448b87970782178a260c5270a1e13044ac89171122170c5b545e396d62a845b485e317ee0ba22f1caa10d5a0ae452044c18a4e143c3cb8b6b0b86245a1c2cb71117e0e143cb8b6b15422da4293850f0982245a2e1c52904a60f14125455996d2032401c8b8311de2b92260c1450a522a845b482530e4a2dbc3d5858f0b220f141e1807112c6079401c8a510612173c5fb82b909b22d7a1a4cb6916de1eac3948348870b2a845b48b6f0f560514293850f0a52163c2c8895912b62dc448b88910e520f141e18b6b00e2094c4b1872503ca00e452883090693217435985e305721ab447e84d911dd09865ba8209041a157c187834884a70294129424b80e207920a2c24b028a2dd4372814517e616442c785190a1e149c130824b16e2030425d84c109920e1423e8487012a2dbc18485b915422da401d890314810e1648b8bf916d105165f985190a1e149c130824b070a156446580c100022dbc3d5889116d61c74041814507fe27bc1d841459572000425a8729028a0bc45ee455997e6143c293826104962dbc3d5800105ea0c6418a855912b62ae443e871910ba24720a2c5c3028a26f446b891897bb1eac0008c0517ba1efa448c9f711762fea3e7c9e9137915663e78559071e02445b847cf96d2274413e455993a609f21c2c017002200542ac438189ee2862125c26116e2149c287851917e6092c5b880b90a4e14641c28bf901222da2125cb6f0f56000445f8c07117e0be45b98afd01722dbc3d58c0307020f14604895b096a24b413d83ff16d20ec405580a90bae173c42e82b90f9e1f142d583550ffe00ec1258ad9112217f2604cb6f0f560004394885d0929301e5b589f711762fea602c7ab03ce1b2438187be97fb2154268485996de20fc42c861c90c321841824bfb980e2dba130cb7104c202445b489d116de000413e895b15c22d4a5fcc9d106ae0fdc31a8b6a84c30004293850f0a3214a45fd8b71000202e417b8b6f0f6609846048b6b17fa301445f827b0c6a0e04600892d12b62fe2602cc0503d12fee1c78bfb12b62b845fc4c09917e2dbc4fb84b5180f1ca431e4c0580de300e31a894306ad30065b482b5007616aa5fecb6f015a0ae43d985ce97f7274c13e4bf996de1ca442e849497ef2dbc3d585cf0dd20ae447e4bdd82f6073249acb7302f207323dccbdd16f109663dc893504b11e863d0861096fb377c6fc877a96a3007c00c809f06120eda524cb7515722df21b4c369062a18d2062c3c5013e04bc06246fd89ba05e42af81af03b91b8626e86e0897f042437e4349915e12fa120c29b0b2a369c59d8de106922d44120442596ea0c542128a488d770c5435d4b538e522d4a44bc593112d1d6e2fa8aa50eb51b063a2843e8b6b083401d86c084ef2dac37782770c0a16d24d4c9291351267e5b5812f133d) (ReplayFast.packedGroup 6 0x1bbc3118e011c1237cc6ef891d1bad1afe12482430da10fd64db82051a3627dc5bb89b7053634141028d1b017e01ec681896310da2dd4108851b0a56107c6c5825108322dcc1fa8039036a18b44598ba11572183c5558319121a2844395878b0762037459d81171b4e216c6ce82b509721afa1fac0bf165d0a766d38b3a8423084414d8d0507fe23ea108c0bf16de0ffc17e87b5136e1dbc1198b2f1c2a07bc57a885d174e0ad401c8211174e02fc03d89b7045e362c128824f1bca37ac6fb877b0f8208cc00586570a4211cc5bb8f9f084610643708df70ef609bc74e896715f508465b58b7708461c945ba871d053a22cc55c860f114e0a9c08887410636308c3bf821103c10a9e5b589fb03cd0a763da8b6b045e2ddc2118b7508322dcc15a885d07fe148420f8d8b07f20fd45db829d04921bc40ec8c4f10aa17ea14ecb771bd6362c2cd89b71bae06a46ef85971be6367470484f71bfe380415384cf053a141a627cd1916d629fc53e86ef0d8e219c6828990974f362c128824f001626dc6f28657045e37ac6fb877b0f8209bc2908473069e3a744b38b771f3e108c20c83fb15f73ca45b98a491e022cda3edcd9d174d1f0670a8b408bf717ec5b9476f845e385457d44739f9614b47e443ef8f821f6c2eb432d865a2dba1c7c021004600745b98547071d04de7808eed1dea3c3c57282c3049a0b644b0868707dd025e4aa876f012e057c4f982b908e603d44e988bf138903d65b4813701e917862f08b72957f346c1fb8d0494471d1450d49ff8c1e27fc55f833488db22fc236414d847a0c24158814d144503a65ba84fb01d1313668189909897043408a88b8989316e430a4a6d92ce37ac5364a979bee3832549ca93152e2e12623cb2916052d2675885ad16910f7e5bc836b07bd0a5e5b5886d052d310e5188b70988336c46d9878f0f2a2e124fec77106d627f261fc50907392cde5b88eed08722cda60ace9d12ce2cda5c7c0e310e52cde7b48eb10b5a3af43398b8e890b15cc242440596f215cc202418196d6217c0c04b05966e3bd2139c27304c51d6e4f783f08e0f1c1c3ad422b965608aa300cfcb160917ee2fd8c150c0130f64de8c4113752e3e7698b8e8a1715fc2854421942a229c2104b6396c62de261dc3291259163645f8352893b13c455844979346101c16d858c826b04d424b849d11dd30e605580a9169b2dac43187ca912b079c44a85ea95bb2dcc2a38add169a0d040ba81e8969b2dcc17d8b4c986f151c39845d596e202342ea4c35985a23822e3c9650b8e13c455c831912712eae14d8bab186727446824661805a2ad22f6ca0516e908667c2821888e727cc2f6866108e530c65ba84e50916120a617c4b1137930ae0a888f8927f068c49f4a4787a2305c0b8c02110f901a60b88017165e152403448e7948e239c42a86d0984f2dd427684230b4530961b583090779263642e898c9847079c0bd81790f7e28345b941839002060c3fc49ab96f228244d5493d8aba2dc2387c10709621c3a0ffc93d0f2207fa610c61300a6113a60fcb9f10be1f0a3fdcb770b9a10fa314c62916e90ed618783c10769129e2bf8573094e1fea32ec65d05dd306e33581e6983315cc1b5886e8bb70dac2ed4c1787a2035a095c04b025513d626e8bea866f0834025813100760cdc30a44e989d213d45c145298a520e4a3eec9290fb9304e307893918230c6419a4a2d863228b2606cb790a8e104c3dc45898212041c2c44bff8f6a2ffa605c407181310e478e4bff8a5a179239ec7b50f561fda387c73d0e1d2d9e0508b66871f2dcc20980d796e607a40e38bfe81a3034406b838e91cb17e44724c078afe15cc3154c0593ea23ea601c85d08c906ee5bb833d03752ad65bb84ef0846134a18dc60f15720c6a004cab500112f8e1648057040d2f765b984dd07a121f65b482e910fa07a25edc79717b3287c194400993fe00225e8cbdd11cd2f261948b788fef0ad43fb456f8aca15ba54dc17504120772355cb75062e1aaa4f1c235046e173209fc01f00321dc454d8940825b04fc096886b0d8e2daa4aec1e70c121d5a281c02d0a050a0e1418db1049e09446c58bc91b650dbe5b8836f12b9215e3e6885691b704244f1424191b609025a9cb5316dd0b9e1738b7897972f2c5b8481383aa204a4a5c94b16e90e061c08b76934f211c4d346f394161bca5dcc84d17c518be505862e8ca321143284b9b89de2f4250cca1916ed2e4e5ec8b6e910f2ee45bc45eb8e8617aa434c88716dd080e1f382028bdf21a42f743a7874e2de2298cb9b16e5062e2168235031510165bc84050a6118ee5ed8b6e86e70dcc31d4081818e0202062c08d018927b65c9880082cb10740b2498993122dba40ec81d13d92db61168b6c8c5b0cf43164b1f803a006410f447d8046007c10f40cb8182032c23e483988b620e40ef4079819600cc03c4ab196ee10fc5e284d48edb2dcc5048afd0ed907fe55881fe95af2c7c5bc47a78f4e2dba3d7c7af15ad2ed65da8b7897832dcc2ae8b7305f224d2241cb75090e2f04241499b89c2266a12fc089045a097a10ccb731ed208625ffc2fb08ad280e0bc855d13ae280a22fc41103d2071c17d845e84333dbc10c4bf98f562bf42f94839809220e210ccb751ef613e410c4bf782f627625eecbff11c52cce5998b7497b7126c61184949797))) (q (ReplayFast.packedGroup 6 0x232c060802913a22dbc42e87b5187a2a442e78e1505722bd45b88c1902b1030646589b716de00cc5bb84ef045e21743da8b2f0002030c06080bb13a2301406c85170a1a12ec24a827d187a2d4c4be85cf0c6a1d9c0b7885116e21b543fc8803126a18cc0e585f906a2045a06fc4d1143621545b98e1515222bd46eb8ddf1be63824029c9d1117e014a06ccb7709a6137442a8b7300a62cbc00b8deb1c2a2bd47048df31bbe375c55082e680a720ac3f78052817f2dbc42e8d8b0f6a22fc5d589b70ede02fc24a40cf93de23ea05fc76b0ebe36746d98b3080a70bbc56a8836806700cc5ba842316ed00ce02982df0066346410289b70ede06b45b78863017e2ddc1178419036a0d3c01c8d190a2214ac20f87b501b21bc425c8855048609240f0807b01be007401180ce81bf08146c5878b0b8211bc15585971a0a36742af81f110b6037c2ea410d80460074067caa316e101ee5b9889314fa17ea029c2df0066346410289b70ede0d3c01c81ad16de218c6c5859b1bae08bc6ef8e1516ee37ac57a81b51be601ec0d48e09003a001441582110d8e180c1558d0513ee1542019c2df00660324681829b136e1dbc5bb841916e6108c70a8af516d206b40868115004e00bc3da811d00a617c4521821080a706b416f8033005e03240138115021a385457a8d03053626dc3b78b77084610645b9811d13ee0b7c01980c916d22744681829b136e385457a81ad021a0454013802f0a3614ac3da80cf035a0b7c0198b6f10c603245b489d11a060a6c4db832302ee107c5bb841916e600bc01881ef0a420ea42a088470dde0dc432184b103ce270444681a30bf6014c0f940cf842208bc35e87470572033c0ac411d9a060a6c5b48b6f0a3614ac20f8d8b0f6a000c00e8b1f08de165c6ce807b05da21a4377876b0ece1eba03dc9b71bae08bc6ef8deb02b237cc11c8a8a80a7215439f403396de14ac28d82df035a014c019841f10c62ddc2118419036a2dcc528803510b62da468185f9053626dc08e807a86472da435186030c3e211c10841f3835a107c5bb841916e6340c14d89b70846218c1178e151bd6188c57a411d96d217e44e88ab90c1e27dc45f8177022e24a44788a8105dd045e61a85b680f72da44e88ab90c1e27dc45f87dd066a084445383a9108e2574321837080a7184c08e811713ee014c61083b115723042019c2df001a01ec01985cd16ed00ce0d68521119611cc6c58251049e002c3be8ab913ee3c044bf87dd12462ddc21184191e523e7c74e81f305be00cc5bb84b9005203620f9cdd7045e378c70a8deb0cae0b2c4b48df71c1a2d044b38b36835b06b45b9841916ed06b65bb8d8b1a3608144db876f16d606b443589911a0a07cc6ce859708de2c7c40282110f6a290a0f9c1ad16d60b7c6c58d1b040a26dc3b7886b1322341439688cb13a20c0c16f81ad16d61cb425c81b51a3608144db803901b207ca181c9a9125217c461a41f3922608420d6cd1b040a26dc5b58d8b0ede340c4c88b691a5a34bc36e82df083e14ac2d785971b3a1b5c5bb8423035a04f428d81f3005212e45b88ab9086a157c31941f39a3608144db8b6b1b161dbc681899116522da46968d2f0dba084416f8b6f0752107c290852b0b5e165c6ce86d716ee108c20c86ef06060fd40d6851b03e62ae437788550bf627445b88893106e0f5c2a541f3899e07cc5b481ef0752079c3218847035a0c8c2fc8632886b1bbc00281eb07af1c4c55483d7078224321fac6ef1572229c31443038832346c10289b716d6362c3b78d0313222ca45b48d2d1a5e1b7410882df16de107c181811314dd0c0e0f781e716d2190c42383230c4223442fd42df965e10bc5bb42818ed61d7c6ce8db3053908466eb822f1bbe38546f58df315ea2c0c70440bf917e02fa0accdeb1b16166c4db8dd70352377c2cb8df31b3a09fc70440d9848609240ec40bf817e108c5bb40bf817e036468c8205136e2cbc3b78d8b0b362dac108851b0a562dbc70a8af5050214ac288851b16ea2dac68c8205136e0d3c11781ad16de218c01c82fd083e1ed46f587470d020b7c21a8b7310aa0ad413f8e091be6377c6eb86f10bf6092437781e102b2157c4e985d485bf37ac35f8dd70c66377c2af8df311623822140cd9d0b2e11bc12b8db11b6634141408b6b10c6008434085830992196a140cb01043e2dd428d852b083e1ed45bb841916e629f414087b5045e1d1a140ca11063208bc0d486290ebe21a213fcdff116208ec36740d987ea1dbc10880d91a36081405f8b2f001a2dd428d852b083e362c5bb84190e4a2dcc3418029067a12e455c8a4915561a04580827f08de0c0c2cb82df1b3a0a0404f8b168d072dd455c8a491556152c340c0cd01ba0eea2a5c2051b162c0423785971b3a1cb45b48d03132204f45948b450af5036605f8b2f1c2a2dbc28d852b00f61ed434086d1045e2dd43a38b6f017e014c006885d16ea107c6c58ab90c1e27dc5bb84190dc21c945b98b690d062aac395878b08de165c6ce84f701b21dec18c89990762284435c810d0a9629445a2477b924218a449486ee8d032dd45d08f010c1e2ae442e8d8b04a2093c0058de50cae14ac2908473083e2ddc7cf841916e63ca474e8aab13ee0b2c45987dd06322cdc4b4868114d91b4619e8b768c472da45ba862914fa29fc2a5872b0d72) (q (ReplayFast.packedGroup 6 0x386070845a8b6f02442a68015846224ca006c015001a2cbc5fa437180e20ad40b981e905d20dc22d7c091126506ae5b9816d03560e145f881dc87830f045b8459995360ba21e0c3c11289165e5b98bc10e0207922a8c7cd11cd152e47188e105fa0fca2a0c537107114f655c8b7e8a6f038422a452b845e1fd2292c351096e247a0bec2ef01be1d3a0b4c16902fa10c4207452196e20dac551451b9e02093228cc4ff12e1145e7768b710d3e3022288c5ad1d623a744b38ebd1da619d47808ea51d722cd4575411b96e62bf4504876d03d630b408d418f96d217d40c7450d8f3e217c378428d851a0f145b344f392da2dd202ac8bf12b21bca021c04300aa0492273cb790a92104c11787b889cb1c7445e44cf8a9a0b9c01684230a79132659a8ac50d421a6225dcb7506260c7225ccb6b0cbe1f2a24ecb790a922ea2242c8930c4a0f1c5b8447985de0bfc55c86070df511ce4c78b6e88df17143bb44618e3e1c7421ac9a5177510b65ba89ad11050fd61b5848487af08a41e943b58a92221a10ccf7b0d0a0862151c2cd05450dd61c08b7286e300ec07d434f918a1662192c86d064907c651081f114a90cd65b7838b17f50c9630789f70e550c8e0e28be2861b36742e4829c860f2df45a042f78afe14642f242ed92ae2dc42a682e78a6e2fcc19242d189ca13ac5c142a793ee22ea12bc9d1095108e61ff89f71599084617e88e483e72b2432741f187822dc20e5c84310a22e120d6c8af090d06a650486ae8187030c05d83f283032dd4186848f090504562168bc6806719bc33886a11d7900c62b98a34802f362c00b8b6b1a3208144db859b0ede2dbc1a78863006600c45bb40339bae08bc6ef8e151bd637cc57a81a91c12165c41589a11b3a1b4c4c88d0516ee06bc0e5801d042204544334031802e346410289b70ede362c0c080171a3208144db876f069e362c3da8031148634144c887b516de2dac2248a1f0c7a1dac3b485250a2e00ca0c0cd9d0b2e095c68287b5148504564fb8b6a80672dac43180330f9624144fb877901560a9c4a08b71127e0f0449089230b8100ce5b589f703021e5c4bd82a6806306bc01981ad002e2dac68c8205136e2dbc3b7877910c61f2c018834f0066362c08a8d0513222dc409e86590156183c1b581f115722dd42b983b503d217040fd89230b8d07c632f89f70c1e22fc5b788630f6a25fc19a8923063217040f8827f099507c65ba84ef0ae62e3c2434031802e346410289b70ede0d3c6c5801b003a052c4c881151a09005e00b8d1b040a26dc6c5876f0062208c2378bb100662ddc0d781f10062005c68d8205136e1dbc6c5882308de04545d841f19bae08bc6ef8e151bd637cc57a8e091bfe20ac3f7823b047207c46c5801d1652072c62641f184222ddc0d788bf13a20bbc2f8885711c20bf442a8c2d154d05de4e884ab095220f20aace0d17ae37da08ac0c116dd00c600b8d1b040a26dc3b78b6f1b3a21746c585970b5e21ac168846f100a2c7c5488210802f07cc682829b16d200c45ba81f116ee1ed40188b7503e6341414d89b70ede08bc3a38e1515ea37ac1198b6f10c6005c5b480331b160fec2e686e100020dd418881770a2e045405f8bfb02aa284432f821f0b0211bc3e485971bae36746ef81cb12e905de5ba874716ee1b8418883750b9a0fec38e8d8b0b36127455884f709ce13cc6ce859708de06a46d88db3100a088c378858302ee284412a86a5094d07c64db8b6f1572385457a822f10c6362c2cd87b5022a02fc121865f0b021f240f887da85bf15fc2c2427f8c1e2ae43a081a70e51090e50f860f1572069c5fd41f393ee23ea0f8ce1515ea08bc6f589f71bae377c6f98e090396007410888bf0fb9072e15a8ac7007609fa0ddcb7105ee04320d6c0170376056400a8b2e834f27dc4538a6f122905de04f85cd0c5a1b841718177062215fc1dc819907a61384366417783ca0b8c576415996ee13dc3fd401187f602a4188801082ab0c1c51480dd0c6900c60188b6f0e8a2dbc42e87b50995047614d8596822b1ed44e640f5976e1e72018c031117e2eaa04bc80f018900c64db876f1b1600c46ce859708de201458f80971a3616bc43582d116de21741088847017d036623e8b1f183215cc1848b010fa618d449183ff1459030642e8a90817f1ed430e4097936e2dbc3b78d8b006236742cb846f100a2c7c1088017017e025c5b78b1f08fa27dc06c80c0812f21743da86b11522287c5b4809700ba0324625896f1799025e30e860f117e03d41a1809717f503d64fb860f12fe24540d38b0118322dc206ccb7706760cf459740c190ba1ed423085170a4a1ac450f85cb12de2dc4184894e806326dc3b78d8b104611bc0608b691a0a293c4fb8033136e03646c5876f104611bc0608b691a0a293c5b7822f002e02fc4658b71137a274c4dc885d16d21ed41608b7709de03d43a187410ed21d9c4b78c190ae624dc48a893f0e5204540fa80311895045649d887d03f60cd4609896514d2060a07ac7b51061037e4938925102611e40aa4017801e005c59740d99b1626dc3b7882308de03045b48d05149e22fc4fb8b6f0c1e2da43968b2f002e000400a885d0f6a03641608bfb0b9626f4625816f16e2274c04880f481b31ed45fd8bcd02c2161a060c9b716de08bc42e8deb00662ddc27780df045e) (ReplayFast.packedGroup 6 0x104435588bf024e10545b8412792c62da44e8870e80db2dac431806d0929010e0768b6b008601341ad40ed96ea2dbc2768a2300be2de431e806d930e2dc43da8c0c80bf2dd418b857d00be2dac1fd80a900cf22fc13d8c4280bf2dd42be8b6f09da1044355831700be232c2e689b103ea029c0a389590f662fea02fcb6f16ea218c2768a230f66132a015cb750afa13b40c08317003202840158b6f10c6017c09f80671446132c3188a890f6a0ae4133858a80bf2dd402f8b7880cf232c4d8814680bf260c273402b96ea00ac4658b6b00be04e45b8405f8f521c3a015c4dd16ea13b420884d116d600ac2be82a30b222de4440402b96ea13b418b84110ad230c4015805f07960f4c26b84d509a2163c4408b7880bf00ac5b583fb01422dd42be84ed062e10442b486ab110630c41de84dd09aa13445b78a2305c62da4033805f005e22d45b84067824e019c036813b170603b428b412796de2dac1fd80a1024e09b424d8be516e1145e4d3898485c71f845b5413996d604bc1fd80a116ea13b420886ab0afa220c20d80c512c609b4093402b96d60fec4d7813901420b14091802b16ea104427686ab0a2e0b8c5bc84dd1102134228bcb75082213b426e8b7509a2220427344fd8e82191224dc367093504ae5b581310255120e26e8bb886eb107c504837489031ed41b3849485370a6c59d8ac113ba047223bc79f07b111965ad8a3d0d32117614886d0880b208c59d43cf85a62b9c44543c993d6271c4e2436f89020fac2f9416396ea13b4241415f97fa2ef20adc55f169e157c1e483cf139103665bc8573081621745f0400796de1b5c22e815b01b21b5c22e816f03ea0dbc00380ab14122de44238b690e5a22fc2e586d307fe045445c415b82c6173a06cce1516de367436b845d02de057c0b1810703ea0dbc0ad8eb1000e3ca40558b7714123f2c5bc8a0b083e222433187611a36362c31086530ae61a04232858f0b222b2c4e68b691a0a21ac135859b042a2d0406c8a0913062de206cce9d0b5a22fc5b880d903aa1a945268bad048218dc1d88eed1d4a0efc1e18477161e3ae450d84d1166a136420285590de511965048b7908ca0dac5b84465883e28245bc857304e1117637a8b6f0f3e0af2202cf691d3a37ac7cf8b711dda3bd4787867d15ca26744d189611116101c28d8517019e29dc5b48d0510d61a4a1b7ca0916f22dc446580070dae02ac20f898306de28245bc8b710dae02ac20f81ef063e1c4a1b7c6f502de198c4dc89bb125a0ffc4e98b690ae61c4c1d88231063e0c544b1802909f90c7e2a688cb165e08c4119836f11720ffc4f388fb063d0dbe4658c3d0b820c7e46780c28627213423242f58ae60c5c22e415b82b61bd4504841f057a1ed43898b70837b0dac37d415b8dae05bc5048b790156172c1ff89970ae60c5c4c183b0829315cc1fd83171461001e5b580070dea197c36b4147977e310a003cb6b14c2283452d873b16ee28245bc81ef000e0cec39f8b70800f107c5058a0d14122de436b8b6b14b629845bb872b080a298c5b78747020e27dc462898716e21d3c61789c714ba172c2c8858f0ebe0c4c17a82fd16e22da40838b6b16ee2de40a48147037a2ff426884d911c6199460786590ba60dbc0ad857312be21cc18f83c3047a233400386e28ebf28245bc8b7716e207bc39f473b93ee1cea3a7cb7710621ed42b984ce8e8f1d0c3b9473f86d615cc59784ce880b2dac4fb8b6b14b62834530873b083e28245bc8b770e562ac45db840516e11cee0838a6f15591cae27689f713e11c4e5bc857308151c3e4dd8c3d0ee223fa37fcb6f0e862a2237dc575045e133a36bcb6f0dae28245bc841f0ae6102c5b846f38152109c45c42a387fa0a8a378c3ff13de00c236bc7b514122de45318a5f045e1b3a369c9ef12aa26e2368cdeb16211b3e42e87f88d9b17d44e888e083ab0ffc2e541d389de2f4a0e8cb6f0f6612520e7c1d303a2073c0ea83eb035108161028b3b158227745c646538c42369c560830d1b162e322e4c59b163a362c2e443078ca60c1a311c6710d02195c3018622826f04dc5b8414d829a2da20dbc621036d1b1e76a8ac28d7f3b5459646759daa19d235eced3165900ce4b580328d7325ac75f46a592ce00ca351c9671d7d0a7e705829e8d33382c57a42838506378a341c2831bc9002e141800a849f093c6f14681849e3792338c24f001516ce4c885b28c9f2644327459b9322378214dc29b0b35165614d8594840b08142cd446f88de2dda176c2ed16f1069e08c81a6897f26345b741b98f6e12fa0b4c1b902d113962728b7483e3254c0f8466f953a2dda330c66116ed19a65fc8b788bef2c342fb45df8cd22de215bc2b71335129e084870e86ef15dc253413f92a604fa173c5df16f108de5bc8577046e0ddc173461f85ce2de22f5c41f17fd01a600780688b8f2e6c5bb45c3918217aa135ce15053616541278b6b1a36170c43589b30b8e09ac3cf8b410c3e26441ec8d8a8cb725bc5e6462f918625443174643917e2272312ce1516810c1e32b83068c472d041354307860e09aa310c2050b29187e6f28de10429180e6f585bf152d17c63cf81110e761bfc46d45c78016379432b45c396d6346c43581b683032dd420881808663170c51d81d685a30b44198431b8e82218c18d45c193a230f222dc7450eed))))) (q (q (q (ReplayFast.packedGroup 6 0x28c7868f2113460b6c7cf866f16920f7a105cdeb0ae100be5bb8fcb1e5200bc5b88d8b1a3619a45b5886b0f3e1aac1058f6916e210e47808eed1c2a362c1288d1b040a1a0410a8b410ce2195c1378033081219dc4ce8b7516e613e474e820f16ea2dcc27c8f7b1ed22dc421c8f011dda362c1288d1b040a1a0410a86710cae38545a0826f1d3a1a942048677133a1a1433485ff0f12028c7868f21134625847c28f951f3e225a107cea516921ae4126806d0431082e5bc8e15008a1e22017cb770cd22de40828b7106d62fcc3cf8f2916d621ac68d8d8b1e021aac0178b7108723bb475885ad04a20814340879f0d56085433886571c2a2d041378673081219dc7bd8b751f963a745268b0f1e1a3c844d182db1d4a2d2412684071f3e0f3a017ce15005e1e22082c4dd16d606bc5b8836b0a8e0f042cc858f0b22015c31683fb08360b5c0f2816d03ba1b9c107820b0abe0f945c1809f02091aae102859b1a0a290a29dc4391f3e3a7432b82cb1f962de47808c15168214ec301467d880e3e7c44c466996d2211c3cf85ce8ccb27ac4e389bc80db3c0403642af80760aba036c6b500da3c32329cf010cf619dc78684391dd6028a036c6bd00da1afa082c1050aca2e1a322cd2f0dba34b2321c859096d19061778a5703d517de7588b990bed18c67588a4d1dda3c042fb8ea51e1a3ae47908497049a16b459a40a181420f144a046178f4a21fa2edc2ff12360ffc5a545a38f8e2002209cb750826168a1c6c7710bb5034e70088191bfd03461c680d101a61cca06acb7516f21774376857f01a917de2d68b0e8bdb1da456845d996f22c8406645d39d3a3a922ddcf691e0210e45ae42bb9d3a2e2c15d86be858b1c14162456396e23bb421c8a588a37273c2fb43df9f962dc428d840705a60a541ef888a82ab1a040aa87c08ab70dac18489408a8b268c7e5879a87b3166c6c583d88a7701145bb420789de06bc1034511886210bc28845338dee17f2288c2530dc1132637b85f707d9131e42a8ab4898721e437c44578d861762207c3291375103609e8b2915b910165ad82908797132477a43b59b4e1012191cb2b0f85061e0c38323081d0e563d58b78871718345ca42eb85fa004a166c3ff13ee205a162c32915fa2e02071c0e308ad0ade59a86be846f3a7452642279732158a051cea50145089658e8b5a8433268c20389610431028e35c80a284432ddc20c883a83fb2ddc20c8380837f256c5ba8b2106520bc45574197954a1b32092c8eb11ea26f2091cb790ae6108c29d40cd96f22824334405996163e7c16e404f92b61b22022c22f075501065b5809d025e103201ec0cd01ba0ee2017c3b516f100765bb801d00762da4022803d16d623ec4e888bf015216ec01784ab056d00be00e803b007a01145b4812511f627bc4e8827d0ee22dc45b580a902460b1401784d9009225dc24083aa803b2dc4092801d16f22ddc2e9804f008208841128b6b117e260c01789ef187a23ec4e98b69012216aa017cb7916d6212c05483c3077e048c166823d0a0e15142c78049046e14cc0178508803b22fc13d8b77037e012409f8f6916e613847cf8019003a174c2af804f044e010468d8b6b0152048c5b78e1506ce0b3402c805516e20adc0cb87430c1a0baa0cbcb6916de0e2c24a87410b3e16ac54a405981522ca45ba8f7d0afa362c1288671040a1a0432b8b1f003200742af8d9d171a2c7410a8e9d0cda2d04352804f00b208841128f2900ce2dc418b8b870b723f2431b8771147224b40fe8d05032e0904288433192a60f2a15bcb6f0b86095c1c5892e837f2ddc2e98221044a04945b5802f037e25dc261827b01520cc41b382cd0c76131c5b78977092a1eec3de81b3005e006400e855f044e0bac30683290c822dc451c82fd056e16e41368394898f2dd45b880a9036609b435d86370e4a08f42ad825e89872ddc26184c7024a2dbc0d989770ba606fc00c801d0abe089c5b580a906620d9c24a82790f7a1eec38f85ed1302256444a45ed96d2258c000838b0c1a0bac3f48b748ba707840eb8bc516ed04962e9812503c2075c5e28b76824b010402781248ba700f402281248b17079439287008adb13745bb45699486218c68286b31b160a6a2b1c89b0d8d0a461488a3c8ab31dc460645178ada158c5c140f996d204bc07c446f883e10442f64075824a01d4094401381221e62007cb770026003c0d9846e8a07137454d43d79b6236cc11183d7043d139e46583ff1371135e46589d3137513563018dd716f9126e5bb84f7156111c675286a283c70ad40bc84dd035e078a1dcc3b317ce0ee21d6c36b0832140c1d6441796e2137454d8c36882b13740da889e87a7063c23843cb93a2190a1decea705750c4e08c8113021e0ca4453890716e6190417e898104fa2da44e9888e861b21740e842e389ba2a9a0c4c18904db0db451b4267919626f2057c0b5015d06063278b11027a2af20b1c4ef142d051e1898b6e827f1374024413b9f1a2a647c74139975a01b433a412785360c346c540ed862e15f41fd8a3e814f367432940a3961e1b1c036c6a11d71017e5b580a300ae0ba406384168087029c1b6861680572dd4208857d00be2de401589e3075a2dc2015c02b07f62dac076402b96ea0c5c20881630056071c276804316ea13b45b78a2300be2de40368b7509da) (q (ReplayFast.packedGroup 6 0x3a7477680a31e1a3c8431186a51d4a1ae409c86530cd22dac5bb802d1f92025c0d7800f0a0613747948497049a2d2402b81e302f2117c0ee809f025e07b45af4097800e025c5b98afd1702256c4ac872681a300b42ec409796ee06bc00784f5000e1eac04b885f16ee00b433481af0a062dc4590800f094a036c5d780d10ee227845da8a630b4503465b883090b1a24f4365409796e210e47808eed1c2a16fc6f58d8b04a219c43338e9d0596346c10286810c062d0435284090cee2ddc003802d0bb23dac7e488230f5600bc58e87891d4a028c7868f210586025c5b88b77000e00b42ec8b6b09ba19a40d78503001e104418b83fb127a078c3f683210612119c04f83b2812f2d2412682d912c23ca433e400f800e003c04b88450949025e5bb80070f562dd40078097164219a425282df10b2036c42480d1000e2dc45bb81af0f5619a426e8a9b175e134c2208309083e106446589e113be1cc448b89d305fa10dc4de86650aa207644fc836f0392237a068cb7314122bf4004858d0fa214ca007cb75001e2dcc0038afd170225644ad8726801f11dc70a85bf1bd6346c31086710cce3a741658097000e2dd45908f7b0f563c046c58823040a1a043018b410d4a2dc47768439081219dc0178b1d0f12028c7868f21001e0dac3b889fd1e523dac4d182c312c204aa007cb7108723c047768e151a3618846c582050d02180c5a08e9d1046001c3d58669012e2dac0178b1d0f12028c7868f211d4a16fc6f586710cce0b2c35284090cee2ddc0d784dd1ef62dd4007800716ea2c8445f80d112b62564393400f9f9217647b582c304ce3ca44d189611f3e19fc14a8f8d1f1e101c256824d0b322d2400786e100ae0fec16b412b9f921eac5da8f9f15f22bcc33f88bf150a190c4dc40d196d619a45bb84dd035e2dc42a383c10b32106400387ab03520754454812b082e2094160804b03560d9c16b80d0812f025c5ba80070f562ddc01684a504e21dc43ea8bb484e32ddc00387ab16ea2c8404b82df005a1294138841f0faa0bca138c0070f562dd45908b77005a025c252885f099630742ec8b730cd206bc15c8baf0a062864465827112b6256439342df89e213dc60f427196e2153c43a8730812f11dc74e8e151046346c6c58205000e1eac0178b1d0f122dd45bb802d16e210e47808eed0c421a043018b4101463c3479086230d4a102433b85d91ed60b0c3348fc916e606bc5b58f7b04e20ae45d78f29134625847c2868d1f3e225c7ca885d115a025c5924271800e1eac2e7426797822dc212dc753073508667528b48800f001c23b402f9762290a003cb79005e2ddc00384230ae62dc41b58270841f1f0c58c8786800f2ddc5bc802f000e2dc41b586fa8293234c46a85fa820b2dac16480d0800f2dc470a8e9d1b1609443388deb0b7e199c165879f16f22ddc794802f08463f2c3348f0108720dac77680071d6216b433984090cee041406d85690b1a1a044e98603168229345878f0d1e42268c16d812b1ed225840a48ea5169209342038f9f1115041679484391e02001c2d68eed1d3a3ac470a8d8b04a2346c10286810c062d045268b0f1e1a3c844d181051ed225843388deb0b7e199c1658673081219dc16d866916d621ac3cf8fcb0d561e247528b49049a101c7cf888a82932de400b8712825706bc5d78416820b2de45bb802f0ae60eb40d7866916d630642778a1b0e020c7c04f86fc800f1e7c5bc8b77005e108c2b984ef035e19a418b81050256217c06d861d02922de43cf885916e60dac21180070b1a2d944e986f7041e0cf419d873e841f2ff417585fa8293220c512871f16f20dac12d87c9100602ac439855b0daa2d0a095cb79005e0dac3cf8b77084615cc27781af0cd22dac3168149129e02ac42e86d508c2133c5db8ae304b6200c45f8bfd05fa275424c88e2820b0dac5bb8573035e19a408280db175e105c4e9812a82ab262c09d84b682570c5c27781af1436140c5d78267061221c2017cb7916ee2dc40228155005e217c3cf8b750a1a04ac5b985ed13ee22fc5b282ff1252249449182ef0d2e1c2458c851b0f0d05565bb8b7916e201140aa420389c2080a0aac79f005e083c5bc8b7106d619a45bb84f7035e2dd40958b7310b205545b2858d13a61bdc24d882f083e17ec17e801282ab3bb470a8e9d1b16094433885bf1bd6199c165879f0ad21a043018b410d4a102442f861d10b22dc45ba8b731f96232c3328f2916ca13247cf85bb0146055420f87d50fa217f2107c02f16f22ddc5b88b7502563dec0228e9d16f23ca45f98b7108723bb45b984f91ed2362c12886711f9638547808deb0b7e1e7c42f86670ad2187416586810c062d0435284090cee2674342815501463c3479089a312c23e147ca8f9f112d05563cf8b79002e102c3e482de82572de45b8836b0cd2151c1e08b77005e16344e988250df9036e3cf885f058103465b8836b16d606bc26e85030a8e0f042cc84c105f214845d7820d0256036c068402f9e52362c1288d1b040a1a043388b770cd238540178b711dda055429d8f9f1b16094468d82050d022dac7e58b790bfe3a74311860316821a9420485bb0146005c288854d0a7105565bc8b7106d610e4776802f0b7e3ca46c58d1b040a09445bb81af1c2a3c0420c8b630806005c0aa86230066102474e86771d4a) (ReplayFast.packedGroup 6 0x151c02084fb16ee06bc26e818b0c5a032c00c87b1007608340d5836306ca076c1708517069a10ec30f89630dc2164402d848d00e6121a065cb7116ea017c5b98b6b16f2010427d8b75082615cc51283fb062e309404f81c680832de45ba823516ee06bc02f8b7309ba2dc4277800713de3ac41c78d8b1a3608145b5886b07463df47768f6b0b5a22fc7cf84d11e52033c6828e1502ee06e41c48b410ce61024164818d0aea034406586e5137201042ac42c98f12174c2fb8b491dea180214ac4390cf22cf416182d8846b001c4f780070f3e21142e5895512a21c8430d4051852a20b42c9823f05da0802020cb6b059208d436f896300a201021c4c6210d0208543cf83d8870b2d04017437f90460a721b7c23f04010d3619d86c482cf208c0b343478cee2c3c4ce87ad0d0a268c57443378cee1eb44ce854486473dec190c2a315d10c7e7ca82010b2608fa18ec37f06fa0e12179c24d05510bb61d082eb8d160a8c1d18f7a85c73dbc14a42df9d6216b433942d98d0a268c1338a7104023e5416c42dd8d0a29c41338f9505520b662c9824c85af1a9c7c942d385a61a1a162c2d31f0d0a8e4b08686852b25847c342939e1e3c8a144cf0d0cf509d633886668017002c33342718ce2195a135c00b0cad099e7e4868e849b3f242d842499f961a3a121cfcb0c9108fe7e585b0835b06b45ba42398a522dc2116c7df0bb508662618b728287050c5b7420998062dba103c1af09e9080e2b48b6e83db10545bb41c985c62dca0e2c41908dd004e0098b70837309ac5b741b792a60bb20d3c113034d046608c81b88317163c1014045808a2de2021c22d008505a61188168830f16cc0bbc29b0b35038e071894482cf06dc59d4163881219e206ace9d043103460d782c9066d027659583230cb9017e5bb800700be0ea406a800700be03442ff809c81ab1bfc32d40d18c5e113c45f86d307150276003805f0c5e0e1c42e87290c75017e003805f179a25444aa8b8880bf03440b1805f02c62dac16480d100ae2dd40c684ef000e2de43d58afd12a603540e9809d07f62b3202fcb7509de06340d78b6b17c6082416480570c5a108c18e8b330976074c02f86df013a1b845668187069a28720b1c79f10ba001c2e784950ece1f244f640d1800e22fc36980d115a1041642f865481d32c8c1a440d18e521da43b58342819b00b406640a188361b8202ac9bb09522564394404b90ba05da003c0070ec1003e1ff839e800f001c3d580d101422ddc0d7800f00aa1094082818d0afa13bc003866916d60b2445f80e9005a108c4a582a312920c6425e8b7104060dcc09a84c1031608d40b38661038a1c9c10384b500961bc2074c00701d2256c4ac872915a103a600380a1001e19a42ff87ab117e2dac05482c90a362ddc02a81050afa1bb44f283190b9616844fa82390c261a54520883f07b9028600387ab014203464fb88bf1372256444840a196e22ddc007866901d22daa02ac0070f5603440508055117e2242068c00f0cd217fc5bb810509de03442be8b6b054602a41648007035e02845048afd0f562dc428d88bf071a21bc55c85ed1482176c30b82b9107e24944958927077e1b541e183c50f620fac0f480cd0406198426c850711de0a4a068c007014203445bb40a1800e1ba45b98b77035e003c08284ef000e1eac33481c91436232c0b18b7101420a9c12141c996ee2dc4334800f01d22daa0b1c8cb0ee21e5a050c1af0a06058c2be80a110422d1a0b1c4110afa0c3c247816282cb2284491827482871ca42d44105800e1eac08288bf13ee1e5c45d895917f504ae4e9858c820b04145ba80070f560acc1628b710256001c5ba81050f560acc2f883288257003c003812b020a1eac5ba8bb505660e2432a87f107dd04ae5bb8007001e2dcc0168419073904165ba8105000e01545048afd0512256c393410596e22ddc334800f16d603a65b981af0e0205940488bc10b2e09b44b1851c812f2dac0a183730209003e0078760805f3a7475885ad0e19003e00387ab001e22fc3cb82a712b22fea007cf291c2a16fc6f58d8b04a219c43338e9d059604ac04b8f7d16ee06bc411800f000e1eac3348f0116d6346c0178205163a1a0410a8789168200cc75286a30272194c0e48b711dda10e40518f0d1e42268c16d80e91f923e7c27a8f6912c218c433f83fb0c5a015c7c68f8f0946251c17482d7135a0564226864b068e08fc3d880c503d103a65b884391e0238544118d8b1a36081400387ab005e2c743c482510d0208545a08e9d1dda028c7868f210b7e37ac3388667059600cc75286a30272194c79489a305b607245b5812b012e3df45bb81af001e19a42118c191f3e13d42268f6912c23e1434680e9169209342038f6f1f023e5c2c983a105522c2c1fa82b5049208fc16e80c51f22157c5a18b3e81d303a449b41c982562ddc0d7800f16e613745f541ad83d20c3c0d6412b800e1eac09582bd117e2f6a095ce151b16094468d82050c461a043018b411d3a1a945bb8007005a3f2404b8f7d10461eac780802f163a1e2475286b90272194c5b88eed0872028c7868f211f3e04ac5b98f690a360b0c79489a312c23e1434688971f2a262c09d88bf057a13f442c8329096e26e2095cf9f16e210e47808e151046362c68d8205000e1eac0178b1d0f12094434086031682))) (q (ReplayFast.packedGroup 6 0x1465bb8b6916de076c7948d1b16d607b47808d030b2a375c127812716fa38545a083071ed62dc47768045087201ac0288033028210247538b8b0cee1ae40368ef5133a268c78488d91ede3e7c02041ed819e2da20efc2b9109a077a0edcb6f10ba2da43d984950e861d0419489d104f9071e2768a1a83570c345b740df9bae12bc2198b1f01bd05c66eb81271bbe36746c5811d02e105765b5815d097209fa035cdd71a06049c6ef8deb1be636740358b6880a7375c68181271bbe37cc2ca824f16fa2da459c829f00a607ca0cdcb790aee08bc2a482650c3d066659c845d053d065618d853c831b035477a4187832a1402035c17111d228f4029c645188d00860108b7680a31cdc23940219dda340c2ca8dd7049e049c70a830716fa2d0416f840916e2061c010802f0872011433c805301aa3bd459e806b16ea3dec52484f91e023e7c7848b9d05b61a1412482011e520142035ceed1a0616546eb824f024e2df470a8b41005e2dc421c8021030e01145b78b6913a222fc09b805301aa3bd459e885d060e0b7c204867916f20dac2a685730c3e02fc47d8f2907321ed4067897d10a205544d18ba51f3e3c0416d8be91e121a7446c82d505a63dc4035418796de2da44e888bf10ba1ecc02a8494826f2da442687370bea2a940c783d303861e0c38340df96221fbc53540cb9ee20b12012c171004a10144428186813b0a8c34584f91ef9017e2f48c1a80a7375c68181271bbe37ac6f98d9d16d205c451e811d00a62a946c5404b88460fd2021c57b0c9d009e1d1899280432dbc013802116e62dc45b48b7716f20dac2e187b50aba106430f857f117e24b43898b750e3a228c55c86b6804f00843d98b6e80432ddc7768d030b2a375c127812716fa2dbc70a8b41005e36745b480210b9e21346c5811d060e0b7c2048f6b16e2377c79480cf11f63c044fb8439008a0a243d68171174a26744d180d517d23e7c77a805e80432ddc5b78b690b862dcc0bc802116e2157426e8bc10086012c2e788bf13a20ae4207825f03ee1c940f280271771012e5b984dd02f20272021c0cb16e6010c0bc8b6916e210440258bdd0afa0fc41fb85cf13a20ffc5b582b9140e00743e940cb8eb62da2021cb6f16d221342e74025852205c2010cb7116e615747b58eed1d62375c68181271bbe16541278b7d04e236745b48e9d0b5a19b4339840916ee00945bc841916de38547948c05019e0dac5a088bf13a23c0401783990b9e26f421c888705122dac15c8843109a21444f487ad133a362c4d189cd09ba05e408e8f9f009205c401080cb01aa1f943788f7b026d00965bb8b7117822dcc0bc84dd01be2da45b785c307e222fc4e88055081e276c02181f714061c940f28703092a07641b380250599053e192896481bf2ddc5b88b730aba2da426e8179009602765b78b7515720274590885d0e3a22b45b9814f12ee173c45f89d110c20ae44288bb903be037c2fc81ab0422238426f8198829f2dbc42e8494813b2dbc426820880972dcc26e8eed1a0616546eb824f024e2df470a8b41005e2da47cf8b6f10ba170c2d68eb11d3a09c4336867308122dc42ae8f6b1bbe367420883a30fda012c5b7856116d1012e6c5811d02e2035477a804b005a12544bb87411e5206341b081c709a1012e5b98b710aba10443f68493178213747cf885d0b86012c04e8ab90e3a2c84231818309a625dc392814f033607d40f582f10b4d071e4658c3a8097104426e81b503da2e8c01484830095027677680d51dea3a747528eb1149a3dac5b883311e02194c03684390e7e02720e2cb29158d06ae3038792813b3c241618b9d0139063614a8b7082e337ac6f98a3d0aae1192093c595024d025e04b81e881ff03fc43b4129840a2afc14d40e39dd600ba06dc11d157e2e32068c595157e188204ecf7d16ea2dcc7b583a305b9025e1878338811b0a8c7b7806b84920b1418f405f8d3e017a032ca7b14f209dc32c845680bf28cc0204051847e236453a40419ed601445b940219ed62dcc5ba8f7d07460c82003c05f16e6001c0108b77038a10641ca4021800e00845e6895512a21ca45444021804217fc04b40218042001c0208b588043001c02f8b73012e00845bb81af09ba13dc19f827a8043025c02f8b7316ee06bc26e84f7067e008400c823516d62de402f8b7316e2001c2e0818b0a8e30f44e98073018e0dac032402196ee025c02f8b73046a2de426e8b6b0c5a00841c0833b035e140c1748b710a8e015c020800703d206ac3d88963068a04a40558b5680432dcc5b88547004202740d582e080cb2dc404684dd035e2dac02b806b074a0be403283e107b61b840b681dd139210041678acc81973dac5b9801b003e0f445928322813b2dc45b982fb01c5025e45f8041000e2e8445f800713de025c4a989b8812f08d402f8b7316e222fc5bb8b79012e010400388ab13de0e7c003879f0082027442e404180be2dcc5ba804108222dda020c007008227cc5ba805f16e6032c4a98b7709de06bc26e85a48197010411a805f16e6032c5bb81af01b62eba065c23500be2dd45bc8b73000e01044f98b7709de06bc26e84d10b4a232c3b88c3d13a6105a020cb7500be2dcc020841116ed01ce00f8170808301045ba8b77000e254c4f784ef035e017c5b984dd0b4901065b58b75046a2dc402f8b7316f2) (q (ReplayFast.packedGroup 6 0x16720a3cbad05110506204828882772eb433b41378cea19e208bc177042901ce59a8ef680cb01945b54025822e009200cc01900e504160828b6e8233044408c41178182172207ec26f05bd039e18382de81bf09dc0f340d58c120a5a060c167024d00860108b6f16d20302046c4dd08a20762036c09f120500de19e80370b99010e78084390f5900de03b842c804300845bb403590ba2dac25c8194804322fc2d68d030b2a375c1278035024e2df402182c916f21f0401b8b6f028e005c74e8ea50d723bb40a08e1505961a942048b691f3e00844e8828f1e021ed44e685cf00da2dd47bd84f91e5223ec10488f71ed2045c241406d80860b245bc8b6f16d200d43da85cf10a208bc42e849512fa0a3c5b884391e0200dc0a380171d3a3bb468185951bae093c0938b7d0f82028c3d681411c2a0b2c35284091d4a3e7c0108bb713a2099447d8f290b1a3da40aa89a3174a037c0464035851e2dc421c8f011dda340c2ca8dd702823a7402182c916f2385416585ad006a3ac433984090cee093c01b80fd16ea3dec27c80e71b16005c14d8ea501aa2df43e086b900da3bd410382db0d0a3ca451787d71f2a3e7c15d40e796ea22fc5b4804316de274401b87b5032e2e4c32a82c501ce1d343a4871514fe271430c88f311da1f8c31540fd96d2010c3da81af1dda340c2ca8dd702823a741648b791c2a0b2c2d680351d6219cc20488bf051e2dc41b5843916de08bc6f58bcf13a23c0401b81230ae623ec2c785911e5224b42c68c0507fe27a45b581c5148a2d0401787ad1346039c00b815b01aa3bd47848f9f01fa2dbc09d898b0396173a07ec08d1ed213740bc81df0b9d039e5b4804316de00dc3da833304be058423d4035806e2da4021828f05922dc401a8b7509f23dec5bc8bb7117e27442d68d030b2a375c0a08e9d1c2a0b2c5b78f01049e04dc6c580171f3e07f414d8ea51ed22df43e086b90d4a2eb47948208806b13dc5bc8bb7117e0dac1198231179e274418b8123084615cc47d858f0b2216340d783ff11ee2dac5fe83bb0762065c470805717a20f0c10985f908d20bf43198b9701ce00d416382ad01fa078411d82e485932dbc42e8b69117e274402187b500aa1252162cb69117e274401b85f5109a2a941e942bb8492164c1b7429f96fa0e1214acf010ac503d607a8b76851f033c5b442778e2e111212dcb7904b61792021cb6900862dbc4e88b7909561ecc45f84a916a509962768a2284bf2a94446856684b731142ee423582ee37ca10ec71d15721dfa021c04300a22da2103cf0108720872029c4f916e501465b7885d1521010e5b4805316ee3e7c0168bf31e522dbc70a89d1040e033c2c6827d1e023ac468185951bae050474e82cb0b5a19cc45f802116d2274401b8b711dda01143898439081237ac5ba8f7b0cee071427c8b41005e1eb44d182db0d0a0924100823f0b263e543eb8a2f01aa010c6c58473066610a4028422b804e3da20a1cb6f1146050a103cb6900a62ddc5f9802d006e2dc4389840b0afe23ec48484e483db24ac5e841c98d3e302a0e1c4391679023633c88d9133a023208bc5f9022d06ae55b85ee831f206440841399bae2e0c54782230ae101ae54f81fe80a7014c5bb842307ea2dc2029cb7100a606ac1d58b7680a72dc468185951bae050474e8e150596093c01b8b6f028e362c14d8b7d16821a945bb81ab16ea014c38e8b69069e01ac2ef8f691bd6377c6f98f011f3e15341d384390a7215fc20f8eed16ea13e47bd89d11e523a742048337014628f43f78ab9117e0c0c279406b8c5e08aa029cb7116ee06ac0f685df1ed23c046f58e151f3e2dbc21c8053038a2d0468185951bae050474e8e1505961a946f5803716ea13e47bd8f29028e362c0218ea50d7204e419b80a31dd9014e68d8b6b1bd6340c2ca8dd702823a74165803716ea13e47bd8b6913a23ca4029806b0d4a3a9435c8139066e0aec5d288bf026d051e42e8b6913a2051c39b84b3085221745b489d10bea2a940a3884d031e072425988a30386179c0f541ed806e29220e4c7810e0d06ae5b78b6913a206ac45f80548337362c0bb8dd7004901460b08720806f2da401b88bf13a20d4a020c20716ed00de5bb804116e610445b5805116d22dc40cd8b7909ba2f745e081c905fa06bc47d825b0de200dc39f419b96e201040288b6f16d62da45b984dd051e06bc0bc875b07e227441ff8a07148a1ecc2af81ec81bf2c14784404196d2274445f835316ee2da411a88bf0b822dcc0cd8deb1c2a2de420c81c905fa096c6c5804300a207145a08e9d1d4a1ae468185951bae050416586a513a226a426e8f011a362dac79485ad16e23bb421c840901461eb44d18f9f1ed62dc421c8677133a2de47bd8b7516e608240208f8f1ede103451782ab01be2e2a12dc25b08e508d645f8b6913a212ac496895b16de1ecc5a941c59a362dac68185951bae093c5b48b7d152e07140b380d315fd08460f388a30e2e27b2106c7b31061023e5b8836b011e0f141c841c58b2a375c1278b7d152e07140b3420996e23bb421c83468087375c68d82051bbe37cc5b58d03008628f434c8005158e2ca43274043840a377c6818b691be628f434c80d3008507c618581f0816f05ec05b41ed83be173a0edcb77005a19ba0e3c1c716ed0506127827080a301445b489d10b19) (ReplayFast.packedGroup 6 0x9c7be8f2901d208ac7768e9d05f503a679484391e0205044ce8f291efa03a477641559a0a3ac434981cb042a2c240d4414b802e133a013c8bf16de05243a1879f02aa021c21c85ad1d622dbc003807b0ec2362c1288e150f3e029c31186731b3a1a0c3018b411e022dd42b9802716e60eb400b814102921d14211802d09ba134c275823717ba0e3c0a583a31ed6014468288bf0e863df40c58deb046a3ca45ed899d1a361a1434982151612072c0218073011905565ed8b6a811b268c15d82f0804f2dbc0a487410e860ca445f885d0f3e146c0d2802d1c2a01ec5b780071b3a1d843cf80a70d06180c5a085ad1d62362c12886230ce6014468288bf02921d0c3a2808716ea108c7be836b0872062c780885d0b7e37ac4358f2917b6346c0f98a3d02822e640aa802709ba151c26984eb0582073c01d808d05b21cca0e7c1370d26072c10a8b0900e6010c10382bb05b61f5c16981c502b6080402c8f91032e0a520aaceb11c2a01ec5b780071b3a1d843cf80a70d06180c5a085bf10d601446828deb117e05243a18bdb03e628f45cc8087087216b46c582510c4619cc78081411a363ca428d87411efa062c7b4899d02ee2c7c34981cb136a0854584807310b2010c10382bb052a0554538881b05ae1a140e282ec834b2dac25c82d507920d2442c838282ef34142d68eb116ea3df409b86930396085458480730086081c15d8a7110361a2c0ec815b0402016416b829482932dbc42e863a826f22fc23e823507fa00c2074c5f70086268c538868b02ce080411f81d9059e206a043cb6f00f6021c07483870e8212c43a1896f16de21743cf87e7137103a603d8b6f010e21743cf871d13da1f242e8408796ee2dc45b7807b029206945ba84ed08461d143a1874112de1e7c0438b7309ba0cfc0bb89b8810f3bb45b7807b034a1e7c3a1874102922dd427684230e8a25bc0748f6909ba09942a3833f0ae60eb4613836b02ee00dc22189c3010e0fca074cb6f000e06943a187410cb6346c70a807b1b3a1d843cf80a70d06180c5a0814916ea13b42118e9d0b7e01446828b6b10d637ac0938a3d1b1603a400582cb0d4a3df4794880910ba118451289ed0436202c40780c50a462af4349813681d32dbc3a1874112de1e7c59180e90cc6161c2e787c512f1072e74e869a834b01ec5b7879f10ba05240d285d0835301cc0e541a58f9211844f6417788c226544cb86ce826f05dc58783bd049204dc0e182f2829301ec08dc8bf16de2b4436989ef117e21743cf8729114a0e7c24c89ed0eca1d8c1a1407b96ee2dbc3cf830d16d605245b8807b0832151c08d836b110d01ee5b8807b0089046e20c8b6f10c600b422d84ca80f72dbc5b981a50752146c1868b6b15fa282437f86d9065206a40e785cb13d60fac1f68a9f03fe14c403d811b111a18fc19a41a596e206f45ba414982922dc42bb822f075905260a48b6f16e21eac0224149861a2dbc5b5886316e6146c0bf860f13ee22fc36c87970b1a0c3c43d8bfb034606944ff839f02922a4c17742038b1a346a053c0a70406346a186cb7116de0c343a0874306360ca4022431b96e20c6c016804486372dbc5b888bf125a0dcc18687410e860ad40228091187e167c5c8430d861a18ea113c2270d422c3a187c8bf138e1f3a186cb6f10b9075e5e281d685f7028c41387ad160e268c78488d905b61f5c16fc2d305bd0bce4ce89a30d0a29c416fc16705bd0bc63eb82f085db056c17642f1838a206c0ad8f9105db016410042df838a08fc10042dd884e2db42c5427f96de09fc54442ad940a1b4c15642d98b72245a16ac8bf1566249c4bf4289964206a41898288859f063415d42cd847e07140ec84f91efa206a164cb7309ba05e42a087ec826304c40978c16824f049c6ce88e903010b1e2be8f7a834f2ae445f860f06361634153897f034e235c4ae4235983215cc1b58b1f07ae2c043788635124628b20f9cd1b014e36745f78180833b09bc55f81fc830308d44428af080db2dd420883fb062e13b439a806d146104b66ce8b8d03e604b40c0406b957222fc28d871d0f3e21742bf8c070b0a060c0ce88a1101a201c0f58479096e29e403542c587ca15ba01acb6b117e2ae401a89f70c1e0bbc49f892082ff2dac4fb817e829f34140a78d1a85773c0421c8af6855b162417842a9917e0a9c39c81e6852f0da40f24293904e099e21c8f01056e010c4d182db160e0a4a0a0ceb11732099a029c1411e121eb44ce88d9173a0b8c02942939e12236414b405385520a4c7bd83a300a50a5e3eb868b02c20a5c100429385a60a4a154c7d70d1605841548297849a07140ec822b10350a4e0b081c505e50a467c8822b05ad072e784829313460b6c46c82d30fae072a147ca7103890a264ad853c82bb217455c815c845708ac7b5426b83fa09aa13bc68304d507f60fe868284df077c3414225844a0a44368869884cf16b409d42159d622c2410a40d581aa2daa12fc235147909261de83ca84871e8c1ea41cb838a072c1b742158b5a0ada109c5ad00e504de21c8136841b25dc10440df9146037a0cccb390aae0662012cdd70049048e1b58122841308345b741fd8b2a0dfc09341df814e18841da41d99f2e2f0a0e5cf95048507167ca8bc2832f3dc47c041959ede1aa20bbcea70d71059e7cf824882c33e7c133415b9f3e)))) (q (q (ReplayFast.packedGroup 6 0x94030408796e615745f6402596d621ac5278d1b004a0216120807b800e367203cce9d10d63414458812f013e0a344dc8f291bd60ffc0c08a31147a0c5c2388eb1052501ce5b7885d18521252035ce9d0145018659085ad00522c8c7be857f00da3ac44138eed1e52099a014c8bf00522b6456d8b21164630a42bf8b7716ea108c010892d0f2e009c51c8b6b16e203240c5873f0dd602441b48c0107860efc02ec061061100a656c8adb16462c840108b75185215fc15a8b7106d61bac048802916ee108c0c584cf12ee06d459780270c7a2dac1b483c3077e0184496806a80532c840108b71012230a456d8ad90dd60ad45ba8b770846062c013802907860efc030892d00d500a602e8d8b04a22c840108ad916ee2dc42bf8b7516460dac26782330462009c6eb824f002e06f46f5818b084600a40488c2915b61bac21c82b51c2a16b47588f010d9611b45b58d1b10d630641b482050e7e162c5be80e700723da45a08b9902823a7441382b700860b0c496893b0d5a16ac07c8f2905d2191c0bb81731b3a09840f0406b861221d4078406180420ad45ba8173015e0974049829905a101765b78c2910ba1952028cb731782162a006c549001900a65908b75005213b45bb402995b601ac273857f16422dd418b8021004e0174035802915b60144010803b11960ad403084d7125a03bc45f89bb137227444fb87f280a32c840288b7516462b3c56c857f00e6108c5bb407383d2008401382b516ea0c5c2438903035a1284297851500e501860488b708053008415a8b75127205cc03085130a5a138c2158079016200a40f040738bfa2534143406b96422dd45bb802d0f3901861198021010a24e428980ac80bb2dbc614885d0ca901465908b7516460c5c56d80210afe009c15a80510a5e149c28a883300c20ee4273879c80a32ddc18b8a1109ce00b43ce4035832e076414882ec800f001c5b740339ed22dcc75885f70f5a268c4138b071e122364171809d02ce0b34100402796ee2dc4005c02716de001c03d879f0016173c4248b6b0356143438e885d0f3e2ae4307830f006a083c3ba400b801601ec013808706d60fec0198b730832151c20d805d16de1d845b984dd00a221743cf82c10e5e0f0441c817502da07a44b1893a80bb2dbc3cf8b51018a15fc407858480672dbc003807b0ec2002c316886b1b1636740288d05023a1e7c05382bd004e0dac0c585bf1bd638541d4806b0066005c51e825303e62bc4284850d1b6236cc1118abd0a9a102c11482c50ba900ce5b7800700f6021c013800b012a3c0421c87611b16094470a879f014e188c6ce86830c062d0401982bd07523bb45ea806b0c5a01747bd84f91e52028402189a305b61a140b38201047e07145388f69083601ca050ce9d0145025655c871d10ba0ddc603890b1212229c12a872902de172a039cb2f075901ae5048b2106521aba02ec51b07f61c741b5885d0f3e15cc18b894f076202ac2c086cf0ffa201c5348a6514a62c9c12c84850f1a016645f860716c21dd43c884b68017385403d8b6f000e36743b0879f014e1a0c3018b411d6216fc013815d10d601446828deb012a07cc51e8b99010e10e400580fd1e02050468d85ad1b1601ac5b98f6b00b23dec794899d00ba01ec5b7879f10ba22b43e48a4080bb01cc02189a314e21a2c0b38201047e07140ec8f8d1f1e206c54684ad05762c04349805d1612084a039ceb1056e3a74413405980d63dac5b98e1500f62dbc0038d9d0ec21e7c05386830c062d0475885bf004e057443580511a0a37ac04a81f3147a2e640438439001603f478081411a3616b40c58d8b006e0e8c349805d042a2c240398043040e0b0c1518f2905760b8c0e2815b040201647c88295032901ae70a807b16de001c6ce87610f3e029c341860316823ac42df802702ba21ac0288d051bd602540f98a3d1732021c21c800b01fa3c040a08d1b157222fc2d6871d06d6362c28d83a909f20a2403580cb16de001c03d802707520a2427c8e151b3a1d843cf80a70d06180c5a08eb10b7e057443580511a0a37ac04a81f3147a2e640438439001603f478081411a3616b40c58d8b006e3ca4349805d1dda08540c682950392010c10380a081973dec79481551b6236cc58f847d0f2a1e3c184890d0c562c6459385248143032c16d82de812b2ae45b7885d04fe090c5cf405d9a0a1a4c0e5405b9d622c1c74e8826806f2c7c09b4027810e009c6138435012a2dbc0a4874516ea15cc1b5818b00a200dc0138b750ae6309c21a8095062e062c0a88b6f000e01ec3b0808706d605243a287430e82009c0748e151bd616fc5ba85730f3e029c0a58e9d1b3a1a0c3018b4108e2002c16580331e5210d418b84611efa10e4780885d05ea0fec52283b10b5a02ac09d88031016148c0d2804313460b6c3428167040208fc0e28a711ed20eb403b80a0806f2dcc1d6866f038e122c2c8803700b601740a6894082a32dbc5b5808706d621745a688f9015621cc2ad8a31007605441fc8359069631220d2c0a31dd903a66138435012a2dd418b84ed08c215cc211885d0f3e00b419481db098a2efc5b98855142206b41d8874b15fa000c055880b04322b64367402796ea021c7588e1500f62dbc0038d9d0ec21e7c05386830c062d041b58573029610e42d68d8b04a2188c3398f010282) (q (ReplayFast.packedGroup 6 0x2d65b787b3117e095c4e884ab16a500d601a8b6e80d32dcc2a4841900d200da01ac85d0f6600d45b98419004200b435880eb03a222043a0854901e60884194898309ae209201bc1b301e500d65b88e1501ce36740138dd7050603e46c5812909aa2d045b787b310ba1ac445f8bdb02423df408e8423004200b40c5812f006a03d41fa40359d3a3ac45268d9d004e375c1418129060e1a945b580db117e3ca4194827b125a00dc05a8285044a08545f483bd0086084c4d182bb05b61f5c01a8294825f2dbc3a080ec824304740738b6f0f662174358802700420ad419581d10156173c3a08b71065216dc048827d13a61a440908b71023a108c01680f507e904860ae83130b561ca401c81f5070e075445c411d81ce2dbc3d9885d0d6200145ba871d0b0a07442e78741033e0ca45ba8a09000a09f422388610ded03e65b7873701d903c64e989be81d72dbc3d9885d0ca902365b88eed00862c1c04640e781ce2dd4189802716de03c4504802d004203e44ad8ae117f62dc42e78b6b0a9a02441b980eb187e1c740bd81ef0f7d03e65b787b301ce2dd438e80e716ea2dbc07c8c390aee2ae41d7831903aa019a07ec865060903e60738b7516de03c4010827d0b9e1a4415c89d3141200b453c8a7b01f2039c5ba8b6f01e2009c010822f005a155454a8b71015a02841ce836b061210bc21882390006258c3778b6b10c605fa07ccaef1636068407c8b710d220ae44e9809106e616ac01c8c3e81f32dac43188f881e7008415a82c881e315dc5b98419005a260c29540ed96de1ecc074c85d0929009e013802081cf108c016822f07ea2dc201ac68b006903762af82b5035e0372071c8630d622f6206ec579056a06bc29f80f281972dcc26e81790a6e1fb202fc66b00be0aa46828b6b1a3621ac060404f809e29ca05ac5ad1d623a747808a4d0276051c21c80e281670a9440040b18d920de2053c0dd002502964a98b7881432dc42a6836b072501ce34c8a3d00e6193a038c7111032200200fcb79000a2b5a00dcb7302ea107c5ee84dd16ea0d0450a80b309b625dc0ee400b803e01c420f8b770f66001415e80a10d92282403b81f516ea008400585b70b9a006c3ce40a182e62dcc010855d01220ad413480b50fd9007e42e87b3003e1d1424a401f80e2107c5bb885d0f66007c00280a1005a0af4027807700420ad432a82c8814301c420f8b7710ba1ecc00280a1083e28245b9845b092902865ba84ed087e2edc15e807717b9006e00287b300e22ddc01682bd00ee007c00d808716e901de364895b04b5013e2aa855d0bba013c5b940718042024c04880050f6629cc15e80a10e820ad40b9807113b202bc03e825d0542161419480770bc9028642e81d081271ecc002802705ce0af42f9895912b60ca43ec87290f4101f6049807d04b9008e003802316ed01de296851f103d001e0038020804700840118169005a153415a817300e206bc5bd852d02b1008e048807716d61ecc0028023012201dc3d98005014a0282011c0230aaa157453985dd16e6284c19482bc80471ecc5ba818500460ae42e7402380ae008c00f8005014e1ecc011801f0dfa217432a40a796e6096c4ac895b015a074c394848081432dac02b83fb0242027615a817304ba0a842c240778042027442f87b3013601dc5048b7316ee04142f140778162232c00387b30122217c04d8005013a0294050807703f6029c0b981b104ba14d44ea82a10b02215432c89e105de152a058c7b3000e024442f809b000a027405280a100ee07ec1ba80a702e606c412e853513aa0a84400858110aa1c6c32c865f13c212c4177854a814f1ecc08240a58aba246453940a1851605cc12e409d813a2dd427d87b3000a02843d9895912b62fea050cb750ea215cc20f825b09222dca04dc2b90c3901de04d8076813b2dd418b8021000e2dd40c284fb127211fc20f80910f66001453980af0572129204ac317129e21cc1e6408586ba0d7c429407b849e2df454b8719053901e601d803906120a5a03bc0b104b901ce0698bde80db0a6c3c28af11bae01ec08e406184ea09c42df8dd7049d016609e88b104bd00a621c8f010b2a03043408271059619cc5ea8d8b0556045c5a08a4d04ce209c042819a804b00fc15a81d713a900165b8802116de01cc61482bd0e820ca400285cf0d2209f2002c02101222dbc03982b50e8230a415e885d000a00ec2cf8c01185603ba002cb6f00e630a415e8741000a27dc19485ca800b3bb45b780730e6e362c1288d0505361a041388e1516d63a741658d1b16420084435811716821a9445f85ad149e2c8c21c8c29057a1d041948b7700523c047be8b750afe2f5403c8087164610e47808b6f00e61cdc6c582511a0a0a6c34082711c2a2dac74e82cb1a362c84010886b022e2d043528bd50b5a15fc5ba8f7d005230a415e87410652293c45f8079004a22fc590802101222dbc03982b518520af43a0832916ee21740148b2316ea2c542bf8eb1062e13b41fd862d01da01b45188b73015602944d6842d0e6a06b438f818903d209b41aa800502d601dc50087230d9212d42eb85cf1376243c48489110322067c4e780590fd607aa012ca4d161e010c012825105361a0468d8b6b10d6045c5a08a4d161e010c79489a2804b0b6c5bb8b3f0d0a0584100824d038a29c47b4845f08fa) (ReplayFast.packedGroup 6 0x4c452380f7020600ec49d831d06fa0ac415f826d08b21154023848d038201d40728614801f2dbc0108eed0b5a3ac40038027021a04746828d1b1b3a067479480fd10d60e5470a85cf02460c3c424816916ee047415c893b013e006445f802716de020c056841f009629845ee8b7316aa025c31b892b001d02b65bb811d057224ec5b7883f1092027c00c802701fa22fc0418ab9072a04841a880ad117e2ae45b78027072a00f41d489ab141e05745e440ad96e615b420883d1182e2d540568a2682d33dec0b0812118823a7401441678fca1a1406c81c514e2268c017804282c3346c21c8f011dda16b475881370ce62f54013804b16e63dac4ce813a82bb1834116409f96de008401383e904fa027c02e872901d904ee74e84391e02009c70a85ad1d62362c08b8b41005e1eb44d1802914e22c7c1758805095e04ea0adcf6b16e62dd47be83a3028d05667768b710872058a0aac8bf0169019645f8064813b0fa404e403596e637fc458823b006905466eb8ac709fe082a074c7f70f6a03a20a6c85d042102065b885b705c202040f2414b93a6274409741499c2a28f2075c30b01d6085c518410585de152a044c8a3020902061198081018e02242a6806106e1051e342828f01b104f606987ef0c8104ee0e280d8826f06e4010411d804e2a845bc40f9804e2a845bc40d9823a03e40b0402980520082004c4230012036203cc079004104c6098802081bf1cdc06f40b1800a02c45bc412f8e162da2071cb6f01c62de2028c051004104a60028378824b009c4d541238dd22de2090c027060103de5b984dd026203da08ec201049a002411f40fd81fa2de200dc01b16f1002e0058b7880ef01dc5bc409381262de2076c0ed16f100160028b78806700240194119855a2de2086c1a716f103e6004816681eb002409140eb83e22de2066c0cd16f101d603a8b78808b002402240e780121c4a033c06716f1037639e8b7881b70bdc5bc40c380121272060c0090c3d02e62108b78816f17ac5bc40b597b62de2041c08316f102be08c8b78815b142c5bc40a7915a2de204fc4ab16f102761ab8b7881372c4c5bc408d92b22de2032c27b16f101764ad8b78809728245bc403d95fa2de201ac55d116d00260048b76805b02b45d9400996e20024010402381ea012a004cb6f006a002401180910a9a00f45b587b3013e04ac1b580a1179620a45698adf00c20c2417e810501b9002602e809f15be2b4c01e8b6b16de04ac01a80070122039c41482fd0a9a0dac0308bcb000a1ecc42f89f7013a026c30586050652163418789cf001200f45b7803516d6083442f802d00962f8410484c70dfa061a004cb75089610f4004871b03d601944008475011a2054131405d813e2b7c569803d16d62dbc0958035000e0244073882905fa02841df83c3000a1ecc42f89f7013a026c106854d005a163445f89cf014e2dd4211804b17c2131c2da818b00b9029e42f87b3000a00240be82fe813f00f45b589f70b9502765b5865903261ffa046c02116de1ecc01e8b6b046608c4082805080c3029c1c9403d804200d40038061007a01fc37085b716e1018601e8035005a10bc19d849a807b00d40d7803c80bf02bc244403d804200d45b8802d0122153401e842309de22fc02f8b6f0f660af407687410d82030c207405f8042017c15a806080bf02d4010803d16e200b421183f5117e017c1f4832f0462258c60c873f05d20ad401c86ac80c300f401a818508462dc40108007012215340738b6f0f660014057809d12e5017e01e8b710e7e00b421183f5046200844b180b50e1500f601e8b7506263dec05a8d05004200d40738b71000e0244435836b087215346eb8deb037622fc13d805f13ce274c36583f30baa0f1c10f808c80bf3bb45ba8021006a039c5b8800706d622fc13d8f01087216b47588e151bd602d4682859500c23a74165867317aa15340dd83131ef6375c1278f2910d6023c10f809f078e0234009812b1152346c4ad80c109aa2d04017804313460b6c05b84f902ca1a1431c805f1ed21bf407540b797822dc204fc035000e2dc41b588bf04f610bc048854d005a0e4c1c883e707ca22a417e80bd05f202ec569851f0aca10fc26684e9016e178201ecb71004222fc01a800706d6153404f8b6f16ea00845b888bf04f602441b5854d139604344f3803d0105027e05c80db07d204ac04f83c513ce26f44cf83b712c6147c2d740db9dda2dbc5ba8021006a039c5b88007117e09ec78084390b5a3ac470a8deb016a34142ca80611d3a0b2c3398bd506263dec6eb824f1e520244435836b0a9a087c05c83e9025622a468d895b15a62b7c06084d5168200bc02189a305b6036c1e3839105fa03e437e80dd16e63da459f8ac70546017a07cc8bf137a1f3409288f311da129c0df40db96ea22fc13d8eed1c2a039c01a80071bae165412784d5168200bc6f5821f1d3a0c4c7bd8eb101b61bf407540db9e522dc402189a316e63da427c8165054618e402f40b9816a00d40038b710042024403f82b50b6e1b6c2d5408d9dda3c042d68eb11c2a16540308e9d059619cc5ea88bf049e3ca45b882f916e63da427c8165133a18e43428a97168200bc02f82a71a3603043c28a3d104e023202fc4f90b5a3ca40468827147a1e14036805f1b15023e5b8854d013e023c1e280b90771))) (q (ReplayFast.packedGroup 6 0x34641028b7d1c2a2d02023c785008d01060138b71008a37ac01085b706d615346c582511bae01fc37081bb00f61892017c0271bae362c128824f1a0a0a6c5be8e151681004e0138dd71b160944127802116ea21745bb8ab916e23bb42a6804506d6010c6f580131bd62dd455c80271bae362c128824f0e3a013c46388a7141613946038629023e2c9c06080171c2a17dc5a08b7d152e0a6c2de89691a0a1d6418140138026042408387431192091c306853d043a208c0ab802f112a04f46828a9700da2ce2009c0270a9a375c6c58251049e1c7442e8b771146004c0888b528027079c70a861d00261a4413e816f0ff215fc06080170bee2d045be82050082346a009cdd71b1609441278d0505360a7a008c42700420044080400d96ee009c2a4802116e202441b5800d16ee2dc4010836b00922dac4318549009e0cb439c8be10caa0024420884f0112030432884b316ea282c2bf84510cca06ac38e801307da21d40d18626801b0ad4006817909ba16dc074825d0b1625dc2b582f9027e2a1c1c8406796ea15cc48040498092127c5b8836b0a922ddc02780670f6a228c06080c30afe2dd445384e480cf012442e865480932174013802100fe15245bb82b502f213745b8809106d61fdc2db825d0f6a162c17c856b07222a1c3978048809f2ddc0138b73004201ac006806700d2013a035cb7116de01ac5f0885c80d7009c5b987f70041019e15a802080cb070c5b8406396e208f4050405b96e613741cb816d01c1005600a86e080a7028c0b1405182f20ad44eb8930808f375c0cc404185360fdc682403596e6001c5bb841116e215743f6848b007e021c01082b502f2024412e806300de137412281af1576011c02080350ee202941d280ff0c6d00d65b98021000e3a746eb8d8b04a2093c1388e1505962dc404882b5140637ac5bb84110bc61fdc01f8035152e2d043528047000a15743f683e3035e13bc26e88fd01962dbc06e8eed1e523dac411824b1a0a01b451e806b02b226743cb8b730042024415a8a031bd634140368a3d02f2157412e8a83176205441248b3d1346056c2c240478042001c5b98549022a0034023404f96e201445bb404796e605e40108b770b8e162c05d81cc807f00840f18b72807b08bc0db827316e100ee7bd8b7516e63da427c8146801f003c5b84029934619340ad400f9c2a001c07c8d0500422dbc0138395007622fc05a8b6b10d61d846c58d9d03fa346c08b8b410b5a3ac409b86731e523bb400d8f6b0b7e003c01e802116de009c1ca803b117e001c5bb80b516d621ac68d8d9d01f234143b08d8b00362dcc0148e15007e090458f8091056a024c5e0855d02f216ac20f80390196150c28c403f9c2a001c07c8d0500422dbc0138395007622fc05a8b6b10d61d846c58d9d03fa346c08b8b410b5a3ac409b86731e523bb400d8f6b0bee05644ce803f0032056c4d1818d038500fe013803b00363dac5b78f290b5a3ac400380f91a0a0e5445f80b5026e19cc7768e1500422dac43587611b1636740fe8d1b022e2d042fb8159133a003c78080430872268c0ad8053160e3a74413403d9bd6046c0938f01147a10e42fb8141008626744d1815b00b6014a01dc02901f222fc0138b6f072a00840848107021e1d0c30684490eae23745b5803f012216aa014c02716de0e5415e8027008e03e468285bf0ec23bb45bb801b16e613747b580211e5216b47588e15000e36741358e9d059619cc780843917aa009c1f4858d16d621ac68d81fd1b16045c5a0802f0086268c326800f02b6014c09d8b071ef6209c51e81f31782114c6f5837b05b9006e5b783950051003e5b78027072a38542d680071b3a0084758800f1e5200ec780843900360fa4068819d1d3a163408e827105962dac68d8d050ce621ac01e8b6f004e0e5415e403d8ec2362c776811717aa2d040178043134619340ad8029807a019a00dcb6f004e0e5415e803b023a3414010806516d621ac68d8b771e52003c7be8b7516de009c1ca8e150b5a3ac40488c011d3a001442e87610126006c0278b788037107c03b801b1dda035c1848029092a03143f08db30eba02ca033c00500ee04a2032cb6f004e0e542248154808f0274010403b804e0192007c027001e00665b78395117e0462007cb6f10ba003c0038b6f004e0e54521812300320084794810d0b9e011c4358d9d1a0a07f424a874117922ed406d87c702c20b1c053400f800e2dbc0138395001e290c0918d8b00320084794810d0b9e20fc42480fd061e3bb401d804708723c042d68eb11a0a04dc3398bd51ed626745bb80c9018e2dcc2e284dd1c2a21ac6ce81fd1a36045c5a0808300ce2dbc42e4067892a1d045e481d500ce059c7bd831508d6299c4b1404796de009c1ca82bc80772dbc013801901fa22fc04183950b9e20fc4248ab916ee0ea406689ab0afe026c5e4835102b900660038b6f004e04345b5400f800e2dbc013803b16ee2dbc08e809f001e1dc41b6812516e6006409785c48033009c5bb8021023a2dbc003810d013e003c00c8f7b0ee204945b9886b02f210e47808b6f1dda16b47588007004e2ddc086811d1a0a04dc3398bd51e5204947b5899d16e613741ca8bb50aaa346c6ce819d08aa02e409d873705661e9a01dc10d16d500660108b6f0ee204945b984dd072a2ed42aa80830822) (q (ReplayFast.packedGroup 6 0x4c00480050066005400180170e52001c5b880910ee20ad442e8b77007a0104011855501be009c308871702f628ac400818304f2022c2c18025117e0412004c007002600045b9800500662dc400a80170e52002400982bc801301040048022800f004c0008b73000d002601080050c2229cc5fb4007857a006a000c0010e6e00ea000c02116e215747768091000636740168d1b03be00bc6c58b8d08723a740008eb1001e292c1378dd716fa05e4004400180422dc40178b77005a2dac20d83fb0c5a22fc000885d00160af400680211d3a000c6ce802d1a36077c13b8b7716e22dac70a82cb04de000426a8b410d4a00bc15e80051bd622fc21c8f291b16157477681f7083a008c019892d006e34144dc80c5054a01644f7858508e2089c0298006801b09b44b1800d13a200c424a400180422dac5bb862d07f6106c0178179056a157404880510a8600ac00c80a9003a0004134841d09fe0114008805a801b008415a802d16d62dc449d885d000a00bc2ae8091078208e40f480c5054a16144bc880116ea1c5c5228023132e03c2004c021000621745bb872f1b3a09dc33680051bd60ad47948e15092a18743588b410e821a945268023003e0034019841f0faa03cc12e800903f2022c0388227104e014c2828585160e0194014402d80422dc4017803913ee172a003c0430051000e00180130caa2172001c007002600140198017002a000a003c021000e2dc40488b77056a004c0028b73006a00fc3fb81790aba280c5ba825d005a2a0c2c2402d80422dcc5bb80cb0a1e00b200cc02103ca09b441a40018002006200dc0010035011600080ea801700040054041800201da01ec001016100ee00080ec80730004071400580020012019c00104b500c6000805516f100be00080dc805b000405b401f8002007a013c001015d008e0008bc8802f0004046401580020172009c001064d0046000804a801b1774000c00116dd000e15e80128003000c0088b710042009c2db82b5001a098c1198015004e00845b882b5001a098c3da82bd0006000445f86d3002500564b181e5029622fc61e40138e5212fa008cb6b13e62f3406a895112aa050a006c003001a008445f80cf0da6004445f89d3187900463bc802716e216dc048854d056a000c2d58c0100720b84040839300c200040168a830f6a0af40a6400d8042009c15a8b77007a22fc4f789b88013375c3c28149044a37fc7008b1f100a2072001cb6f16e22ddc00980270a9a03d42c884230066039c5db82330f6a00842db818b06d602440018067184e0ad427683170ae6217424a809910aa1364004836b004202442a6858d117e0e64095894300c60abc184400996d60fec3168015026a1f4c03c804d172e02f4077835b117e0bf40f640038042009c0048d8b00262ddc01984ed084621740068f69009e3ca427c8e9d00ae385400880490b22163c5b88eed005e00ec02280e70006268c4ce8deb0f6a005c5db80bf1a320a8c0a280d909b2071417182bb0492008c1df83c30272054c1558d0513ee23ea011cd1916ee009c5b880451bd60dac0108091062e15cc6eb80a110e221cc1f28553012a2a3c3b4868914d634140964011802600cc02b8b6b16e2000e5bb80210c5a00441fd802700fe013c15a84ed062e11842b9842310ba1534048836b01ce008c0c585b71832011c51880410c6a1ed45db8ae30b2202ac018807905d20f1c1df83c31006026405e80030b7203ec0b2818f0a0e042c172405780262ddc211885d16e2039c3da84948093008c5b8400980262ddc0048b70808301f402f403396ee004c019800916e100ce70a8013001a2ddc0208d8b08463c045b88eed008a10e40738deb002e09440138dd7049e09c47588f691e523a742d682cb0ce62f544ce803316822df454b820505360a04069814e80832ddc009842310ba2dc407387b50929004e5ba80130e6e010455c871d10ba2ddc0278be11312015c3068049097d015e027870514de2ae439b871d10ba2ddc3bf87550eae01264538b71180e15341b580c08083041c08984be802700347b48f290026267401d800d1ed23ca4009899d1b1609440138dd7049e09c47808eb116e23bb421c8bd51d3a16b43398e15059500ee7808b711dda10e45ea8021004e2dc42db8d8b04a2375c127827116ee3a7401d8e1505961a945a0804116fa367414d8c3300d100ee0138d8b04a2375c12782711a3208145be866d00921a92009cf290026268c006803a8027004c01740478042009c048854d00fe0052017cb770042009c5b885b7008600bc0238d9d13a201a42c68b6a808f009c5b880451bd6375c6c58251049e015c0208d19040a2e345be804680af00845b8802706d615346c582511bae015c00b89d100d601fc1fd81330376023c10f8e15053a08941018b8c80d716345b540579dda3a74051402f80d62ddc5b88027008a37ac6eb8d8b1a0a0a6c3c2802f1dda01b45bb84f700422dc40138d05005e062c2db80910a9a3854037807f00ae00541fd85cd085e0c44558835b0b220212037cb77004e2dc40228deb1bae362c14d878500423bb45b58d1900e63a74051406d9d3a028c70a8a3c80d73a746828b7716e2009c022802f1dda028c70a817080d306bc27b802100fe015c1fd862d0b9a1b845cb850906220bf40af4049804e375c6c58251049e) (ReplayFast.packedGroup 0 0xb6f00260af4010800116e6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40004000810a000008080000400000000000000048010000420200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40004000810a000008080000400000000000000048010000420200000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40004000810a000008080000400000000000000048010000420200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 58, 76, 87, 90, 154, 175, 183, 205, 207, 212, 219, 234, 250] 0x40004000810a000008080000400000000000000048010000420200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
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
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j12.mp hpred)
