import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1be35c4f85f)) (.fork (leaf 0x15a2444688b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xca15422843) (leaf 0x2023e440879)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1d22a452889) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xdb5af24a)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x124e42274))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xbd5732e4)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x2023c460881)) (.fork (leaf 0x1622bc48831) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1e61d439853) (leaf 0xf45e1258)) (leaf 0x1ee3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1aa2d44a893) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1ba36c668cb)) (.fork (leaf 0x1822f45d8ad) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x15e2ac5382f) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xe65c5388)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1de33c5786f)) (.fork (leaf 0x15629c51883) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xce19431823) (leaf 0x121812)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xba1540e815)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0x101dfc260)) (leaf 0x1ba36c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 12 3 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(prev h 3 6 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(inc h 19 4 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(prev h 15 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(inc h 23 3 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e639c718c3)) (.fork (leaf 0x16224447889) (leaf 0x11161b434))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1de39c578a7)) (.fork (leaf 0x1f62ec598ab) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ea3545a875)) (.fork (leaf 0x1da2b45282d) (leaf 0x144681286))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe0dba24c)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13c848))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xc4d82302)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2402803004003004)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0xfbdf03de)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1de39c638a7)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x138840))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xb4561234)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1161fb)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0xecdd2254)) (leaf 0x1b23544a855)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ee3cc69873)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x123896)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x14624c41803) (leaf 0x107607262)) (leaf 0x1fa3746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 13 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 5 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(prev h 21 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 1 2 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 17 3 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 24 7 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x202384688a1)) (.fork (leaf 0x19e2bc4888f) (leaf 0x134838))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1be35c4f897)) (.fork (leaf 0x17a2ec5583b) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f23d4728d5)) (.fork (leaf 0x15e2b45582b) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xdd5b3364)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1be2844f897) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xc157b2f4)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x5b036)) (.fork (leaf 0x1e22c456831) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xf85e925a)) (leaf 0x3d86f0d81ae3484b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1de3a4738a7)) (.fork (leaf 0x16e27c4c897) (leaf 0x118e2a452))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1ee3cc738e3)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1de2bc5388f) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0x1298a2)) (leaf 0x1ea354698c5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13666527e))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x122894)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x14227c1081f)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1021fc3b85f) (leaf 0x103e003fe)) (leaf 0x1f636c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(prev h 12 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 4 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 20 5 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 63 [64, 59, 47] (by decide)),(prev h 23 7 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ea394718c5)) (.fork (leaf 0x340580a012223846010) (leaf 0x11462126a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1622bc5388f) (leaf 0x146685508))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xe3dc024e)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1822844f891) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x10115f) (leaf 0xc8589310)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x12222408809)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14b866))) (.fork (.fork (leaf 0xf21dc33837) (leaf 0xff5f725e)) (leaf 0x1c23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1722844c889) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xb8569236)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14785e))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0xf05d9256)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16e2bc53827) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xd219422825) (leaf 0x124898)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xde1ac2784b)) (.fork (leaf 0x1722dc5a839) (leaf 0x150870))) (.fork (.fork (leaf 0x1922a444809) (leaf 0x109e0c416)) (leaf 0x1fe37c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 14 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(bitC h 46 0 0 (by decide)),(prev h 6 7 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 22 5 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 2 3 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 18 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(prev h 25 5 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2023846e8d9)) (.fork (leaf 0x19a2b44680d) (leaf 0x10de14266))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1f22e45a839) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x142854))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xdc5b1360)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1f23a473869)) (.fork (leaf 0x11519b) (leaf 0x125e44486))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xbf57723a)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x87)) (.fork (leaf 0x1822c456891) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0x12d82a)) (leaf 0x1ee35c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1de3a4738e3)) (.fork (leaf 0x111195) (leaf 0x117e2844e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1ee3cc6b8d3)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x2023e4748b9)) (.fork (leaf 0x1de2bc5582f) (leaf 0x1458da))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xe75c738c)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xce595242)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x102dfe3fa)) (leaf 0x1b634c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 12 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 4 3 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 107 [99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 15 6 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 8 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 23 5 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1d2394718a5)) (.fork (leaf 0x1a224446889) (leaf 0x1358ba))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1f62ec5589b) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x145683504))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xe2dbe24e)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1da3946686d)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xc6d8623e)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x11620c05803)) (.fork (leaf 0x1e62d459893) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x12f82e)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1b22644b889) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xb6565234)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x2023f47a8ed)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0xee5d53a8)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1f63cc59873)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xda1a432825) (leaf 0xd5da4246)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xea1942a845)) (.fork (leaf 0x1822e45b8b5) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x15224444809) (leaf 0x108e0a264)) (leaf 0x1c237c6d8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 14 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 6 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 1 6 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(prev h 17 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 10 6 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(inc h 25 3 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ce394718a3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x110619430))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1762bc5588b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xdf5b736c)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1f23a472869)) (.fork (leaf 0x13e26c4b81f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xc357f23c)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x73066)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xf21d439865) (leaf 0xfadee25c)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ee39c71867)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xb255d2b8)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1de2fc5782f) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xeadce252)) (leaf 0x1ba3646a855)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xd1d9c336)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x16e29c4b837) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x105e04262)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 13 4 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 5 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 21 3 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 0 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 16 6 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 9 5 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 24 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1d239462865)) (.fork (leaf 0x16625c49883) (leaf 0x11562326a))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1be35c678c7)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1de2c45788f) (leaf 0x148689288))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x128820)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1c22844f821) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xca58d240)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17a2e45a8b3) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1ee1dc39867) (leaf 0x1005f925e)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d239c728c9)) (.fork (leaf 0x17627c4d893) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xba56d236)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2023fc78881)) (.fork (leaf 0x1622bc54831) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x108a0f) (leaf 0xf25dd256)) (leaf 0x1ee37c6c8d7)))) (.fork (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1722a453889) (leaf 0x141852))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xd95ab248)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xea1cc32863)) (.fork (leaf 0x1f22e45b899) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x15623c45883) (leaf 0x10ae0e41a)) (leaf 0x1fe37c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 7 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 90 [89, 92, 94] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 59 [57, 51, 123] (by decide)),(inc h 22 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 2 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 18 7 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 11 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(prev h 25 7 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x116a2b)) (.fork (leaf 0x19a2b44688b) (leaf 0x10d613266))) (.fork (.fork (leaf 0xca15424845) (leaf 0x2023fc4087f)) (.fork (leaf 0x1f22e45a899) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1d22c454889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xdbdb035e)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x125643484))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x11d80a)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x85)) (.fork (leaf 0x1822c4568a9) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0xf55e3258)) (leaf 0x1ee35c698c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1aa2d44a815) (leaf 0x11762744c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1de2fc578ab) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xe6dc638a)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x2023c4778d1)) (.fork (leaf 0x1c62cc51883) (leaf 0x133e604be))) (.fork (.fork (leaf 0xd619431843) (leaf 0xcd593242)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x13e25c0f817)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1021e43b869) (leaf 0x1025fd3f8)) (leaf 0x1be36c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(conC h 10 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 12 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(inc h 19 6 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 15 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 8 3 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(prev h 23 4 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ce38c51863)) (.fork (leaf 0x14224446889) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1622bc568ab)) (.fork (leaf 0x1f62ec5989b) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x144e82502))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12789e)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x11f88e)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1e62d4598a3) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0xfcdf225c)) (leaf 0x1c23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ee39c63867)) (.fork (leaf 0x1422644b889) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xb5563234)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x2023f47d8dd)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0xeddd4254)) (leaf 0x1aa3144a855)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1408d0))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xd4da2246)) (leaf 0x1da3346284d))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1722dc1c837)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x18628c41803) (leaf 0x132834)) (leaf 0x3b83f0700dd1b43504e05c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(inc h 21 7 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 1 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 17 5 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 10 4 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 25 0 (by decide))⟩,(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e639c728e3)) (.fork (leaf 0x19e27c4788b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x101147) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1762b45588b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xdedb624c)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x11e88c)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x6a054)) (.fork (leaf 0x16e2d4598a3) (leaf 0x159eac556))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xf95eb25a)) (leaf 0x3d86f0d81ae34863056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1de39c718a7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1378be))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xb155b2b4)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1de2bc5382f) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xe9dcc252)) (leaf 0x1aa34c4a855)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ea3cc71873)) (.fork (leaf 0x16a2b4548a5) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xd159b244)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x15a29416825)) (.fork (leaf 0x17e2dc4b837) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1021fc3783f) (leaf 0x1318b2)) (leaf 0x1c23746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 13 3 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 20 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 0 3 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 16 4 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 9 4 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ca38c62865)) (.fork (leaf 0x13625449883) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ba354668c5)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17e2c45788f) (leaf 0x1448d8))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xe45c124e)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e23bc678af)) (.fork (leaf 0x14227c48821) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x120890)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x15222414809)) (.fork (leaf 0x1e62ec598a3) (leaf 0x160eba296))) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0xffdf825e)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1b22e44c889) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xb956b236)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1822c4578a9) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xf15db256)) (leaf 0x1b235c698c7)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15229c52889) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xd85a9248)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xea1cc2a853)) (.fork (leaf 0x1822e45b899) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x13623445883) (leaf 0x10a60d418)) (leaf 0x1fe37c6d8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 14 7 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 22 6 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 2 5 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 18 5 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 11 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(prev h 25 6 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2023846c8d1)) (.fork (leaf 0x15e27c4888f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x102145) (leaf 0x1de33c5788f)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1762bc568ab) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xdcdb2362)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1d239c54869)) (.fork (leaf 0x14227c4d81f) (leaf 0x126645488))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xc05792f0)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x4f01e)) (.fork (leaf 0x1e22c456891) (leaf 0x149862))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0xf75e725a)) (leaf 0x3d86f0d81ae3184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1d239c718a7)) (.fork (leaf 0x16e2644b893) (leaf 0x118629450))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1d239c728e3)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1de2fc578a7) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xe7dc838e)) (leaf 0x1ba35469895)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe619431823) (leaf 0xcf597242)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x104a07) (leaf 0x1035ff3fc)) (leaf 0x1f636c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 12 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(prev h 33 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 4 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 20 3 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 15 7 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 8 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(conC h 1 (by decide)),(prev h 23 6 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1da394718a5)) (.fork (leaf 0x1a228448889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1f62ec5583b) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x145e84506))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xe35bf24e)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1c22844f899) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xc758730c)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x14620c11803)) (.fork (leaf 0x1762dc59893) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xf21dc39867) (leaf 0xfedf625e)) (leaf 0x1f23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1722644a889) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x11b806)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1822c4578ad) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x12b826)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1e638c59873)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xd65a5348)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xda1ac2684b)) (.fork (leaf 0x1722dc5a899) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x15226444809) (leaf 0x10960b414)) (leaf 0x1c237c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 14 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(prev h 6 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 22 4 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(prev h 10 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(prev h 25 4 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e6394718c3)) (.fork (leaf 0x12223c46889) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1622b45588d) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xe05b924c)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1d239454869)) (.fork (leaf 0x1be27c4b81f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xc3d802fe)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x2102202402803004)) (.fork (leaf 0x1762d4598a3) (leaf 0x14a864))) (.fork (.fork (leaf 0xfa1d439865) (leaf 0xfb5ef3dc)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1ce38c63867)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xb355f2bc)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14685c))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x12a824)) (leaf 0x1b235462855)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f63dc79873)) (.fork (leaf 0x16a2b452825) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xea1a432863) (leaf 0xd2d9e33a)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1622b41882d)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x14e86c))) (.fork (.fork (leaf 0x14622c41803) (leaf 0x106605262)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 13 6 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 5 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(prev h 21 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 0 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(prev h 9 7 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(inc h 24 5 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13683c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1de2c45782f) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xe5dc4250)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1de39c6786f)) (.fork (leaf 0x1121a1) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xcb58f240)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x130830)) (leaf 0x1f63746d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1d239c72869)) (.fork (leaf 0x17627c4d88b) (leaf 0x13a844))) (.fork (.fork (leaf 0x102159) (leaf 0xbc5712e0)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023f478881)) (.fork (leaf 0x1822c457831) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12c8a8)) (leaf 0x1ee3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1622a452889) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x12581a)) (leaf 0x1de33c658c7))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0xee1cc33863)) (.fork (leaf 0x1822e45a899) (leaf 0x1518f2))) (.fork (.fork (leaf 0x19626c45883) (leaf 0x1338b6)) (leaf 0x1be35c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 15 3 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(bitC h 15 1 2 (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 7 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 109 [110, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(prev h 3 4 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 103 [101, 99, 119] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fe37c6789f)) (.fork (leaf 0x19a2444688b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023f44087d)) (.fork (leaf 0x1722d454839) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1722c454889) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xdbdb024a)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e23a473869)) (.fork (leaf 0x1b62ec4d893) (leaf 0x125643274))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xbdd742e6)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x5)) (.fork (leaf 0x1e22c457831) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x1e61d439833) (leaf 0xf4de2258)) (leaf 0x1be35c69897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x112a23)) (.fork (leaf 0x17e2bc5588f) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xe6dc6250)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x2023c4778e9)) (.fork (leaf 0x1c629c51883) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x121892)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17a2d452895) (leaf 0x14c868))) (.fork (.fork (leaf 0x108177) (leaf 0x1025fd260)) (leaf 0x1f637c6d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 12 4 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(prev h 3 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(inc h 19 5 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 15 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(bitC h 58 0 3 (by decide)),(inc h 23 4 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e639c718a3)) (.fork (leaf 0x1a224447889) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1762cc5583b) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x144e82286))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x12781e)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x11f80e)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x640a813024043084)) (.fork (leaf 0x1762d459833) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0xfc5f13e0)) (leaf 0x1c23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1de39c53867)) (.fork (leaf 0x13225c4a889) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xb4d62234)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x2023f47d8ed)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xed5d3254)) (leaf 0x1ba3544a855)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ee3cc59873)) (.fork (leaf 0x16e2bc548a7) (leaf 0x140850))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xd45a1246)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xee1cc1b833)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x18624c41803) (leaf 0x10760740c)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(prev h 21 6 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 1 3 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 17 4 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 10 3 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(prev h 24 7 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x15e27c4788b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1f62f45d89b) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1762b4558a3) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x12689c)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e23a472869)) (.fork (leaf 0x1be2844f81f) (leaf 0x13b846))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x11e80c)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x5d03a)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xf8dea25a)) (leaf 0x3786c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1de3a473867)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13783e))) (.fork (.fork (leaf 0xba15429845) (leaf 0xb0d5a2b2)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x15e29c4782f) (leaf 0x14c691520))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0xe95cb252)) (leaf 0x1aa34c62895)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f63d479873)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xd0d9a244)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xda19416825)) (.fork (leaf 0x1722dc4b837) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x1021fc3b83f) (leaf 0x131832)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 20 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(prev h 0 2 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 16 3 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 9 3 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ca38c628a5)) (.fork (leaf 0x12e25449883) (leaf 0x114621440))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1de2c4578a7) (leaf 0x144858))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xe3dc037e)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1e23bc738af)) (.fork (leaf 0x1c22844f891) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x10c15f) (leaf 0x120810)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1322240c809)) (.fork (leaf 0x1e62dc59893) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0xff5f73ec)) (leaf 0x1f23646a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1b22844c889) (leaf 0x12163b272))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xb8d6a236)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1622bc56831) (leaf 0x1478de))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0xf0dda256)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ce2bc53827) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0xd7da8248)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1a233c2884f)) (.fork (leaf 0x1822e45b8a9) (leaf 0x1508f0))) (.fork (.fork (leaf 0x11e23445883) (leaf 0x10a60d264)) (leaf 0x1be36c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(prev h 14 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(pinD h 7 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(prev h 22 5 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 2 4 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 18 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 11 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 25 6 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2023846e8a1)) (.fork (leaf 0x19e2444788b) (leaf 0x10de14426))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17e2f45d89b) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xdcdb224a)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1d239c64869)) (.fork (leaf 0x14227c4d897) (leaf 0x126645274))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xbfd782ee)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x4e01c)) (.fork (leaf 0x1822c456831) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x12d8aa)) (leaf 0x3d86f0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1d239c718c7)) (.fork (leaf 0x13e2644b893) (leaf 0x11862926c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1f63cc6d8d3)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x2023e46c8b9)) (.fork (leaf 0x17e2bc5388f) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xe7dc8250)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x16a2a4528a3) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xe619431843) (leaf 0xced96242)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xba16c0e81b)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x102a03) (leaf 0x1035ff260)) (leaf 0x1f636c6589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 12 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(prev h 4 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 15 7 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 8 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(conC h 0 (by decide)),(inc h 23 6 (by decide))⟩,(up h 109 [101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1d239471865)) (.fork (leaf 0x16228448889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1762ac4d83b) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x145e84286))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xe2dbe37a)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1da3945686d)) (.fork (leaf 0x1822844f899) (leaf 0x12d653278))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xc758723e)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x12620c09803)) (.fork (leaf 0x1762dc598a3) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0xfe5f525e)) (leaf 0x1f23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1422644a889) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb6d66234)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1622bc568a9) (leaf 0x150699530))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0xeedd63aa)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e638c69873)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xd5da4346)) (leaf 0x1ba3344684d))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xde19c27847)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x19224444809) (leaf 0x10960b264)) (leaf 0x1c237c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 14 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 6 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 22 3 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 1 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 45 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(prev h 17 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(prev h 10 6 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(inc h 25 4 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ce39471863)) (.fork (leaf 0x19e2bc4780f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1da394568a5)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1762bc5582b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xdfdb824c)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1d239464869)) (.fork (leaf 0x17e27c4b81f) (leaf 0x12964b276))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xc357f2fc)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x79072)) (.fork (leaf 0x16e2d459833) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xf21d439855) (leaf 0xfb5ef25c)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xea15429815) (leaf 0xb2d5e2ba)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14d693524))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0xeb5cf252)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xd259d338)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x12622c41803) (leaf 0x105e04406)) (leaf 0x1fa3746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 13 5 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 5 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 21 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(prev h 0 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 16 7 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 9 6 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(prev h 24 4 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ea39462865)) (.fork (leaf 0x1a626c49883) (leaf 0x115623444))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1de39c678c7)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1622bc4782f) (leaf 0x148689510))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x1288a0)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1de39c678af)) (.fork (leaf 0x3403805089e13826048020) (leaf 0x13e84c))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xcad8e240)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xba1340e80d)) (.fork (leaf 0x1ea2d459895) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x1005f93f0)) (leaf 0x1be3746d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1d239c728a9)) (.fork (leaf 0x1b627c4d893) (leaf 0x12363f272))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xbbd702de)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x2023fc60881)) (.fork (leaf 0x1822c457891) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1021c437869) (leaf 0x12c828)) (leaf 0x1be3646b897)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1d22a453889) (leaf 0x1418d2))) (.fork (.fork (leaf 0xda19422825) (leaf 0xd9dac248)) (leaf 0x1de344678c7))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xde1ac33863)) (.fork (leaf 0x1822e45a8a9) (leaf 0x151872))) (.fork (.fork (leaf 0x15626c45883) (leaf 0x133836)) (leaf 0x1fe37c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(low h 80 [79, 78, 76, 72, 112, 16] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 7 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(prev h 22 7 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(prev h 3 3 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 11 7 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2023846f8d9)) (.fork (leaf 0x19a2b44888d) (leaf 0x10d613424))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1da3345688d)) (.fork (leaf 0x1722d44c839) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1d22e454889) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xdc5b124a)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3343685d09e13826c4901a) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x11d88a)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x7)) (.fork (leaf 0x1e22c4568a9) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0xf5de4258)) (leaf 0x1ae34c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x2023e4748d9)) (.fork (leaf 0x15e2ac4782f) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xe75c7250)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x2023c4748d1)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13466127c))) (.fork (.fork (leaf 0xd619431823) (leaf 0xcdd94242)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x4207c0e81b)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x102dfe260)) (leaf 0x1f636c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 12 5 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 77 [78, 79, 73, 93, 109, 13] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(inc h 19 7 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 15 6 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 8 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(inc h 23 5 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1d2394718c5)) (.fork (leaf 0x16224446889) (leaf 0x13583a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1762cc4d83b) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x145683286))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe25bd24e)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1da394668ad)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x12c651278))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xc658523e)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16a2cc51833) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xf21d432855) (leaf 0xfcdf23e2)) (leaf 0x1f23646b8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1722644b889) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb5d64234)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2023f47d8bd)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0xee5d5254)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xd55a3246)) (leaf 0x1da3746688d))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x20230440841)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x14f86e))) (.fork (.fork (leaf 0x13224444809) (leaf 0x1328b4)) (leaf 0x1151dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 14 3 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 6 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(prev h 21 7 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 1 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 17 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 10 5 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 25 1 (by decide))⟩,(bitC h 45 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ce394718c3)) (.fork (leaf 0x19e2bc4788b) (leaf 0x110619268))) (.fork (.fork (leaf 0x107147) (leaf 0x1f636c5d89b)) (.fork (leaf 0x17e2ec5589b) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1762bc558a3) (leaf 0x14267d284))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0xdf5b724c)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1be27c4d897) (leaf 0x128649276))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xc2d7e23c)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x72064)) (.fork (leaf 0x16e2d459893) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12e82c)) (leaf 0x3d86f0d81ae34863096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1de39c71867)) (.fork (leaf 0x16e27c4b893) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xb1d5c2b6)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xea5cd252)) (leaf 0x1ba3646a895)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13766727e))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xd1d9c244)) (leaf 0x1ba3346588d))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xee19c1b827)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1021fc2f83f) (leaf 0x105603262)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(inc h 13 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 5 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 0 4 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 16 5 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 9 5 (by decide))⟩,(up h 102 [101, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 63 [64, 47, 31] (by decide)),(inc h 24 3 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1da3a472865)) (.fork (leaf 0x13625c49883) (leaf 0x114e22442))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1da394668c5)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1de2fc588af) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xe45c1380)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1822844f821) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xc9d8c240)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x19222424809)) (.fork (leaf 0x1e62ec59893) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xee1cc33837) (leaf 0xffdf83ee)) (leaf 0x1f23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xb9d6c236)) (leaf 0x2023045c8a1))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1e22c4578a9) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x10416f) (leaf 0xf1ddc256)) (leaf 0x1ee3646b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1622a453889) (leaf 0x13be704de))) (.fork (.fork (leaf 0xea1b432825) (leaf 0xd8daa248)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x20238440861)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x13623c45883) (leaf 0x10ae0e264)) (leaf 0x1be36c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(prev h 14 7 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 7 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(prev h 22 6 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 2 6 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(bitC h 54 0 1 (by decide)),(inc h 18 6 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(inc h 11 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(inc h 25 7 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2023846c8a1)) (.fork (leaf 0x19e27c4888f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x103145) (leaf 0x1ea3545a895)) (.fork (leaf 0x1f62f45d8ab) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x15e2b45588b) (leaf 0x14167b284))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xdd5b324a)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e23a4728c9)) (.fork (leaf 0x14227c4b88f) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xc0d7a2f2)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x5a034)) (.fork (leaf 0x1622b448831) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0xf7de825a)) (leaf 0x3d86c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1d239c71867)) (.fork (leaf 0x1ae2644b893) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1ea3cc728e3)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1fa3ec798db)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xda1ac2582b) (leaf 0x129822)) (leaf 0x1ba35469855)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1f63d4798e3)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13f84e))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x122814)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x103e00260)) (leaf 0x1b632c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 93 [94, 85, 125] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 12 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 4 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 20 4 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 21] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 23 7 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1da39471865)) (.fork (leaf 0x1a22c448889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x146685286))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xe35bf37c)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1da3345686d)) (.fork (leaf 0x14227c4c821) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xc7d8830e)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x18620c21803)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xf21dc39837) (leaf 0xfedf63ea)) (leaf 0x1b235c4c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1b22644a889) (leaf 0x139842))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb7d68236)) (leaf 0x17e2bc4f83f))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1622bc56891) (leaf 0x150e9a532))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x12b8a6)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x124818)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xbe16c2784b)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x19226444809) (leaf 0x109e0c264)) (leaf 0x1be36c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 14 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(prev h 6 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(prev h 22 4 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 2 2 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 45 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 25 5 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e6394718a3)) (.fork (leaf 0x14224447889) (leaf 0x11161b268))) (.fork (.fork (leaf 0xd212423809) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ea3945a875)) (.fork (leaf 0x1622b45282d) (leaf 0x143856))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xe05b9370)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1e23b4728cd)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xc4581300)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x610a212422843084)) (.fork (leaf 0x1762d459893) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xfa1d439855) (leaf 0xfbdf025c)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1ce38c53867)) (.fork (leaf 0x1ae27c4b817) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x11a804)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x3f43f87e0fb1d43685d07a)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1468dc))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x12a8a4)) (leaf 0x1ea3646a855)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1ca2d452825) (leaf 0x13866927e))) (.fork (.fork (leaf 0xd219431845) (leaf 0x123816)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1622bc1882f)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x18622c41803) (leaf 0x106e06262)) (leaf 0x1c23746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 13 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 5 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 21 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(low h 125 [126, 127, 117, 109, 93, 61] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(inc h 24 6 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x16a2644a893) (leaf 0x1368bc))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1a233c668cb)) (.fork (leaf 0x1822f45d8b5) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1de2bc558a7) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xe65c5250)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1fe3bc678af)) (.fork (leaf 0x14e29451883) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xce19431843) (leaf 0xcbd9031e)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17a2e45a895) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x1308b0)) (leaf 0x1f63746d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xbcd722e2)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x2023e478881)) (.fork (leaf 0x1e22c457891) (leaf 0x148860))) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0xf3de0258)) (leaf 0x1b235c63897)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1722a452889) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x12589a)) (leaf 0x1de33c6388f))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023c440871)) (.fork (leaf 0x1822e45a839) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10c611266)) (leaf 0x1be35c6785f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 15 4 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 7 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(prev h 3 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(inc h 19 3 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 26 3 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11ba261c4eb0ab91306498872d0f1512fe4a78905115a25b225cc00912aa22dc4958976896f24044918488893b17ec23b44998c92192c4d344938e0a28ec384448f9216243c133448991ee292c47944879042208c1ba44778e2a1c3c1bd44759326060409b81c088e7101c38a86f288df1e6c23742498492092c1a4447184f61db4237c79f06f5013e02785c688db13ac41184c688d7159c510856087730edc1dc85e088d30344069837688cf1cac397837484f726543b4827b0ed91196120823d0691118e02680a6848b091c122834888bf38dc72343e587ca31ea227c3e518f111361f28c7688970f9463a444787ca31ca05fc0bf170d10ee05f8b84887302fc5c14437817e2e0221ac0bf16fd0f161e28b7888670f145bb442f878a2dd2216c3c516e510ae1e28b70878f0f1c5ad4429878e2d62213c3c716ad10961e38b5488470f1c5a9442187c62be220fc3e315ed10761f18af487fb0f8c57943fb87a62b5a1edc3db158d0fe61ed8ac487bb0f7455c43e787ba2ada1e6caa907ce0f3454d43f787ce2a5a1fac985088d084e4c3821287e7266449886af10cd0fc62b38a0d0ac90fbe272856487db15ac26a852a87d712c425989a687d303244c643e598de000463843df96ba13745af43d78bd217ac2f685ef06f61c9439389a687ab07d427785dc87a3013402343c7969e0e345a843c596da2dbc27843bb96ba27545af43b5971214445c540bf96f60e445be40b5964602d4592400b80162cd45918b25076a002c1f083e3166a02fc5748af91616002c59b8b1316390ed657e89cf15fd02fe5928b2315be2714570400b87d202fc1f18afb07c22bb41ef8add07b62b341e283bb078e0f441ea83b5001639147218a5c8017002c53543b5876a29e21eac3d515050f461e88a90878f0f1c55043bb87762ac21e2c3d7157d02fe1f183e107a60f6c1ee8b0f16222bf457f8af915d22bac56f8ae115b22b1c55c80bf079a0f1454c8a9b152a2a240828a86817f2aa45518aa5017e0f921f4cb1316410f9e1f38a8506fa2a1a1f3c3c515110f9624a898c87c72bbc1c78af087c30f4c1ef8ada87a70f841f183d3079a0f145558aad154a2a6454d8a95151203fc54343e387ba2aea1f0c3db15910f7e1ef83dd07ae2af21efc3db15950f76559800315690f6e560838515850f5e1dd83d3155d0eee1e383bb153d0f1e1e883c7151d0f461ea83d115010f561ea83d71c86390452d43d7801629a21eac3b514ed0f4e1dd83cd15390eee1e383bb15190f1e1e883c714fd0f461e883d31c8238fc52c43d38016299a1e8c3b514e90f361dd83c515150eee1e383bb14f90f1e1e383cd1c7e38f452b43cd801629921e3c3b514e50f161dd8a7b078a0f1c71d8e3914a50f1e0058a60878b0ed453743bb87760f1471e8e3b14a90f160058a62877729c41dac98714d9002e4c18a5e80130024502800a874b0024501800a87470024500800a872b00244ff800a872700244fb800a800f00244f3800a800b00144db8006872300144da8006871f00144d98006800700144d88006800300044d78002871b00044d68002870b00044d5800286fb00044d4800286f726244c289a286ef261c4c189a086eb26144c4899e8693260c4c3899c8687002c4c080088633002c4bf8008862f002c4be8008862b002c4bd80088607002c4bc8008860325bc00542ff92d6002a17bc96900150bd64b3800a85df259400542eb92c6002a171c94b00150b864a4800a85bf251c00542dd918e002a166c8c500150b2e461800a856f204400542b5901e002a158c80d00150a3e405800a851720240054287900e002a142c6c1000d0a0e35e800684fb1aec003427b8d72001a132c6b7000d098e35a800684c31acc003423b8d06000a11cc67f000508de33e8002845719ec00142298cee002a111c67500150886339800a843f141c003421d8a0a001a10dc503000d08662808006842313fc003420f89fa001a103c4fb000d080e27c800683ff13dc00341ed89ea001a0eec4c3000506be2608002835b12fc00141ab88ea001a0d3c473000d06962388006834711bc00341a188da001a0cfc46b000d067623480068337119c003419788ca001a0c8c463000d062621d8002830f10dc001417b886a000a0b7c4330005055e2178006829f10b4003414b8856001a0a3c429000d0516213800682871094003413d8846001a09dc421000d046620f8006822f1074003411587fa000a089c3fb000504461fc8002821f0fdc001410587ea000a07fc3f3000503de00383f1000903b600383ef000903ae00383ed000903a600383eb0009039600383e90009037e00383e70009037600183e50001036e00183e30001031e00183e10001030600183df000101d600183dd000101ce00183db000101c61eb800880df0f54004406d87a20022035c3c7001101a61e2800880cf0adc0044065856a0022031c223000901761108004808b087c0024043843a0012020c219000900f60ff80008077045400240398222001201bc0ed000100d60758000806701bc002403180d20012017c065000900b603180048057010c00040218082000200fc03700090076002801f000d006e002801d000d0066002801b000d005e0028019000d00560028017000d004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x22c57f407f883a2c8c491898b16262c5c1ee8afd00fe2bfa49cc1e9039524de69987851a6924b64c98633145218da412c22d04620d22049c9330b5e2092047c093011e0d22260c6af098124ae5de8573177d14d629a8996924f0b1c1a440cb819626321ffc37d0d92105c1ff47b7931601f406b80a887df15ac1f747b18f621edc4d348cd919a2a9a20ec41d165919ee33d8e0c924b19ec7054923883a2cba459c8b315a521d643a8ae28ed3265434c87e30ed1247e4c78443122f263c2f685ca922b30442f88c1292230d7c1b882bb06a9243e4c785eb09aa173a3d0cd330f4234d2206c65f081a159a0b9c58102e60dec0028376921b31540fa8c5291fb307c6088c1313c923a6671871719c902964c580a7138e029245ec65f0c610dc645e83711331236e086832491b309241cb486b86de0fea335c70909261ac4191466388861f8c2aec47710d60dea245c0950395107e4828901134d0fee4f6835487c71e743cc89a687c3117427a41f58cc6264c0fa866b13190f4e4c981d103850f1e0c1818106910f1622e849e877713bc2ae432184ea1e844ca40bf8642266205ac37d07fd02ce4c785cf143a172a04dc4e70bd6177a005c3bb11b202fc1e283db16d60f1c20f83fb00160f4c1f083e316962ce45a68afd162602cc57e8b39159e026c4c540b395ae2bac05a8aff15fa2cec59c8adf15c202cc245898c816b2be45738af7161a2c7405a8b3087f70fec5838b131635107e589841f163a2ccc0058b4c91b30ed45ca43bb974e2e9446c83bb172d23661ed8b67086610ec214c3b517250f6e21488d9083a2ccc1ed841f163d23665a4841d165a2c8c5928b471676274459c441d87b62c4c58d43dd879a2c0a1edc3cd07f62c221e6c41d11b2236c1ed83dd119a0f3246dc8b315a9236643a8ae4919b2a8c20d8aa4919731840038c62918f32840028ca2918b1b2c6574801900226346b882ad1ae520066b888011ae5230e46189971bbe22a46ee48c39bba0d846ef467b8cf638244068e068cf7265c33d48b99c4e0e9471444219c5e0024718441f87f62c34210887507c22ba21fdc41f117222cc1fd48b990ea2b9a459cacf131e2b44222898a9143324c3588c94912f265c15d84fa9123263c484888589b6171a43bc4ef0cb2178a43acadf08c22b82437ccdd19e233cc6718ce519ae27cc667450589de1964282486d89ca158a435c6930ded098637886f7080e09841bd48618fc21f7c4d3485b8bda17ac23b4859931e136c4c789090c9a1732429c5cd131d214626d85cc8e371c6c1bd484d931a114425081a50bc10cde6e183371b89212e4c7820303da1722107c98f02ae0dec107821b0b9120fe2b0860502ae0dea41bc98d033a069c25045fd8c0217f42db45c58b8a263a302c55d03fe1582300c6010c0a11da416c66709d21572412c8ef148e23da408c65f093d203e0f6820f0abd203648f898e8383264c0ba813703d20702405c07d13192026196832f06ed0bfe147822105fe269a16cc2db05b20d22403c35906c626923fcc8011319065e4c684a3032e127a3f8c76913291fae1d082c3072d1fa641f89968fb71e542a5878a8f73370c43e8dc48f6b1ed43dc837a8fab15ec4d342098756082441d83068f9f03ec2a847c793e20d523a5c997065e03ec18545918b1a16244d3458b8b1616444d345038e96140a3dfc6cd06e91e4e44089a68cf7381c704867b121a26523c2c7af0f520dea3c0c4d7108d17e62fc89a68eff21fc44289a68efb24c40ce87948ef316fc477477197862f623b3c4510bc11d6e3ca8a110f1d0336066898c8ea7264c286863a8ea31dc44ca474f8d5e22ec29b474d8f2a284c3c941c38386264a0d7c86b147621ba0d6c1af0359033e4c681ef019d1d26289873389a2131a393c9991262121c43547259be20e546f946f993c2070a2a5c19d0a951b9e4c981e70ba51b866e18dc5111622341bd46858d5e24c434246df931a07dc06746d5819e2632360c37b0d261dc235fc8f3146623e235ecd071a351ae66bf83931b010de670986b8819326340f780c8842f0de410b46bb88ee1bd2339c6731c391ae63398e1a84d709ac4ca46b78a1613ac2794185830a1adc4c7469d84121a7235bc5eb0bc91a7634e89968d6b149c10785248d6726644348a5110d918d631a85b109e919d649886748d0b16fc3c546838b3a131a337c93d0cdd0efe70783bf1c2109ae13589e904d91a0628686510ada159233fc56d0ae2269a33ecdc30662371233dce070756382233bc70b141a1c2233ac6af0f1519ce70b83a31c3118d62df89350c6919c6499866f89de176a2dfc7450b7d194e39f84f5126a13dc2f0820306f518d62ed878b0b6616c435483748c4306241ba45d989d20dd22e9c99302f2141a0d6c1ad0a4916fe3a183748b731574512855e8b6f1c4438989a68b47069c1bd45698a4a28942914559924a24b44d34551861227a4185454d8f2629243c6454b850a0dea29bc703147e1c0229ac699120e20fa0e2c1c5132511c623889948a3b266424383f28a0f07044c945058b5e24cc2ed45038e920dd21e4c3a3079114062d784f489ff0b241f944fd86f611dc3518708888b014c222899489f7265c182830d00760cb41bb44f9880e15bc29644f78f1609943c844f5926a176a279c38d0b4a133c26344df821a0c72262c5850b12) (ReplayFast.packedGroup 6 0x16644c745f38b6e17cc23b4949903a1f7635488688c9726543ec87f0897f264c28686430c710e963ee83a50c9612fa4a3c98b015e2704054494580a202aa4a1cda11b69112e6c98d63089524fe69c8d4c9237343c694490d9a1e348a466cce919fd232e65f8cd2918b232c46248c3982e30b245ccc17186522ce21a8c0091432fac600480597d6301a1e8c3d117b105ce0b98bb290032e6c5d947e782e62eb23a4cb9b17591c963a4872512ce36523a4c8011b451c96223844b12ca3592223c42d12c6353a216c3f912ba34ea1fcc3f912b234921fcc3f912a634421fcc3f9129a34021fcc3f9129633aa1fcc3f9121a33521fcc72507f210b42238c848e4b228466043f98e4a0fe44a48c448e4b1c944a38c2e8e4b1a1c4a28c188d0f10d449f8c02886b10d44668bec886b0f444618bda88570004355870b0db61a1a1e8c3b5086a2f121dac17308562eba157c385002209141e8417388460ed45ce40818ffe0aba023c385010201340bb804682e315e40b881728d07145c40c838d09d6134c3414449871a207c2da874887cf192c1d287e1115a246c4b643cb900a1f9a0fec943089101860fe8060841b0f2c10643cd879a2ca41f388b91681108e1e6842311662caa33dc7250cf525a64b4867a92df1c944b749b192d225ba4d7cdc11ba126b66df8dd0935737046e749a99b7e373a4d1cd9b1b5d26866cd8dac933f3564227499d9a62351a4cdcd2f1a8d26466988d44931334bc6a249879a0e34724c2ccdf19e926066708cf492ff338467b497d8872332a463c8c719950f9661c83e492f730ec1f24979981e308a4bbcc0d184525d66078c2492e72f845fb43f787ee2f4221dc3f7179d002e5e7800b17710f3621d83cd160910ee5808b188843387c21044339c3e389203fc07f176d10a603f8bb487ef01fc0058bba87b70fdc5cf407f92e610a421d843300fe0f6c5b4497387ee2e8a4b8c3f71741108671184208ce73854339467b9c0a19ea4b7ce030cf52496700892492d737fc49247259bb61c924b4cdd90e4921d66eb88749037375440d480192ce3642227cd6d089d11366b4844c8d73359c35c88011af11ae635c8d8692cf25944b38d61100235d24b3c6b91b0525966a589639a6e257669089599a1a254e67e894d99ce252e668890d914232f221ccc8f0871231e6488438886f322c21b442f990e10ba462cc830859228622388c5118e32044508c96918f231c65248c5918a32c21f2cc4f07c91096625842487fb311c1fe48cb98860fe2223c949088e232c620890d18ad232e4658c64929330ac4a3cc15128b2ffc49fcbe9119b2f5c461cbc1086b2eac215c3b51731108e59f83e6876b22e41da843508562d8459e8422876b0ed45c648b9964e22ce5808b1485ab2a5416a445f95260b52210c45f084222e47164421884238d222fc45f116622e471548b3884238ca392c7251bde230c6f247258e4a37e243ac8751bda230c6f148758e4a37da40dc81b1bd6230c6f0481b8e4a37d2227c44f100235f2227c6b91b15113622688011af5113635c8d888897112c4008d7688971ae46c244398872112c4508c9e8897231c6564439918a32e221bc4370872228464e4439918e32aa21bc8c5196d10be21784371142326a21bc8c7195110be4628cb4885b10b421788a1193110be4638ca6885b231465943e587ca10b44868c5e885b232c6364425889e10944868c5c884b232c63543fd889a0ff44868c5a87fb232c63443f988960fe44868c5887f3232c63343f787ee10e403f8b65085d0fde1da8b9087cf0f9c21b842d084a2d8a1f3c3b5171d0b561fe887511660fe41f383f711990b2616a89990592206c4cb493b9bce0dc46f448c9903e134c2d284c68fab1e743cc87d508dd03be1c6812d020e03ba436c0010da21aac34347f99326049c1e947bb8ad621b2156c7bb055a1fe23ddc7bb0521200e1c2807700b6011a3e7c09502ea07a409b81ca8e670e34399466d932e0cbc3e745cf871a04ac08480ee89ff0aec27f418582f206121eac1e907a911b61c6846c838f264c0e189db038d17364c785cf141e1732004c66d001222fc40189768aa315444cb46b790461ada18ec31d1331172e2e5898e8b9317244c748718b9e263a33cc0070cf1099e133899490d300043434395872a2322420c841132d219e4348998902721c44cc43a387462532361c0050d851fd64338998879f0e941e740ab8156262a31bc637132518ce31989928edf1dbc4ca476b8ed6265225cc7f50971017e230898700bd1db63b689948863000c21843938726204a182c305132d248e1c680ee84d309a44ca426f84de265215cc393057109b613689948a130e442844845870a011a057c0af1315029e053898a815302a44c540ad815a262a186c30d132d0c261848996860f0c1c4cb430b8616265a18fc31f13310c9e1938998864b0c944cc43238646266201fc003007d131e1c684c69087210c4cb483d908a265a31dc3a512d918e631c89928b8f171c4c74631907a265a062c0c51319169e0e38992839307244c944a5894a263221ec3850879127e24f898c894f129c4c644a189422632251c63b1325109e251898c87b318c44c9433980120f62199c3330672269220ec38d0b4e131c27443dd94821bca03fc42700fe2d0c5a28b3b16722c4c4c580d916462ca458b83dd15fa))) (q (q (ReplayFast.packedGroup 6 0x295e68b8d031a56344c6a08d271aaa34f42268d511b321ae46d48d971b7636946e58db710ea371c4b4881b0ce6249452b4961977a16045df495f932a11bc3a8869306f6115414585e08fcb2f9c5f747b589c6159410d85e48797138c2f1821b0ac90ad60f781c4851f34cc3da8d34851706ac0d0876c8453178410185da84131d440d187f083731a3443441b38532265449a890b13fe2a62015c1e303e62952010c22f044e264c010817502ee254a010c98f153a1c544c98411091e0dc455e88bf116a0224010890b120a24044ca8ab5053229a41044021953a1c54208848f117e22d445d8371126a264c04486770d52008454e87150cee104424788bf06e224d406f80e5132606e41aa8233046a0f1c47a8ab9132a0a6420388af0ade098421882ef051e257c3f283cb12c100865578233046a0f1c47a828b0e2a19dc208848f117e22d41b8893501be03940448ab906aa06cc09b895300560084203856f08620364114845d019609fc05542298f22178415a879d0452269c43082eb04c10a2e4ca829914d2037c072899301120d540e281d703a2101c457856f04c2149c177850f0a160a2a557c9350e2a26341718aaf071223d2560c17502ee0d2255fc1e3038908261b8820906a92af6208871501121ffc3fe8a09131a265455c8355037204dc4a9802b080e15bc06580d9086129a60d9813712a60084203856f086203640554069933219ac034831c906720cc2e342e38e2a263422e87910bc2050c1718a6915690a2e537828a891f1c1451c87068413000c4858909132a265c14c836108e61a74247802100a2254c01b8209101222ec4cc4abb881e1c1255cc407115e28ca55bc99303a204740e24ab5931a103c22e83eb09412abe20783e10e1213c4358831c953b264c54e817502ee254a54ec993156a2a7449a89ff131d2a764c7893512162a744ca8a0d14121ffc55789f8956b24d44c98089156a24d44ff898e956b263c548ca9905221ffc4fc8a9108aa2ace50684fc9563080c10f86b2955f115427e4aad931e17ac5414aab932a11c42378443146a1daa554c9991b6619f44d48dbb1b962962553cc7d0d3a31fa552c46901592a8e6ae82a51abd2a8663e869b18fd2a7e22a87910356178254ec935121627fc4ca8a910ffe282252ac32b14a92a6e3ca819d0f152a6614c82a508e12a5e34c8846952b07540e789a4899313242634a93926a11741f082030bc12a464fc845514c92a3e09d856494ef17a453b4a8d86f615743498a8b940e1bd2543c85b08ee2a1c2f04a8988322632543c995088606743b649e988c229e2428c5eb13d10bd60eb8851131d088611082f5134d2a1622280a69507263c0eb84d510a52a06263837494ff08644294a7994f2263253ec3750996131a53dc37b08de1a8c3cb4a7983de031253bc5ef134d29d66958d4094e701244224a719a823552537c45b06e929b64c981ef14d704c42834a6985d60bbc37841438286045c250428b8f22178414582e30bd2269a533c6a30f2a0a0c38540a3932602240514a6394c611bc3c845d383d2174a532c47706f61a8c3854a639426115450e4a618d2a1bca0a2c525028a14aa52fca190a4d29766d48dbb1b95296e4ca826704de0144190c32106ed29664d888750ce625ac52bc43306f2108252ac3291349053e09e814f094106160bc89ff14260612529c2850c61291e2f6837a948b07c44d240a383d207042d389530146200a520c1e9131927be4f78290947f264c3fc8407114e136c2b785290ad214440eb81c2947b142c2878374877325041dc87910bd20f8a51dcbef180928ce3788a350de528b6220843c945310643a745a3931a11743c884f70b4612924fcc9f9144717b42f0477388861dca510c5ed08aa1782508c98d0ffa284250ec46f06f61a8c3ca4a11931a117420c849e9413022414c8290940b1fa410c883c9407101c37881570a4d280620180b493ff138c2f585e28d83087c10385e2828f1bbc0a386f688e32654238846f08861b024fdc12706be1f1a4fcc4f70bc217ac1bd49f788b210f2490c993039e077c2d3418589c606121d5c9210756265238ec5c70342214a38dc99710f6272a304c995123a1da2303c6430ea5021e04180870691180e32189d50c7917fe2ff86030c0e1c722ffc5ff0c0e1824301871b134d1c7638e837a93eb052c29149f186ea276c05a49ed82fe05f44a949eb89b2227431849e989ce178a4f3c1791365278e32189e18a1a18f2493c3a1124d17de1b8836d0e0117ce23b85f70be5276e28c851706e91a7e09183488d171a2c34f886893b322d42b88560835f06bc4cc483f8e021c14131883e93ab1454289837493a3101405a42bf85820afc1a4464b932a110448e89950d32192a4e7c37b08ee1a9438549cb932e20f4421869509b20dea4e3c84304fa1fa21fac4d90b91014e4ca805307e9206640b881906e927163478868938704c43218511094526ee22885ed136f179451185e0936b0eac1d088f493670224406496d82ea03ba43dc87910f60dea4b3c2c905760b3c4cb890911e1014e029898a92cb07d40f38636924f0eac47842c5858a249a4b1c17f02fa0d22083c1071245059e0b3816906ed25761d08396901b079c0e8811d03950eae40683ab132d256623c843c854b0a943f1899492a708cc11a8348929b207440f83749297) (ReplayFast.packedGroup 6 0xde4492881b1b8e36dc6d28d9f114e117c34c87690dde0bdc4a48441080a09fa0e3c227045e264c04480e1014624840e185a7026e14441a881eb12a6263420c87fd0e9e2664152829d052a263c37d804914aa071c4c7856b07e213c44258325088a064c42241c7953211dc2b781c70cd509fe2858374838f13c41f840719326007c504899500e2242c4c74071926a264c044801f0522089c152822f199e28244ca80210ff22e5c68f8dd31b1a071c0eb8aad187e247c4af847700d201c44c98a6d026226341aa87fd081e0682038c0710822144424788c106a9071e113822f199e264c04487f9172e347c61e81c70386144403841b395161bda0d0c3710e0901c65d4892b001624d47088bfb054a2a8c47489950f422a8465d8d0912762f546a48cfb1852263c5f283df13fe06cc0248915150e25cc1ed84290ade101c2088a3312ee2ec45e5846b114e0f945e38bdf133236cc6cf897d17ba2fcc33e898517de302435e8c05183e262460d8c35133e30c421289a107fa10dc4d4842f198e330c4378cd714ad007e117801e80d31c5455c4049932a265c45384db0d321da429a86ef088210144a6401f93260224010806901c22ea43fc892b00161ffc5cb8d1f1276374c6c68bd51a9233ec6148ccf04fe089c6ae8cbb11d2068400f81d7187e263c5f283df12e60f6c2148bb117962f1c5ef8bdd17e62fbc60588fd12ea30d44bd8425118e2614024890912160eac6cf89951a162a9c35e8437198e336c6788d051a2e34ac4ce899f134201c44c98089038229ac4a94071931a10643a78999077e0b8c288850700e22a0c6fd8aa91b5236642268d551a8234cc69a806504ee2a541b3835706a90b8e480890507da263420c89d905c6037c2b78715080e20fc21888bf07d50b8e4c684fd106e114c3c889348093264c4c781d70112038449087ff0ff2012428585110a1e289428381e9131a10643a786fb1332296c27e8477080e19dc38286a911820dd41aa838506c2254c291810b09ba248a024c993131e075c04480e10ffe1fe431a8049026e0d444a988af0e9e266417180030ade1c541f884f1147e19aa171c7ff115e13f437f82e2809303844c9850703d2263420c86fb107e13f4460856f080e0d541b08526803f068413f89930112038449087ff0386169c09b8511069e0d440f48953131a10643a7801f131e242c0248539132901264cc807112160eac4ca83cf009a011c135819300ca0ee200fc7ff03d2263420c874f13320b8c024856b07e213c41018999131e172422280a70156211400f819300ae2b2a024c4fd08ee000c2b784070cee10c41f886b1096a13c419180ab00922022541c3b7072d29ae02d804687db15ac26a83ed140e14b252dc99903d2263420c8071131e07540eb827f0112135454185c7040611142af88c106aa0d841ab8523081202b40338a55152a0ec4192810b031e21144a94a3f901227e602b8a72915f2834208841914ca263437fcaab009a200a37dcac915c6172231ac56b1506080c1f84539831e011a1dcca55064906864c980890ffe1fe44cb88a70a72075c22f8569131e21644488407080a24240d082f70a22141c0f4898d083213f410f83b88a73265c4c9808901c21fe40e185a7026e14440f489530a7224244c74539931a10641c289970ffe14e44cb88a70ad6135c1f88529040e10144a688428a730b8c27e8a3f131d0ee6421894d02f605bc24f42f783ae15a42038aaf0a5613f429c8a6485c7263420c87ff15922b8c2e4414f86ae2692070c99303ce29aa034c22f0042053c3ff8935153e264c04487f90df609fc07081d7131e27fc23b86770d5e1a8c35486b113320dec208856f080e1c1446088b5117e01a4285850f0a7e0dd422d863480d30fc429382e309e20bdc480866b00d20c7455a832900da0b9a171c7ff153e089c4c789ff08ee19dc351837b08221c1445f88b51182101c2b780030d5e266435881d707e2149c2788361115a19ac034831d06aa0ca4404806d026e2a544a982a700ca01244c682e304d611741dc88f481c309fc3ff8935153e264c04481c30b4e04dc288835112a61bfc45d8a0d1332263c4ff847709fa000c2b7840707e210c4278866b1012038402480aa8df700844cb898f126a264c04489ff121228fc54842e7854e2a520a7c9350ffe264c04487f9038e29b409881d7131a263c56e845d13f21e44001814f045e1abc20788af13321c1422f836f132e09fc11383550df60b941738ab9065e296a457c143131a04c4357840f133212841b7814b06aa22bc2914ae3833606942504ae18ad60dea533c78b14ce1e540ce837a95bf15b42b04add926a2b6e22e878a95b336f44d78a5915af372c6e6867d1b6236da564c19f0322128237fcac9126a2a7c37f4ad59b6e371a569c3a707912b464c785ed0886172250cc3a9079d17264c785c91432172a3b3c47710b61d9a567c4570bb52b3658983cc9597202419242dd85ba269a564c605083226340f4893507952b1e20480a688bf136c4c742d588be102416a4ac59986335a561cdc3113a371255ec0ab003e029a0b6cbbd02da2efa37fc83f14ce10441bd46fb926a13d43c584f10dfe1bec3354aaf931e075c54184d5043614aa54ec79f08a61e424c1cda51b6d082e4ca869b1306082a52bcced1a0a295a547c433084129a61dd84ef151d)) (q (ReplayFast.packedGroup 6 0x2aa5b3c87b09b221025b2c4d3098d2d8e2b785628acf052c08c8566899313842644b6182f22a0a5afc90b11f7166447d45c5931e17142e349bd812e2112048c08d01220d22045c08b131503364c680cb137a03325aec95f13412d6e3dc899896a32d443d08994937f263406589bf0da92d6669e8b5795da354435c458b977a162c5df4ae18ade2b825aac36f133116ae2d685ab06e92d4e10e837a96a334cc13c8d34969f34ac538ca71089927ce67189f319c924fe49f844a969b264c28686590c711efe36787be96971fdc5a4c4190e0928ae4c687f7093d0eae2f08a1f0bbd04961d5898e824304840928348937326e44c545c5945617125a3cbfb122a2d166028c1a8847262c589842294bb21d434e8a5c808b0c7402283249687265c26b87e88b67129411485a289eb116c2d984f496831d0422d843c967f035406b833308d1053e1ad814e91fb308447e8bfb18092cf60e489c90a0d0cf619e89a49677143c1ff4afb890e2bea03cc07700f20d2258cc331069626641bb888b16312cde34e8da8966b1914452863a966726641b7831c90fb26641b78324867f0cfc43e8998966312142418374965f2654102826884c7098c33b4b2d88c21e2a4e0c7ef0f1523ee49a88fa84d3265413789c104d12c9e0608073164e264a595c65b0bb51116222898a9653226c0018376964f190c4ea86329643168448588fa963f16bc49988fa81f303e44c786430b422c7648585c69637248c187830a9633000c1bd4b178406158a58ac6ad10d12c4648488fa961f1fbc3a7492d93261684321892c961b22ec1f94837932e0dd44a6883696170dd424386ad0d9b1b344344af995f2264a584c1f50bc52bde57b898e960f1a9c3c74b058a1a14aa581c48113192c0640a8afb926223ea57cc659097d2bde2d08890820304040918922805f0fa401780c48c43045411d862095eb23a46764af38532090c4f74adf8dee051c141837a8caf195c56f4af181aa035c4d24aef8202248a56cc06306ed2aa632f89e288472b34211884b1645130e23e8515082a274217bc8bb09860bdc29b4a8d877a28fc4344a59916a1c4c247493b94b224ec56c4a59932e24ec6de89af151a2962511c93b1551267e49d8a5892d324ec4b4495f92be267a225ca2312be112a40dc93b10351c961ef8a2312be0b544f587251b711ae64af86b892e30f7c4b848c593d62312217c9eb085d10de4f5843692fb27ac4be442987be10a21edc3df07b505ce16a83df02e501fe1ef807e91670f7c16a88b28d0f0f7c16a868687f30b544f583df07f11f9e16a83df0fcd0f461ef82d507a10ed61ef82d50769108e1ef82d508452b361ef82d5159910d61ef82d5086a301a4b9c3f712e526c649d89b08cf724ec33d496f927625ba43ac93b10e9268e51189a29343288c4d0444d92be1132227c95f1ab6113a576ca231b2d1a765118d988d37262c03e829501550ef634d869d132907e61de836b055607e419c4aeb8216248a097c99706ee20241028306825704ac0978348917b22f44c94ae98576266239dc99506ea1cec34687f095cf04dc09c8348937302b44dc80aa95cb1aac0dc476d8ed628d43b6473b8e721cec1ba4acb926600864838020956f263403e80ca943714b450d8526956b106445d8700888b11144c74aaf8b5e24d44774aab926a2a9e22a878e954724cc27785e29543265414c826a9533197c2b34a91932604c40f381c8951b372c6e687b91b6636da545cdc311363712543c99303d201ec2d34a6185aa0f7c1da892b0ee1296e3f787d294af177451585da81070ab40418952947f1b1436483748b37166c4c7492190fa0d044cc443b8c86263a1fbc3df087628fc5d48a2512420fda51fc42907ed28960b68b96944736341648d8e87bf0f7c4c749eb95422a9c4ca495f9546262a490c3db00fd23864c9807b03de2ada016c02f005a02aa037c999063a02fc0378a54918f11fc20989d0810b262c04281d10046029a460c1d708be171a12fc8eb11c21fd212ac25f04aa029a44dc89d11360dea457c98f0bda245c0c885e0915327ac4cb486f88fe104c05a46a18d121a84434484b9676036459c48378d1e1fa23b4c17b020a0dd2050c47b08fe0dd204ec0a1013a099a131c28304c61e5237fc13b0296128231ac10501fe127a252c4a50232127a228c45114450fd64c785eb07e914e64c785eb09b2214a256c6af10e512ae45483be879b229c26d8568877f0d844cb42118b8e08442e543b980c609e41bb42f78d560dd2171c399072d09fe25684ab134d07ae4c981d1024e07120e3c47714c20dea051c56b09c60fc2038c4771519012623b837b0d2a1bda010c81511e5007e49988508017264c00f8a09132a002c485898e801701c44c98089003e089c117802101c20a44051898d08321ff43a78999077e36cc5d487f91256002c59182a5154623a450489950f422a8465d8ccf1a122e5c68f893b1ba60b5457e8d8d17aa352467d8c29038e075c0508c3f131e2f9437d8b1316720f7c0248973079a0ed41e8868707b610a433e880117922f2c5ee8bdf17ea2fbc60588fd100a25d461a897b183a10944be8c31086e26141fe8cc70d7a10bc66d8989198633c44cf8cd71a0a33b468b8d031a56344c6a08d271aaa34f42268d511b321ae44d18d97135236ac6dd8dcb10ea19ec33984330842) (ReplayFast.packedGroup 6 0x2fe60f480950a0d2f4e27484c697571ff45d54bcd861a0c240928c149773264c04a8a6c954f1e7c5534b1783ea2cf257ec98f123a136c2e2488b91161b0a3eec72914c51a4634887dc952319345484abf92561dc241ec6990fe116064cb8697107915e62bc858106f5288e10d8b1694171a444a449eb8232052c2b043af84f60a2c1bd42e3875e0b8a4d1c8831112269a4b5c47717991cc63838a0b0e151c6638c837a839b264c0e68abe85bb1abc39842b7856e0b7249dc77f0d851cc63fe845d127a290a225c96b06f110e61ba86a90ced10b66038b5f1276288c5dc44258e622f4c57e843887bf1cc457e8bd308490b563988afd17a6268c22589eb05aa0f7c2168d4c87cb1cc460383e494c32f4c57e8a6097c3301c51147258e622f4c57e89a30e49233639888cc930f1cc44c346bd8e621af20b9cafd02e522ce57e8bd311651a1e57e8bd30d0d0fe63988bd315fa268c1fc47e795fa1f9a1e8cafd17a60f42566cafd15991dc65e98770886b2f4c57e843492e72f4c4b943f797a60fdc5f08bf88ce7301c3394379980e0de2610c7311a052f7e5e98bde97bb2f4c5ee4c1d8e62341260cc38d049117f63578812893b17f424e85b6948f17ac5234c1781ea248a60ac4dd0b8d01ae182806b061126ce56089b2981f0cfc1c7889a97cf30745f388a0981b134c5434b75914222e645c83fc85fb24245ba42f985f20bf413346cf8d321b3a4f9c9f3199d301e70789411c211cc667c8c0719f21cc467d4c07932a090c67d4c03981623f2493c3a1024a249c52888f494ff087c53f4bd581ea041a5e9cbd30b362f524cfcdb71a7a267a352c6a517ed29766a08a5c98032cdc6dd48798da21b4c1ba44bb81b212ea41ec99710f220f234fc1290d3d2ffe46188c497fb03d42a84bf7882e1c1a5f6c1e9024e074403d81ca876b2bf44c68b2510960ed257fc4610189108e2118afd95fa022c57f4beb8d72336a366c73d0d9929765b88a5c97d30a6403e82908b3f16742cf83748d9f26543ec875088bf1b3c22f4be3825a04cc12444fb932e0ddc10284fa97b7262c0698bd0970f0ff460d8c30933f2d5c6d2444d843a157a137c0f5060900ce133803304dd10e64d1844d07be27ac16a842d1aa50ff64d183fc884b268c21c43e5934625d460583e5183e25f461a8985084a1af435c898919b62d7467889a91a0a2e1c4cf48c5934623125ecc9a3084925ee4d1897a97af268c1f245a9932e0e8415e830c857f265c1a480f5132e0afc404855086db111421e85a9131d06861b681a0873f0e7c1e74bd1931600944a34bcf89d223225e6c4930822273a5e5c90b0e5a23ca5e2c95b0e7e23ba3f2cc1f11fa24543f24bc3931e216c2e64b09838a1be45844bc18b5e255c49788f4924311dc2ae840714650cfe19f892106ed0d861b0882f05920c125b1c41116c5272649e845b14851ed627285750ac903864c98a91139203821e5c7b514260f2a2c7cbbd0b1e2efa5ddc6a30f361d32302c4190cbe181238fcce30e3e33925dccd9d1b492ca64908b2896a705145a9852a94232844333898c976f1b4c20b8700949b26643fa8a4d10cd181e2c989930cb22be450b8606976b199c27785e69633370c6e2888d16312ece2968baf940e14aa26ec4dd131d2eb64c784410b52171a5d5ca9d143919063208647134d2e9e208856f0ac12aa64ad85a115512ca619f8b28974b01ec4c6403b80760c325d1c459093d2e862b58528973f01d4063850b09a213a45c84b1f92b62c7a5cec999021a2cca4dfc059137d16962d285a906e92e6e0fa85a6973313542f5856b0a112e5627684c697271d1c47749a3987e193461e407f934601fc4ef8bb080ff01fc5e549df977a2efc4ef8ba89633370c58c8dc4972325345404b8f932e136c34c8b8d8c6229343f440438082010c136406380c60174136446393160d24043846289bf26641db84de80f301e41574841932e210451b8842971711e423e837494871e2c521878c971304c40e54b879a2e372c6958dbb1a822dc459b46f993261be40e245d38ba6264a5c2c9330b32214452385e292f310644bc4b8383ea079c2f04b6796ae1e8469e49e58ad6135c29549cd88de0dec353879492f3199c1dd41c99326070c4e681c892eb25e44ba8c11182630244f28bfa950f265c48487e89343263c484871c92bf05e4543469d92be1a72227c44f0d3910be22789a087fb0ff4217442988522f2a4d1c07f17991a7634e89a296bf1a746d54447889a34e46a94439889627ac16a83df088d10de21b89eb08723332576c43719911ae621b8cc6889b1ae457640999aae113204bc09701311936326898e918f03945b341858b360612080c72d16bd03c6078810088bf143c46341d783a2075c22f852a95cb1b145724b8183a2075c22f85249677181c4c949498e8625224acc59f0882256246dc999076e236a157c00d055d0cf62028b3a866f370c6e2833706792c661a68b18967b2cf44c9476d8eda2652400c971100125164a2898a96ff263402c80ca91f324c447c4b7d8ffe1ff43f7898d012a0a425bdc7fd13192de648588f496ef24d447a42d185a20b4c1a44b758b4223c2046c08d10892dce26785c680431cb4498802096e335542264b6796ce265a5b7c40901592db60fa850696cb13a45b24b6b8e5a24d43c8409981320d225b4c98b0112)))) (q (q (ReplayFast.packedGroup 6 0x1354295821b0b9932b626a8c8c971f265c45384db0a692de64cb88a7171d2dde2d0890b1981129e2538a15094113464cb88a709a2207c29a49038b5e2dda43ec999021a21f231dc7e10c7517763cc846f080e1772106c5a116f1082e106820a8c772544481863a98bb3174062457389ba15cc5d949c3826232b44e14ad5933236cc33e8ad496e70e8c4d3459d8b3a2dca3b7c47108de1dba617c467185d055e099815699a7161c1f14cd18c9e18e2666cdd310e928c6081887c8bbb164429342158bba177c518420d841a0852665c1430dfe14a25a2cb4507f931ce400892b178d0f1632d83c498db121c58a49bf8d621e2a430c98d01a226fa2c6cc6d1b85023e4c68133025a0d240478c7282af04b41a4414b8b1a16440a5815707c62182664c5a10c8618ca3c0c87b0f01322e5f28bef1916263a663c82115c9330647a8a5111e12dfe4c680d116fd18ce3198a150c71306e60d8bd898ef24f463b4c818d7232024acc95916490ace4c6865b056532fe32785e2997b11742f04cb993162c4c1da4cb7932607441e980890b362c22650c235194132d6678898699672ffc48a898e9963263c459891517fd1bbe34c86ee919b333c47488cc995f1b2c6484cad942e18e214ac295054e0a425a3cbef168d1e4622e87908aff11bc2bf83e2951316645e54a2b951228aa655c9510c8a18e257fc79114721e3a0b0c16115fe317a654c4610199329e1e3811c994308cc6504a8f9a7a2a3a64ac4771929329632c85930c6920b64c684190ffa3264508882d1715328e26c86308deb1c5424781170de932864c983c707a5327e22b849e94531ff45144c9d923a308a55ac6af0ffa2ad264dcaf10c1122e645c89149933197c28b89db17162e8a611c443184508261048adf0ea1325e69e8098823b01ec08e480395da336a0bfc17f1005325620887069927076c1cf463589c617ac31a47738f3e1dca648c47714ca10442474a8184360dea509c9db1501179650985e4991f0f1c0e881ca991b164c52385cc9917201462d4c898a720fd4326844501490eee4ed83bb06e9321e32681d117a9183e108860f0c1a0fc21ddc4170cb20eea2fec593148e1742219c999126217f2210c433084130de4cc84ef186d3216272886697ab264c2c98659094527ae4f5837a8c6b179450989fe8aef2d1c1fe45758aea15dc4d342b3931a11743fe86350c01020651c8aa680c3020403082b2823b074408e8bd499072b343a44c8199b631fe6788bdc98fb347c486442d99b633c44c389890859122e1e3848a885b335c5ee8c531a5610b2304c0af0152251c2228608986f266449e86af149930766968d40941f123c08b8a3290c321841c9476f941e1dba5cfc1d914a905c60b88bbc933f267c6e34b299b862ca46e24579977a15e45df40798022004c03c497b81ba16c45cf443792f610da5ebcbd7086d25f64bd897c8ce72f5c4be44338ce610ca4c3cc1d130d2f7e60e8d1897bb307468b442988522f7a03fc07f17bd2f6661b8bd897932f245ee412180f60482145c28b13292dee3ec87ff0fc60a444c5807d16f520f641e8994987b30f44ca46918e561a425f6c17917d92aa62408aa892bf257c4c94a8d85920d52463c0eb118d181e06d80dd1519132628584c88987181c4c942138d92130a078c2d301e105a63588212807f00940698169005200fa52ecd2b14b90d161a2834708d131ee14c860898f32bc41538ab694b708fc5f4466f8fb2296a0f2c98d15e207944d2402f83ea00ba2d6c5ad08b61964337412183a204823dac6510f6931de2768b2a98eb11bc3b649ef847e0a644f7488b91160dea4d1c9a31b892cae22e8b2a98e7016c0624c718cb61292637c45b145931466288dc298db220c6e24c6b984e0ff262fc93d0cb2317a31ec6590b2618f2634cc1b117129c66968a7098cf347c693469788de21ec34b837a98cb05e40f4848a98c71ff4342470d8e2a10443864b07927a291c2378b068ee3087443346a78ee2201234bc6a70d2e1b0a630c93d08ba199c62fc4ef14ad30866778c2098bb07d431c4be1966e2f82090c1211271316e48a8c1a951f2d5c6e58da510ea36dc33d8dc713a719cc547439d932e0c344e98306853b0d941ce829c97ab07bc0e5429d853a076c1e7411b82362f524acc45712b1304e349870f0de930462db8704918b26ec428837a8e3f1c7c46245ff982217fc6094c5983ee0312461cb5f1b751c7e62688c28e33338c672871f0e312bd657a8c2087a7264c04483d298af335c6294c5587220dda216cd411a262dc4693844f16b210b261acc3517b12f1e5e38bdc82e305c45df4c5399da3082013c409004e1bba628cc451b89313e3b88bf0989b1dc44504a8f951e249640d8379924a0de2625ccc519ad31266938c3199da3084689483d920e20f25f3cbf117f62d1c6028be687fb30c41fe4c478ee22fc46024097812e072a622c34b069a0dda621c46f14ca0dec23b8a3918831a4c3614c3f8cb2028a61ec699120e08222b5cdc3181e371226bc56b09ae14a2300cb8b06ea105405a41e583ca0fa224ec601093930ee4cc84e7111a219a61cc4d50b9930ce321898e985f0dd4616c45912b130ae14e89a4919b232c4664c258d1a2c52145c98f08860a2c2e445958b2a165c1ba4c238f3e1db2442c98f123a221260ac9930b5e2d32603c2071025) (q (ReplayFast.packedGroup 6 0x24e313861d024e35dc4cb835f01260b24119823506aa262c4d9898f003e208c4108b8b06e208bc3658a510116288435784770e161ffc0b0409381262e244c540938c3a189c6ba862f12662e4c0498d78972b0d241628c168b8313b45ca85c10bc535e611789951266262c50486cb0ffe263c3578a21003e11dc33b4d77902a189c317898f121223c26bac627090612142438bc49ae7265434c8caa95771c5455d4b818ffa19da3b5c76b088a029a200c98b015602b42048b80816b100420580b4837328fc0dc4a2f931a07d422e849e90db21b44cb48f9926223e451788ee98fb2d5c63e8d3e9ae3166c59e47d393262b0407046d38da61f4419e46d38e7e1fbc6b886d30fa6043c45d87ef0d5e08bc3804d718f820cf26b7c4170e9d356e28a89d0841711940238952807b00f41058168810311543cf89350e5a02045b54d59932e0af456cc99706ee202456c4d4589e204342ed4889949a219c444830a9a4b27542924d178cb21d4a67bc36f059e0d52664c99706be19b2663c98b08d2345c1bb4cab932a037c075846f0e5a1daa0cec1a7033a129a5cfc2c3059e26645bc898e88270dd420989f09483106c20c8a41018927760f78d58885310a45de807f07b62e5c4ee8bbe8977263425d898a878324d41e0429b865e2e7a0b1c29b19ed05860b18160829716240a548b99172263a3b7c76f1329327615487ff0d5e14da62dcd5b13250f461e88c5a98bb01d462e4adf87a22b7a64ac0e5192931b606d8c6c993332644c64c8d991a263a405c7ef10150a0e21d82828beb0c542fa4b339666266258ac8171629087e103821e992733244c9466f8e5219ba1e2c3c5131931be1518c92984b1cbc6374c2398462652539ccab1325292664e89948e571cac61242d785ae05f457548f191ee29244784247848e3512391c5171a4901de03b8a7283b7076c39145e58bca178a24dc1f5093518ee456863a894f129c4c646338c66264a39cc739198d30b63978c2c855b0a7c1564321864234ca3bcc0c101ba24c43bc42b385660dd2312c19715c6184c31285ca97c3265c6cf8be096071024053496583ee2c0c4b24d6d917624444cc4d6b931e265c26c85a5129a29fc420471b932e2054484871a8133026469e8d3f0f42342c4864d698ace0dea56dc93d15b5284e1c8893689c324c43ca44cd89c213345094d5d866235724ebc999064e275c1914b9f93160cb42348d6903b62e7a5c4c1e7011207445c48233046a2b025e6c7cf12a5202e3ff87fd10160a4256cc20507390c8669a8b51064120464c6841308fa2042178c997088a01444048bcc85db2b0449c403385e203ec176826900662b626b4cbd1128a20226b3c4f10645359626e8a55932e0aec52a85509ac7018c02183229ac3265414c804d04cd357e22a878c9abb13742a84d5b83d22b042834d59931a1ff40fa81e7109a08a427e426d877a09b26abc93d08aa290a6aac48f01fe28ca6a9c49f01b212a26a8c99709b624244e34d4f92b61cfc557c903149e2aba6a6c5a11a9724244794d47931e16844c784db0c8626826a2c04d02fd2bde3f789310d5e1cfc54d4283888a2bda132c26505061c0a4dbca770b2626da455cc671a852216442898e877f22ac1df4d3b92562f1a69cc36706d62bc269bc7a50f5a269a58ac68f162934c604489ee9a5f1e846854d29933222ec5264d258b6a11b261ec60b07e112fe4c985a1097d2b7e62d83fc8d9f26543ec8997120e229c3678c3d15bd348e3f7874c9a43263c3218b1c8b8f11142e34a3193320ddc4048a30965b2cb436a4d1d9a7e2d5a68dc4450876171a588c5a11621346603c898a963b2c744c74a8788361c02281c4850906140a436c4db150d140e24383750a0621b268bc05113712c2e39f8b0a9a23013403c80b7137129ce02a8a729a1f265c1af826f84de265a686c04d13712c064848b009a0f16841ba894d09a6284a580c73f1601341632d8a569a07194433083e29a031c7453f837a99ff263c48e8bad12991c8e15183648e431b1c49043d78e461c841eb47e597de302c3f24c37933222ec61b4c5b884625c45d88bc717e210d462d898e99fb14341f64cfb8cb62a4a651c997131e29fc6514cf9832206743b64cf78fc60a641044cf586de0b3c1aa4cef947e1a4245cc687117133b66458bd89347268c6e14c59931a016c62c4cdd85920b0c47947e7931a2c9442587e68beb17d42f94baf85760dbc1aa44918ffe1184248898d00fa0364066473799762332320c67f0a1a1cdc3208bae8e6f143433f8cdc8c97265439b864a853f0a7c4c54b33859e2cca3c8c7f30f21126e230849b01892f164988bc494330dcc162835486cb0d9450c4ceb847e2e4a674c713116a1c1a5b9c41f16e51b463688b309437101c50d4b7996f2265a2b9c57312451c8e53b872307ad1bbe45386ee8cdf1b1c3374ce78d62137a01dc03b060931762438b9494f329e462e4a4589aa17f2245c1ef0915168e27b8a4686731af44c441fb83f60ce2252c4a50b45191e1d88af082cf047c0b38164843f087c2f286c08c77191c31d488588822212295c64309b614aa0f0c1e11489338e4ea814499c3110c2fe4c73884631ca66fc56f0a512d0e485847095bf1a6448386ef15be10144a68b4299bb190429645dd8f3a17725bcc91d16f133662d58b2a952b2a540e54cd5931e) (ReplayFast.packedGroup 6 0xa640338ad9131d019e4c58999024e265c1af82bb0cda331c00e820512060bc41d483a7137234e41aa4047805600cc4cc86270c5e263c023898b03a20e1423c898d0f9e254a023cad9132e0d7c15d898b053208bc015803313322f6c0498627011618ac31781270166262c0e8822f008e0904033894d08f22f344c64067847a09044c58299006626645ed86270c2a022c4cb8cc900ce00cc4cc8bdb01261874315812708321ff436582351945019e4c68085194e0bc2023c98b05320744117802b006626645ed80930c4e022c30e862b0c5e049c5048b7d0d9608cc11a8ac11272072c4c681df08f2106456c8ca306aa265c02680470bee076c4dc8193031e1ac4033806e816723c409289090e96240c4cb801d071e35b4663898d0ffa181465740a7929a0bf2015c02b014e11f44c68bed1315029e0538cf51316120407840a780662664167802b02f20edc0908bdb0c4e1854045862b13162fb44c6847908321ff411f86cb16c21fac09289970166265c4c7823f13160b3c3a185bf1ad6341c1c684d3014d02ce0598997131e08fc4c582cf01ba0e3426988c91ad6029a059c0b306e903c65f6898c81671aa44e240a789e2254c4d0884113f211dc19f81a10cd500ae090862f005600cc4cc82cf17b6189c30a808b0c3a049c1be847d090a263467a898b047e074452d8299052a08cc1558313078e263c0e58d11194a078c05d8953014e2da44a280f106e211141bb835501660d8c40385f106660e6c1d68273079100ae015822d031224d44c78b10845b00ac09086270c3a18ac4c5822d04a618ac3138121005608b44c58d3100560484598868f0d521b32129c3750d521a3c51f8869049a0a644c78b7d194a19dc49a8231944211da116cb65131d00ae0198999059e2f6c0458127132e33241af83a1120600744c581d103b60c4c6988481045a08c44c683c7198e072c15081f303c600ac52a85a901ea094c03b8824862700cc4cc82cf132e0e845ed835f12060e3c04986270c3a18ac0938d6d0d960f2c64885c10ffe1ff452d898c8243262c019899902422fb40bc83b7131a11f423c894d132e08fc3f541218c4e187421c822f0126189c30e862b024e1de40198999059e049c090837107f60d5418981810306254a189c4ab0d9607443138615011618ac09381cb062611140bd85ad05321002189c98f011602cc42d83130dee1bcc1528105081202a405d8a5b090625323bcc9971ada0f2c2e080a688732634240847d08f211746988299047e1b2c49a8b7d08322cac114884d09d211dc21c45c180662664167899707422f6c1af8903071e049c6b687ef0d8e32422d6c0bb14b612144a64313906220ca100c98f17ca2dd2090c61d0126189c31583cb014e120c242894c814f1b2c52d87ff192224d4510898e8067262c14c898b0b82265c09085ad05860d7c09380330302305c07a84f10aa20c4c58640338116262c0e885ad0b82265c0908bdb0c4e18543178127006608044c780a7001a254a053c24506920f1c15781cb0fd611840c98c5e8067265c16183a106be24c4182839d131e13740538023048a00cc59087551639029e04580a7009a254a2e0c5ad1316024c313861501161874315862f0b82189c3178b01131d170640a893103a2049c698829919d608cc11a8a290d962df46be83c71176263449c83cb115e25aa2d6c6270c5e16b4498898b0242262c0e8862701161874315862f024e2f145c9877911e223bc504818915e608cc11a87ff1452263c6b7898d06ea0bb42e045ad932e20546be88f082430d7c049812705922084411835517160dc44c68233046a0eec1c285ad15820482653c20504a6331a042c98b010a26e406882be96eb2fec48a8b749947265c1af8d6d057e0e3c41f4bdb8116262c0e88bd101ce2f6c4c6861d0ffa1064250845c95b3253448488f082c728845324093824e024c4cc816306be2eba4eec299198d240e3368ad88a0304941d0890282c714044cb862f02c62aba0f8c235194d058e31381f1132a18544cb898f123a247c09380931332262c11388f70d32328c0e8850101161b2c23b81630de610245428afc8a0307c44ca872c83e3265c6bd87c90a0224d4121898b19ea022c0f88627024e074450486cb046608d43ff83c7194e072c4c68b2b08ba10642aa8abb13b9140649a85011212263a67acd31131523de2558cf48a03090c0c481f10c4e185430e862f11ee207c4a68621045e043c4c58a090ffe14e44578477091e1c243c385550a0135f6484898e90db229c4364d7b9af635f46bf89970c5e25344c7890911f535fe1be847d131a262c1198ca69afb0e1423c898d131604740c089529af7265c3178aae83e307c40ba817712a535de0bb817512a520361af8bae83e3022c406898a8127022c04981f102f220344c546ad86d20dcc4d24293854e0a4c14841f18126189c045893d1aee120423e8479165631dc22e8375045e1ff40f88d77012611f423c862718ee24f459584f106ea049c16d8181182e265c365868f129107c6356800113160744273893d024e1b2c4a982350306329c0e581f11af62654233872b0f2e21543cf896a9af7092c0c1898b05320abc0268a09005a2da402f806700c135de0498d77030606044a94d79821e0dd26bbc98d023a262a6baccf706aa0dc43fa4b8985b60922528cb2f08d1))) (q (q (ReplayFast.packedGroup 6 0x44e4ca89970116044c3a3873f040a16fc14c880b1add044e40a89311622263a03cc3e90ffe2cb2006c6cb044e01e423e898d021e0414089824b001a2654396808b045e1abc4c785a11216308c6b788bb0ffe0ab440584c7091e304c2728ca502fe016c222809f0422083c0668c3c8437263c32184d50b9a086c2964079870a121c125800d132a24c4045807911a61cac2608375055a08bc35789950e5a22ec2758723095a0864263898e898301e44698385090e00344ca872d0e560dd42608cf9131e08bc39184cb157d131e6118c9508e101e61c28487001a265439689311642263a006c6cb0c2e1fbc3578617070a1214243873f090226341238b1f024a16bc4ad800d0022091400989310f161384230875f00f20f1c4c784c7070a2c2c1de8d60898f13b432c84c710ed185e0068011048a24c404589ef05321abc4058a55131a091c5df846108aa01e41c1898f0c2e263c2d7810f0a6e0b3424988b70e2211dc42d88510c16193c20f8bbc8c2f2afc1c284870b5e24c442884e70c2e186c0808d61077a2b9453e4bbf94aa26341238504977b13542f844978c9e26da24ac497092a1c025dbc47703651fd64cb85a90fe92e660a783548feb21cc3fa8331061916f63558d74898f145c26385bd0c710eee45d83ba8517263c4ca86430a1a2d8c1458a7f00e11b7e34f8b948c9300a436f40578c9219e2025c04b00ae09040bb89bc971b26345c58c7096eb1cb449a86be95cb03742df8c6c946f2b84286864307da0dec20384f90a4e13742558304942f11743f9878a894718e450b84a2918f0d7c08f8354902f265c48488150e360dec51b88c68d23262c0438d0c8477205c348823b15c92da627381a083b3263c48e80f509ba1a6445381d88d9b1b343804b658d8e32424ddc5930cb626ea3bec7ff0d0a1abc2df877c941f1c545074b4799f22bfa189c36f0625146e28d8354871f0dd4267838e967f16643968aca9657167c19d4aaf859e0e5a465cc53184227cc4654a2b8cce13a41f0447b8e8a2aba22bc98d08f6115c51540978026004404b4083853e020c4c54b1d9262353258bc8a7038d2c06365822f157d0ee63c2800307712bce26e8c330a592bbe26e830685fb0bf42944abf88ee124c45d8411139d2ad608f8cf68be717cc65f85b694af01fc211897094ab1b2c1178ab4943f2e9c50f8b62944f030403988a7080a3492509c64d0c86169a279c4e909e50836396820c93d7106433384a893c324d465e49c5824e1be24e0cba9125622ba4c0c7e5186925fe5f287e492f3263c48c853892d70d9c1b589a492bb30344cb493994260c8247ec6af11762eda2e0c5c11a65232635789c08e9325fc4c089f319b517e645d89788beb108c3a444a988ba1ff425445f38e261c442fa85f90be503c6119823501e10ff62f685e4822b264c614811507f903c61e38c6b12c603c2457cbb1178d22364c68b8b193e0dd22dacc3517b2045461344cd80ea031c06e85b509990b0616080f28fc719644f0476b932a1d443f1876a909b013442241af83fe08740d74833857a2d820eccb8d132d038e0ec80e317a120c614882951855171e32185c713711d4e4c9865f0ea520b63f786a90f151fae333845d14ad1e5e6048c1e8ef3138c5cc4583999e23a462b457d977a2efc2be8583134d1d2e43d8872884f2634213865a8d9b04f4385462788ba1fcc27b461586f6291c22a85e68c0f196c22e82288bef111443845f1931e168442945e39a6609c469a45db89b614ba199c2c9178a256c39f83328b8334dc69a45ad90421aac30345a986e20d52079c0f315dd16762d78b2a898b02244c54439890e23e2216c59d131d0f3e2628cd28797229c31843c98c860f3219dc98f0c86221219acb3f066a0cec57842038c0a27aa0f6c1ed0406214a1c7ca3d17a50d1626d8d24867f2f144cc433392ce2662189c2bb06a90bf65138522859b1c04166870885e312bc25a81c6854319b4481801d198d09ce4c687fd078909962f1819b0bb5094e0938d6c847b08fc4ae422d80e61efc6ad42058e5a2bcc4ca41df911a32120e5cd05162e295a0d0c999127a1abc4334193931a10643fe866708ba12820c7c3c7072d06261558af082430d14578411582f203c64c78be5168d02ce0ea83ce810b265c07a82c1061101be3518a4280cf24dc0018320808f07d432c81c4806712ac1b883548057024c313808b0c3a18ac093804708fa0454087898d131607440378935010a00ac093808b008e121423e898d1316074403789350c4e185430e862f155e019c52788af0a722bcc0498ba90852011c23e8b25159a25c45d88d3b17ea262c58987e7131a2afc5f88c0b11fa0fdc4ba8127090a33b421b8ccf0e32261414c81d11a9204540158dfb0066189c045862f00ce293c6e9822711ea32ec3a3872d08ee1ae45be8d0b0cee347c3ba8d35191610b466182011aee24e2042c997045e35b41e5848f0462263a037c9390f9e05dc4a940679afa23c2023c02b0c4e18bc0238aaf03122b644c74047824e024c4cb8033133208bc6b6804717b6189c30a808b0c3a18ac4c581db00ce262c14c899705760d7c3368cc7003a081427d82f1074e26e469c835480cf24d44c6882d08321ff422e86a90e8615843cb85e1131e1bfc1328a46808f00ac0198bdb0c4e1854045862f008e1204241898d1316) (ReplayFast.packedGroup 6 0x20ee5ff892b189920e65e38a250b7520c62df88f8905b31345128620902f229c54b457f8f3a15d42bf4345914e0d123d8c7b115c11e9e4958bc687470e8c3d587a706f520163fe8a42900317d46264345880a0d123a0c74111911f163f78b648f2f0dbc0b34781980a306a3afc941076e35323abccef06e91d266278b448b7716ec5e38bc913be320a39ec31113811cae4958c4e869725cc1a5434d8d021a1c4ba829d0699171e2e3898e841f083c4ca4173862205ca389ccf317bd1c3667989868ddf33c45ef46d195da1d2235cc6b90e9110a62148bf28d2310a45fa43f788520fda03fc07f17e51a1e03f8bf48d0301fc1fb462594c22012310ca611141185e5308bf08847108c400460b884625c22ddcacd1001058663081608893229c224439981d60e622cbcac90c490d0e09a89c2862f17ac5834303862e0c0c1a185b70d8e06ca07ec2c901f9004e0098690871f16541c741b981ba06e2209cb8b08250f461e888b8810b208c04244f38a1613ca07dc0fb15e5025e0c1809681e70b1c09b80f28b031cf4416452f92322cd2292c86d132d077e0ef89988a3b2c344cc422d83de28ba03ac0750459140e06f8c94899b03045724041903e133201ec041007913fe2cb8c2489971bac3748524892b164c57c4435931a2c9442584348893136c43d8699123a211a1f9c50d15c2176a1cccae109aa14ba1cac44906e90d163218344869725d41a5437383a22712100ca57185208045fa8bd7186a2f943f2434d986a2f5a1a5c98117ad0c465668970853b2fec48a87968517117449e8bb4840b164c0638513099e3172100c3f717ea25d20f2c98d164a212c0b9417b8d0e32ca0afcd9f13222d745a78be082bb262c15280aa81fb0aec07e84fe800f001c4c5411391762d8a07ec207086502162758b0c80d716dc4d388b10e1501763ff80cc801b27b454140079176132c08986af1262022c0f2800706ba12ac02e898d045e003403587ff0f8a296c4ca8739010a0d744c6808b03ca08bc03587c50ffe296c4ca84ab08de1b2c50740858f1e061c51f829d010901ae3c5806b098d02160348d5508de0dd40c3878e80d7061c51f405d88f21ff451f878b045e1252006c085001a190c4c7400d99fa263a003c08b0d5e132c0f280850226003449886cb0696089c6e988e919761b2c0af8d9f01161abc26581e5010a2e5c1ed807f07ee044c161800d1a3e24c43d0873916622e2c6a4898d164a2c4c65c884b02e629845e48bf117ea300c4ba897d05161ffc52d8d09040a08bc11a823312a6333c0ab898519da0d5450c83130d7a1ae46d8898919b62d746788bdd1a5635045b88b371b7626bc00380e501d62ac43708dcb10ea19ec21083791036371c6db8da516ae34f46938d1318a6335c66180f1063603bc5f38200800f0da41178b31171626343ff8a5b0ff618ec04581e505860a74383841b021e0dd40bd818701f22bfc2378a0f11460f8c003806b077a06cc5bd838107160c2c491805d01fa0574188420589961ce45988b8b131a022c35781e50d960a2c3ff8a5b0fda1fec31d89310a1a08bc102878f030e0dd40878ce90f76123c23b8b4711fe19fc4d3865108d50d2e4ca8299047e202c54d834b0d5e1e2c0c38233045e055c38084c70626043c28e8487180d0d2e386834b0a1a0fbc3058cfd131d0d2e1178a64863730cc26e80f90be2263c2dd85cc862311a403c406b860a01ac1c08830853b1c5423b846f168e242c4c742058a1a1abc3cf879b040a2b8464a871311460e54440846e85171abc498878b030e0dd4087822f0e0108163cd8d030981057e365808b0d5e132c0f2893102be022c35784cb03ca24c414c823f10161e2c11781870e022c546bc415f844e057a0f2c7470e7e081439686210b7e2654087829910161c020afcb15114e20544ca8699120e11cc0af828b114e265434c8473162a1d5c3b48b4703c90a2e3b68d730f0211ba0f2c781038d057e3688994810b132c08982c30d5e0034498808b06be0fcc281829d117602143ff87fd0ff61fb43658617131a296c4ca82270e7218ec1198355046a254c07a81e5131a0d7c161838107162e54278831b149a219c444830b11060d341a589a708d21a040ae815f07d10796156829506220b0c1af8355024a0e0c1cc8b95131e13c418d85a110ce0a2c1b4837302be0792188c6d101ea265416188bb06be1abc687830b077a0c440d98aa70b010216357893107e61e2c0c384cb0226003451f80848da31bbc3b4883c8b0330ec23b43f389961d1c39f87430e5a16fc5c58995021e22ec4c68c9d17d1021611786af0f16061c45d835f0e02131c08784e5090e0dd41f984ad0b020cc441c83bd010a254a30bc12312a5160606086cb15c9140e08984cb05860034498895b090612143f78b310da2140c24380010b0216844c7458195f60d7c34f85a9077a1abc092883b04de1fd441284ed89ca131a265c38d001a254a263c6cd14cd044e0068113071a254a089c11311ce265c3578931098e1e2c54d81870d9608bc58a8375021e124c38a870f102e263a263c4c70226256c3ff87fd131a296c4698997102a26542c086af12621b2c113822f0d32281410788bb141d131e4538996898322ec5d383ef06f5044e4cb88151262044c3968b21131d083e396837b08de32ac0c8878e82270034089838d12a5)) (q (ReplayFast.packedGroup 6 0x4ec08b8522867f13545d9430d859e21aa17ec3791ba6206a172c7fb0fda26da02cc98d00b2034436a40198032005c4c6846900fa1922134c6c51105092e2b7840c841f0ecc1d689a48373229c4f28ae114360dea085c2c905760cfa079cb431329036e570837b080e0bf204ac3cb132d00f63218213085a0dd201ac44502b9000636280911332220c01e8993012a000401a80db077a1a2407989950742263c167810b19920e741dc82691315042e51b87af04d2262a079c035132a1aa43a183971a461d344c687ff14b6262a06dc035132a036c3ff87ef0ffa263452d898a81b71d0c36286a910d2237c04a8a9b08ee19da01ac001131e025411386c50d521d0c06d868d0372242c46f803508de1c5433b871516f606ca01ac7950eb6262c3ff87ef16f626345f4875080032f944c78095007a309c11386c511061aa43a180910002036c11f89950d1a06e446f823f132a1e8468f8d0911d2333c65d897312162c4c305807f12ea19cc4c286bd1312308c23b898b1ba6092c1c583811b3e266433e8db3041e19dc4c681e50fde01f43d38d4917de1f945ae8c3513522fac63f8d2b1a822dc459b8dbb1b9621d433d842106f2206c56a8da516ae34f46938d1318a6335c661857701e62ea40ab8953058200d2079c23f132a2c4c1078b2513162634425824b133208d44a9810b0dbe2e5c49583d0812b00f44c9809113320254346899501e6263a04ac7430d8a1aa4434803d131e239404a40f3874208fc167800d194902fe4f682e505d22bac46c4095908e264a041c50d187d00f63548743044e1b140008397131a02544c5803d024a0e041c183a1131e26542cc8c230d1a020c04a8aad017e319465281c8810711dc33b82ad036500f64c587430d520e5c4c68095126a089c36288830122000406d803d13161d0c3548397131a025449a86c5000208fc14c880b0f162a6c2308235078e0abc573898f0106000411a83c70d8a1aa40488999059e08fc5b082991016166465283d91679020e23b8676807b265434681b911da235401e8aad017e3194079403d932a02041cb898d126a11dc33b803d15ce04dc125808303650a063218cfc841f2e0438a8baa81e7011c4ff898e817f144406e8131014630fc5cd403d88ee26544cc82cf007a2dec1c3838b046a236423b8095133203cc01a82ad036500f64ca86f70ea200cc281846e806b26544cc82cf070e0a0401a8477132a12ac519840908e611bc107876d000a10aa01ac35506e22c6c2818c43006a0cc405f803d061910ae2228aa487b307d433b863508ed0e5e3fe8adc835f12ac5d740dd83062b9a048c2670d561b1404888bb0e61003e007896301dd024606e8739132a08fc13383d9132e0b0c04880010e2a1c3c4c783970e1e1c5439c8995074208fc36288210d5604c4215883302f21d0c49887fd099a2a6c36d86dd06f613540d782fd1522148a215c70f0e2a24cc2cc88c503ea196c4c58089167a11d40c18952872f264c1cb823508550e5e2d0870f0e2a1ce44ca83a1072e250421d8739132a0e841cb89410e1e1c5436288210d562a0c3a187fd099a2a6c36d86dd06f613540d782fc8877196c46244338ffa2b6a06ec739132a08fc1ec899705860e8400082670d8a1aac45d87310e2a1c3c048823508560e5c1af811f1282208435580c101ba2ebc2de8813040e11dc2298c6288570f1c4b1898f132626ec1bd859b078e258c4c9865b003d099e11a809107b2152c2d689970e7226541d0823f0002099c0ab8d611315099e4c580010122263421984ed044e208436283d90a961a842d689970e7226541d0823f05861aac14c826904ce111421d842b0866152c39c8995047e1b14355882110d20ab436c8676885710ac2d7890f0d561c542b28476885719d420386f10066202c21546758b5e243c1bd85658f0a2aaa2a5c0c101ba16fa276c993078e29b2219c98d00fa262a1ecc0db01ba28fc441427d91ba238c3194239822e1bca11bc1f50cb6141a048c8bb0d8a1aac2818a29131a02444c9850d1266208445d86ab09de21cc4c986590b5e1b1400380c101ba15941ec821d11ce256c350837b0efa152c4c54091812226343fe841911761aac29b4091812210cc277882111761aac499887304fa08dc11c80010e72140c3478995132e263c2778933059e166452384ed076e08f2276cb8510ee177c0fa846109da3464573456983ea169a276cb3d1315024621984ef104222ec355893310e609f411b83bd04720b3c000859b0302060c0bc838301222b9c4c785030d1e2e1452389970fea011c2ef833109560d7c326830709ba15a443886dd03221c1c2a18b5288671b1426642398182037433a88c9131608e411b86ab104222ec28184ed08661ffc2a546758b7e1aac41086c510d113b645d89310a3a1fbc276454b81b6296c0dc8994886722ec27086750a3a10cc272854a919326343fe88bb131a106435585369173264c2d08b3a916f0e840c7431f93320c7c4fe832291430b2440a8b5507f50ad64c9807b0569222645d8bf691071a3c4a4487b9b8622646e2434793e6335a0d4c1a9068e2b4a436c64d0c86070a2a7c5e10a9e085228bc517179d108e2118bc71792277c2fa4867932602540f7850680c7018c4c74597931a197c20c859680c72e1c48a404380c6010c18f48478b262be241ec7ef098d) (ReplayFast.packedGroup 6 0x13dc06d41099212190c2c985391a8e229c26d8299101613f407480da8177089c09a899901762ad408f86cb11ee01f40ad815900d2190c24d866315f902ee0f8899514b604d44cc8233046a0a6455a807d02b605640a88463128e042405c80bb070104d6365864309b607c409a87ff14b6265448e8227114e1a6423983c50fda1fec51c8ca508de01c41bd847705de1b0c44788950c8104d6113864309b6229c09a81ff0a7a29242868bbb028a32941bd4135932a08cc11f82990d96266407f893511ce239414181b5026a11543d78afe826b23944848995047e229c26d86430b2604d434488411aa214345a944a9914e136c32180270cb613f40a286d90c5212a229ec8a701fe247432184db144e119c289852b028a0f14652837b08ee1a8c29e8702878b03b467041ff914e1a6448e86430b261b2c239855c826b220c32184db144e229c09a81570a5605141c284fd03fe2e420f8c22f1a9e1f0c1e28d4f0daa08cc0f884c2878b009c1e246d58986229c26d86430f9a1f0c2c9862d0c3e24d44848145144214e436a46f38b2613b236fc3eb04fe13f236dc5a115b11b6620389f48dab03fc27e46c59252288235cc0ed09f9076622d878a82fb05f40ec43c5931a12041e246ab97f624543c046a789560d521b4c5bb1626185a1abc35706d20d521d4c4030de50a8e4858739175a0dd2059c35b07520a8c05946a198362452331c66315090d761ae84ab0bfd07860f08a948d1b3714545882708e519e60fc811f06de21f41aa8363066914be4a886d90a5d038e4428ce301c50b6e31f8678801f0b6c007468b93b622f2344c2f9062519d665d8ccf11d232022ffc7d90e4117de24e81b28b8f330c2c145b586c631ba2abcb13196114ee32e85b68a6b265c45385130a2a20da1a3cd5b06e900762ff8bfe80371bbc1a38712802b007400d8015131601f44ee449b8c86039407b8cac8473333c40182388857331466b8af487eb18fc66843d981be039438c426781da03dc38c41b5932a0a641418aa104cd0536453814d133103fe07f811f0c86136c453842a82d7265423785bc829b205c29a8331057621f207fc0ff0e861d140da40ff81fe190c26d81498a1a14ec5d940ff8832009c136898b131a01f420d80ff03ee01640138999021a0dbc3cb838102d605241648d4d126905264c5899903f201f4022835507620d8c0a68149193509b640a8b1c84cf0a0c1368524847323a463f41e5929a2dd20dac553082e341a09ec5a108f62b62088c6290772177457f40ff926a16842ab8553082e104431a851709ea18542df8a3f129a1a2c68340f186de0aec46340e3923a190c26d833b0e3a099a013c419004e27b407f4027845e30dc24d80ff131a06d41b782cf1316089c4748b130c162c940f288390d0e0a7434089750b6a10dc65d86b9199e2fac65a8d49118e03c46ce8cc319ae314c38980e3199e262c07f898d036a089c65d8b251626182c0f28839059e03c46618cd70d0e0a742da8beb11d2314c389836f118e367408f86cb02221a044ba84370d7232d46a48dd30b36247434c813d0f4226445ae83d914b60a643ff893504721cb450e83f519121d8c01343d98f4236746848d131a5a35045b88b370f421a6409e891d1b3a1cb46118a8b0e3626ac6d98dbb1b9621d433d842106f2206c6e38db71b4a2d5c69e8d1f1a4d038e6858d131a3e34b44558d27133a2dc42178b37131601f44ca8a5b054e0a64167836f118e367407f8ab506c6047c08881fb1a92374c2cd893504721044071871b135636cc6dd80e307b22a3a24dc64309b6229c21541b5845e03fc2cd85530aae156c31a85e50bda1f1204bc181036a04c40f7809712a511262a5849b01350f664c58939126e034c26c85eb1372190c2fb41638c0e058a1c0c36f023e0592133c819089108e62c984550bda153a0aac26714de1a120a9c93d08b61d0207fc0ff13321abc49888bb0aa6293208ec63f0c9e17a433c4111895633da07fc0ff09b6229c321842a821f11bc1ec40ff82aa1a641b78227156a12ac16786cb027a231c0a9891d01fe0554365898b1106239440f813b131a047411c40ff8fd22814269846f0b7a1d5c08880ff021e0ffa11cc643182904f609e823882a705544c581530c86229c26d8381053208fc40584db0c862bf46468755177515765688afd0a721d8c2ae4155932a054c32184db114e10aa0a9c153121216840aa84191319055611f8aaf07360dbc1678ab506c60d6408f898b053201f40fd8af1137201344a98109124613742e34153859e2ad41b18359023e262c14c83ad076610644c6807d15e226e402689530212248c0a98155128d192644d89ca8b8311042de879b0bf916f6220872f0ed90cde42089c71a01038e4c5856b01c60cda1dcc0e501ee291215ec2bd077116be4988bca834b06942e845ad902a16fc58e45878d4e018a2b2cbb11071152e49e885089db29dc2f244cd9146149a21dc1ff0ee107660ec80ee885b07b438e837a885714ec582440d890e081441843d98d461b0a1e5c20d1a161af41e543b9847e0ee21e5cdfb041a057c6858c7e87730e845b043a398a61c4a16fc6af00d624042f783a30efe0b7c6af837a81e7265439680f287070e0c49b41fb87660aac0fd439d9a6609dc69a413b882a30ba08bc13b022e149a1c5cc4f0d4d0e0e2c385c08703))))) (q (q (q (ReplayFast.packedGroup 6 0x59c50282131299038e4a6895c81b71abc45d80ff029900961178027004a28a44c640258c86136c05d809f1332009411a82331366009c4c6822f0ffa03c4365811f06de242435385a1027a036c35889d7173a056447888410ebe255c4a88893113a22643c386df094d036e4c686cb133203c448485a100861c5419b8883131a168440f8b8b01b6038a0b3c98d0ffa010c23b8453033a15320acc883131a1ff440f8b8b02b2116432f849e82b3084c4a6413d804e10644c640e38e1e1c5448488531a021274297863081b7255c3328636804b26644ca80bb076e05444cc836f0176137c358899511b6242404f811f0d4e1684013898d0d9608bc11a82330ffa220c07180db0c9a18fc32280ff00860b3438a87110ab204f4012847d084e0564013822f133202ec4ca85a1013e047c1b786a71212137c35886cb1106038c06d80ff131a236c11a82330c9a010c38a86450ffa0b3431f87110ab204f4012847d13ce239434541599082192444c82b70cca065a0a8c9ed047905363fe8536827b26343fe899906de137c358845b0e8a1e2a012c299106e25341c6884108c6009460740e3931a1ff411980bb13da26544cc84dd09a60b5c4a98087070a0abc1ba84611021036e07f8853131a010c42d40cb97660514540409f804e1684365822f0a1a26343fe890909b6190c07f809f08a6129c0cf81a4813f190c45384db028a1ff467e84fc80871ff438440278086009c48e809f05922dd204fc0bb0086038c01385a10042266403e872d023e0dbc1aa809f02b60564304409f823e26641b7835506c60d640fc86470cf1009e05d807d03ee009c11a8b89059e03fc16c805b02fe266404f822f0e9d009e07180bb008608d40fb807d045e036c013817d12a6092402d817f0e9e027e3ff87fd1016027c06540db8d96010c11380e3023e266447b80bb0b26190c26d80db080a2f0c51940e38086038c26d8643144e02ec2d0802119fe04264cc872d09b624743af814c81c7010c084823b01c5042626d8643144e010c06d80ba81c7136c3218a270b3e229c07140db89b624744cc83b719fe053205cc4930ab61c2a058c941137e275a052cac70799010e61b80db132a0dbc11a811f0532010c12082d1014a0d52021c0bb021a0dbc06d8235132a08c46a7822f053207dc03e880b17d202c416982d100b60134426818d01fe005400980b902ce1d3c02140b1932a08c46a78be901b60dbc08f89090b260d5405d810d053207dc03e84db1a36056c0a88159016202e41c040db932a08c449a84db0c86289c09e89090d9625444ab8593045e052408482431a9a253422d8aff01b60a1c0da864319f906d60ff84db08ee123c42988b514ed036e22d88a709b6190c27b80db0c8633f206dc0db01be06d2084c9950d960422118cc37045e0a6411f86cb101602ec1b782cf1212164c32184db10a603fc42d849319ce1c2209ac6c909fa11dc1d440bb845e02ea088c935041902ee3658111044e03fc05d83e7114e1a6426d8643123a164c23983c5194a248427e847708de0dec3ef8a390ff6123c36182cb14ee1732088c22f01fe02ec4ca86cb0b260444118813501762654088802b0cb2164c12a8995053208fc40586590d96164c65285490a820ff464842558c8618e2118c13d08f6220c1a2802b15f104d64ca8659017604443658135114e136c3218299047e202c2c9862b028a24d44848a210a7213f209ac6430b262d32088c5930176190c3f140bb817604d4118822f053202ec49e8593026a26343038c7713761ff407f82730c5211f436585ad022212a2118c99505ba263209ac22f186e02ec09a85930042009c11386590b2624f4510854b043e1a5c34c86cb03e2123c3fd87ed1162218c37988a50fc2051a09ac135186d087e49e854b046104d64ca82990176164c09a826d0e8e202c32c81f1927a152c5108b00826b07c44ca8299045e02ec49e8593047e296c01386cb10163274249830110c6216c2ef85e508aa183458084d910b6164c4bc8853122617ca05dc22f0d96266405d898d0cb611743fe859301fe09cc253862908f2184c23e89351212255c4a88cfb1106253422887670bc2223427e848f0bde134c37f83eb1766227c16580f1108504464c6827308f2022c3fe845d094e196c2c984510ece13f43848143096a1aa430089b9071a01344a940bb9332164c11380bb126a04d45e586cb01fe207c40e82c90e5a1a644a88957121224d403e836f0b26044408f80f10d4e0bbc164836f126a24244ab89510e5a207440f8111023e1a9c34c85930cb2087c040829905920dbc08f86a7103a1cb434c893500fa11dc51986f708121d6457f845b13b625342018105143a202c643825485df0bbc26c86310cb21b02177c72d1492207c40e869912a2255c484859308ee0824519848f0fbe102417784030cb20dd42aa84f485df0dec23786a30d861dac16588290c9a29dc2e6421f89b2087c31841118c86136c4538a2706ea116c27f8441022104d64ca829913320dbc3658135023e08d4177824105a20d54052c28302b6056405242ef932a0a6440586cb114e03fc48485930c86351c29c84fd01d2101c1f941ff81be03b40dac43f0bf904d607f864309b6289c4538995017625444ab8909126a164c2f88d470a72216c24781090e8e1afc4a6845b01b61fb445a8a7681b7) (q (ReplayFast.packedGroup 6 0x1ff454e8bab08ee103c38486a907ea00f21fbc7630eca17da1fac7630eca06ca10dccd5140e086a1f9c3f91a7e10921f2cd3d088d0f164a18dc887732d7c4d543a996be36f21cccb3713550e5659b8dbc870734b46a143819a56266a1bccd2b1a850d8e3408976868b0fdc4bb43318d0225d218cc3f712e90c564b98974860737ec4d843019bf625ba178cdfb08950b7e49982de85470a8c4c7403d807a263a02cc86100b10bbe18a849685b3190c1f942d781be0f12169c7990afd0036167800c859b03dc1cc42cb8b260fd215bcd1713250a1e08f880c84db190c1dc42558b7a2652085c2c3021508f6039834484772fe44c94231892a264a0ffc3190605004e0088012835b126c4c7419f8946264a0c6c84713250216042899880eb121403a415f8846185a0acc45d126a30b4485872d0c860e5c57f86a90ec227541dc818c829730b43fe872d0b42190c67d89350cb611743b3859d08a217842f78a7b081e101c0a5843107d6228c51981ad147d006e09e890b0b4200944cb89990576089c07886431a922634425801b036a056461381310c5a06743658235046606bc66a89531582173c26e80f90e3a1d8c4904159999e265c4cc822711d203c45cb83db0d022c942dd868712ea32ec5f287e512fa26146fd8d1f0f42374c61a8beb196a057c3778583198616ec5f28bef122a2e1c5898624803704f439685a1004a265c4cc82bb044e03c4321836f126a020400d8c27026218b43658355035e01a466a807108de298c23b837b146a1d8c51c8b7b0d86348412c825d06622bba00dc13d1a3e1e840128d49133226344cb867d1b66367c11388e9199e03c45cb83db0d022c942dd868712ea32ec14e897d130a30d45f58cb513122d744d4891517f6212c6e98b131972067c6618583003634ac6a08b71166e36ec6e588750cf610841bc881b15aa36945ab8d3d1a4e345439b8bff17ca20b209ec025132e266415d836f027a084c0ac81310c5e0d5408381590d96187c09e87fd0b420f8449a85550299041e4cc8131083208cc11a8ac1021a1ff41b782bb08ba09cc0ce8953071a041c2df82e90161063e1ed8be500fd056609e802513320dbc0ff810d02b224e438a818e82b300944cb8d1f184e04f40ac8dfb1a1623a466789971332089c65d80f1172e0f6c340867d1b66374c6a48d9f08461a1c48a83e517ca2fba0ffcc27004a265c09e81591bf6342c2d08999044e23a465d8ccf01e22e5c1ed868106de374c6a48bfb19f6245449a865b08ba25dc3b38d450ce6261435e8d1f031e057c33a8c35053a31cc343418f8ffa265c15d8b511272202420786cb0cd505664cc82bb04260dbc00088dd11ce08fc1d0800d1332336422e84f102b220241cb86b1063d04f6685895112ae00944cb8999044e23a465d8ccf01e22e5c1ed86810c86374c6a4898d164a212c2dd8d1f0d0e25d409e8c270c5a25fc4be8be5130a2fbc35e80971bf6063c0af81fb0ce904f60128997133203c4592898d1a3e212c4a88957044e190c6e98d4903fe06d46fd8b131a16333c4748b9707b61a042dd868712ea32ec33989850d7a266430b8c03186a19d40af8939080e143409e41ff9a16333c01289971332089c47480f1172e0f6c3408b250b761a1c4ba8cbb0ce6261435e8d1f12a2255c3218dd31a920a7461a867503fe00944cb89990cfa36cc6cf8d49044e03c45cb83db164a16ec343829d186a19d466788e90d0225d465d8673130a1af468f8d2b133a2d744d48dd30d962c4c4c680bb172e2c942dd884b13320dbc15d867d1b66185c2bb8cc30b06344c69388ab16e22cdc6dd8dcb10ea19ec210837910362b546d28b571a7a2d4449c832110121c5408184110cd507fe6fd815f1272101c286813c83f72c4c31286a0831f24e4203813c812f0aec0988357046608d4059807d06de08fc1d081fb012e063c14a83ad03c106d615d823f0742003209ec997057634cc69a8b5112720c843d2880901ca04f429380fb034b12ac2a8419f8aee2f945f740b181620c9202ccb7f00b21ffc543419d848229aa095c17903ce04ac54a418d8ffa190c22e865b100a01bc354837b02862e3437f84cf0a5905fe4c680d3005201e20becb711a262cdc6938dbb1a7a372c5ab88751b4a19ec56a89d282e7135421d8bb282cf24f4224411788ee310c08b848e82c7263403e899501a201440668031154105664ca805115fe09e4550414d9576058a09ecd331a6a24dc3d68590827705cc5e341098d7a264207fc98d08ba129a05dc7ff0fde296a04fc9370b0a0e0a013ccbb0b8d00960128027013e0b0c15d89990b42008204fc025004e027c2d080210592042405d40db9576299204fc025059e26645bc8027845e009c04f8a291319027e1178027131a106445380251332027c11386cb05a6254c164899505760a6401384db070a220c4c687fd121221043f480db040e15543828abb14ca1b7422984a705e2004a06dc98d04260e5204fc027131a00944cc82c90b420aec169852504261a3c34a88a709b6190c4848953070a349429a8b91080e10b2012c027131a009411780da804b08bc012872d004e26343fe809f1332089c08f836f0d4e1a64616891d01761b2c50580f101fe30b420a80e3027503fe07f86b113ae2e7449a8a9d11521d7c09a894c81ff26346168699023e26641b786a7123a) (ReplayFast.packedGroup 6 0x24d41408a1c8097012c18986cb00d2143411787fd0832086c27e404b82621444319403780da04b4119808712a600944cb899901e2144400b89950032012c39685a10c86237401b800304362eaa036cd1f004a265c4cc80f10262089c00b8995045e1e846848b970cfa36cc6e98d491b3e2f941fe405b88de0dec51a86c2809711742c98997133226543fe822700960c4c36580690e5a242c67d8935184629ea025c9971332089c32d859301e2190c09885110c6629cc4ab814a8037333c4748984803300944cb899901e2005c4ca822f044e23a465d801b1a3e2e5c1ed8b250b761a1c198898d1096333c3d08d090cfa36cc6e98d491b3e0064189805b009625f44c286bd13122d744d4830308420bc443a8dcb18022dc453a867517ca2fbc0fd404b87b616ec343804a80b708d44cc836f05760edc05f88da8097300c589815e803336cc0128997133219f46a48d9f002e26543d0801b1a3e3424078822f199e089c4748cbb172e0f6c59285bb0d0e0cc40988c270ce6261435e898916ba26a4096898d00fa374c119895300b6006401b830300960f6c59285bb0d0e2f943f2404b884230d4022c2f10cea297201bc133133204341b782bb076e258c5f1804513f228c200dc025132e26640788b9707b62c942dd8687053a0cc400b8995045e333c3d08d090cfa0aec6d98dd31a92367c1138cbb11d225f44c286bd0036309c098831306ae1b2c119823506b601a45f281ad17de1aac33a899116ba26a4098898d00fa1e844cc867d057636cc68f8a7516e230046e588750cf61084178872d126a0204245809f06f6073c06b80d301a200141078a308037347c0128997133236cc33e8d491b3e005c4ca87a11a1203c41178ccf172e0f6c59285bb0d0e0a741988227197625f447489850d7a30d433a899116ba26a46e98a7516e230046e588750cf610844928ad51b4a2d646938d130b06330c2bb8be517dd005e11780371332005c0128997003606d40884037802e006c4cc85a1053200944cb80f10c860444113823f126a202c01b865b08ba181c10984510d96012c289851108ce0c4c0348a7a809718cc04b8158806f00944cb8017003604444cc85a1131a025c57c4017802e01b40128997133200dc3fe8213098a0aec098841906260d5c06781af133200944cb82bb046a08cc56081310626106426287fd021a0a64078864306de117408380ff08f202c412187430b7e0e3426789531a4a01344de804b0812358c0cc80ad01ce28c2058c235133204341b782bb15ba02c435882e9063a25b40cc820a819f08d41198ac10d9602cc0988999021a0a641b782bb03f206744a9838d12da16fc174832513ae19ac4a083b10d621c5c0f08af10f2a0a9c13882b880db00dc00d850d192500f63548adc806f00944cb899906de263400b807d057607e40fb810d0036168457c8131033a02cc5d7835712a605d42e782e9064a0ec40cc8c7903c1005e2d08017126a167432d89350ffa1b2c2aa814c802f263449a8037002e034c0148be5199e00944cb8999044e23a40788b9707b62c942dd8687053a2fec48a8363197625f44c2898d1a3e01f400d85a11ba635245f786ab17d62be404b80cf0796118403385eb0a9d00de49a8be5199e00944cb89990576089c47480f1172e0f6c59285bb0d0e0a745fd891506c632ec4be8985131a347c03e801b0b420a641b78dd31a922fbc3558beb15f204c404b83cb046608d46998d3516a20c8413b82751012040c518832302d2085c1e183c100da0a441288465058200dc12783068037266401e895712a2006c0b28025132e190c2d0819712161cb4113893507ed065e396800301e20064230850d043611bc49a8afe82cb1cb40018025132e089c078814b126a263403e80d3035a027e531846f0ffe28e4654878e807b2f940128997007a266404f801b01e2190c6cf82811a3e1ff468580031332089c0788b970cfa36cc6e98d49126e065c08682bb044e03c45cb867d06de374c6a4802903ee06d428683fd026206740b24197832e06d44cc419787fa18bc30f84190d96065c27e43fd87b601fc19888e91976333c6138c730ce61f944c28c350d7a0fe633a898914ea2d745b889a918020cfe18181ed9b96108443a82f0807b027c00d8003004a265c2d08cfb0cb624d4228837b08ba24d414c86a30ffa1e3427b87a90e8a090c3a188d104d6111401e409f9a16006c0018025132e266415d822711d232ec4a88957199e03c45cb83db0c8619f41b78db31ba635246cf898d164a00a42dd8d1f0d0e0cc404f810d003207dc0da850d00b62f943f2897d130a1af409e898916ba26a4181842105e221d46e58c0116e229d433a8c35184e04c40b2409f9a16333c01289971332089c4748cbb01e22e5c1ed8b250b761a1c198829d12fa261435e898d1a3e006c001867d1b66374c6a48d9f17ca2fbc355867507022d744d4833f1a3e006c0018025132e26641138cbb12a2255c2d086430cfa36cc6e98d491b3e025c4698c270aee330c2c18d131a4e0de45b88c011b9621d433d8421124a2b546d28b59126e027c2f584d514fe07b4284433f8606108417888751b9630045b88a75194a24da0b2c23502ca08cc4a98ac10ae504f649b809f067d006e09e801b126a089c4ab895112161cb42d083f7985a190c36583f909aa08441fb885287f3))) (q (q (ReplayFast.packedGroup 6 0x9aa017ca9b098e287403485a8801f005c1028007012200944cb8019131a07dc03e86cb046600bc3ff80bb132a1cb427f837513aa356c05a841b18b203144a98461001e0c5c18d402f8d96005c1028007012224f4017872d09fe0dd44ea80b5035a298a017c01913da08cc3658017040a001c321893d0b2600944cb82c30d5e263403e8995047e091c0da8a5b02aa0a54171895302ae0aac03985151ab6046c1ab855b025600bc4738b26805f28fc0b984c6803f08140174019802e31843658019003e04441138017045e1abc2c9864307ce242c0808091000e13fc301848713aa193c32e80b5035a247c237847700e20dec51a87df1275007e6528019131a265414c822f0d96005c49e8593003e1ffc3fd87ed0176202c1218b9319822414480803b08ee0114247850d0836263400b80190b26190c03e8a7908c2141200fc22f002e190c365801f1601011648288b110aa01b420f403b927a164c2f684551442085432788550b6e154c247402f881a116c342401f8d5e24f42c980df08aa28843c6864f0cba1e8c0d182df120a245a00cc025132e164c00f872d002e24f44858cdd040a006411782270e7225444ab80450c861b2c4c6807d00ba1ffc01780e509aa21440b385c10c36106c1a3402f804a265c00c822f002e007c365822712ae25442c9872d127a242c66e805d0ffe1ce402a898d00fa00bc0b088c6805f2e5c0178017003200944cb822f003e1b2c113895712a2164c396893d1216337402e87ff040a1ce44c6807d000e13fc4ea837513a202d420d846f013e27a457f402f9a9200946cf801f0f42347c0228d09132e00641178ccf044e23a465d8bfb122a2c9418883630b761a1c14e897d130a1af44c48b5d0e5a242c6118477002e1b2c4ab89510b2624f466e805d0ffe081439c8643131a212c03e8dd3007606bc0198db1091e2c4c20d815f0d5619d453a8b71180226b4181842105e221d46e58b19005e02fa02ec72d0d5e24f42c984e100ba1e743cc88510c9e01aa036c64f0de501766ab8477098e298c55c85a8808b089c11a86cb003e005c0128997003208bc357898d0b260a64396895712a21ce402e87ed0176202c07f85af04b20974232804511460d8453b831a808b0154102873901021cb432186af127a164c0228643035e213c42b8ca5022d011602280f709aa139c04d86b516a6116c202872680bb081439c80811216272427083750ec21d643ae840504da1aea02ac62909fe2752022c477007717745198aff080a29ba00fc01912a2255c4ca801f01fe033a00fc017004a265c1178205044e23a465d82350d9625444ab898d132a347c14c8d0b0d5e333c5fd8915164a0c441b1884b00fa24f46e98d491b3e2e5c2dd8687053a25f44c286bd003e0b1c15d82c3058a11946d8804d101609ac0368d3509c21e344c485bf08aa2d7402a8b131352057c18186ab008a108200fc50d1a92265468f8025002e08bc14c895712a21b2c113803b1a162c941888b970b761a1c14e805d17ca2fbc355867514ea2dc42c9893d0c3e288410f801f1b3e333c4748cbb17f624541b1897d130a1af44c48b5d1ba6025c4c6822f0d5e02ec05c4097957e1fb404b8b25172e16ec5f28bef180a32ec4c6884b1b3e265c33e83990606108417888751b960e546d28b591a4e344c2c18cc318d22c4c31040979b6230044d6830308420bc443a8dcb0b1a1b844d18097136d03fe012899706be076c11a898d053201f4405824108ca0b1450c80f506ae154409089b901cf096c12b826e819f00944cb80f1002e08bc45d86cb0d5e164c38586cd0e22087c327853b05be221c5b440bf8fda164c00b893d1442163437089a305ca025e2c48491023901760128017045e265414c895712a21b2c01d805d002e190c2c98007056d00ee3218d331a6a04f43d687a500da039420385911016019c2938251049e0efc01d405d964a342c4c68025132e08bc5cb8c2700ba35246cf8d1f199e089c4748cbb17f6245418883630b761a1c14e897d130a1af461a867507022d7403e80171ba629d45b880970ffe1fb405f822f06222e5c2dd8687053a30d433a8a7516e2333c4748cbb17f624541b1897d130a1af41c08b5d1ba619f41cc830308420bc443a8dcb072a36945ac8d271a26160c661857717ca2fba05fcdb1180226b4181842105e221d46e5858d1632268c0688ca905dd025e00b85930cb207c2043c445121e2c0202ec017127a164c2f6887680332c94098811f184e2e5c2dd8019045e021c6848227197632e439585771986160c6898d1f1a921e841178c27164a0c442dd8687053a30d40128997044e19d460e8b711b3e0d3400d86bd13222d746e98d2716b236941ca8ad710ea027c178809680ab26343708b190e2a102c02a80d100ba1c22058c2f10841027e00b86430b26001c15b4097884219ec4d683990cfa36c2043c017023e1abc288812d02660a64232880b1aae08bc36586430b26086c55f4019825a04cc4c6807d002e265414c846505221ffc00c406d8d5e164c3d687a500d6193c00f821f0f0a124c2c881190239012e6d28394806f263403e8a9b0e9a05fc580827504f2315200cc5930cb207c200bc025002e00644ca8997133203c432182270b421cb44858c23009600944cb899901e2005c4ca80370626089c36580690032242c3968c230ffa) (ReplayFast.packedGroup 6 0x105411640458bd630e2017c00f131a264c03d81ef14da060c23a8952804b23a437740179a163474486883b0e6d003e00780170e520094017800f002e0094022800f12b501163378006805f256c5bb40298baa175c3c54025802e003c01b802f001e00944cb8017005219bc11786431216000459884cf05ae06b41ae403792b60442017c999004a265c15d85a10052190c1b7835502622d3200cc01911460f8a014c00f12b5007e1f18b6a802f003c554822f001e00944cb85a10216263439f895b0c8626543f7829900fa007c4b2802f00521abc4988927051a265405986c7131a138400b80d701aa00dc1b886ad107a09dc1c88a50806f2654535813106aa254c4b687cf05f60272014c029051a003a014c01f004a265c4ca802f0b42003c4ad864312ca1fbc4c6873f00fa0a640858999132a02cc098898d03f200dc1978329065a0cac19a8045131a00a414480c8808b0ddc0b182e7128900de4c6899903f20dbc363899513ae21f43588941076226d400b835715e100be007895b0461007e00780450fde256c01786d3003d00be012899700a204c44cc81af0cfa36cc4c6800f12b6011448a8b250622212c58980370d0e0a745fd83310d8e23a466786431a16367c1138cbb12fa261435e8dd3050e2e5c1da815f17ca1aac602882d0cea31a466185831a26347c1c08d27070610bc0178c01192e1434652863d126e1f045014051801e130a022c051008a26340078025132e0004598838d132a190c3f786c7000e26640d7823f090627542d082270f8224d402a80930c3a280c5108953009a060c04684610ca50156261800e80a301140078025132e00043e08b310466133c00785a10c860d0c32e8133132a04b4122895b0a2204c4165873f004a265c28086c7044e055c6b083bd036607fc388885b083e17c2022c00f12b6190c2d087e2807f1abc219403b944a22ba01bc5bb144a04ea00bc9950f2a2a6c03c817f002e2654028827904d5005e20d870908ee0e441bb8275165d003e1178017145208bc007402f935a0cfa00cc5dd09aa0f3c5d9400f804a265c00c898d00fa07dc01787ff16fe005c357800f126200dc396817f18a216845e582c912161e84113823504661b2c6e98643007605b407889b3117636c46138b1300b20174611803f09aa2ac42e6403f9176208c39689310d5e26340fb807d08ee1c1c20d80c508c21e3c2378a0f08161484151403b8c8600944cb8019131a00bc3ff8017001e24c401b872d041a25442d08bcb1046089c48587ed0ff608d43658d491b3e00fc611804509aa00ea022c98d00fa07dc5bf8d09172e1abc498872d02fe314441182c90f42089c11986cb1096374c23b804500aa254c5f2806b09ba25b4036847705921abc2d48033109201a402d892080db1c1c20d80c51a3e11841fe878f1b6211bc034831280d711dc35785cd0546101428a8a331766228c01982230e0e269c20582e11885017612c825d1a1e119202ccccf11d232ec5928311131a212c09d8687066219cc4c28d491b3e2fa46848be50d7a1f9461a867513222d744d4830308420bc443a8dcb18022dc468f8a7480ab0b241c28c59090e106c202848f006628ca022cd09164a0c442dd868706621e844748cbb199e26340fb8131011e309c20d86731a3e0da424789851806215c35e8c351b620fe201fc643002e208c485872d12621684357802517d2096412e8465007e1e7c2218aff0336172a01fc03f09aa00ea01fc2c9132e11dc1fa80f9060e0d84182892100d21d6451a888a8077086c28a82a2806f00944cb8235132a00bc3ff898d17d20904162823302ae0d5c232807d053200dc1af81db01ea039c50c8551024226e201bc281172e00dc23b8235004a265c00c898d132a00bc3ff8be904820b14232803f09ba03bc01d818a807f2e5c01b8643002e1b2c23b81491176123a01dc019131a01f40fb802f0ffe005c36580c5083622ec24740378c8600944cb8019131a01f40fb802f0ffe2dfc00b86af001e24c44ca8be9048605fc62882330482055c11a82c508ca2f9468f8d0b0fda1fec11385a11ba635246cf80df127200dc66788e919762c941888be500fe0cc42dd87e512fa261435e80df127226245ae8bef0c8631442d081a303561eac43885c909ba24144b6858b184e30d433a8a7516e20e64181842105e221d46e583951b4a2d646938d130b06330c65c8586806f2bfc230819b0322033443885c901ae035426e812512da0ff46d881f910120c4c0978307029e093c1d881a8805f003c01b890b0e5a168400b893117961abc321803b184600bc08f82330d9614440ab8385090e086c23b849308162732017c00f006e005c2d08931041a25444ab8bcb0592190c39682270d96005c49885a10d5e1384017879d0f32135403585fb0b9900ee11386cb153613843b087590eba08445db40378d96005c49886af132a00dc1218a9b007e00ec05c403f964a0c441198235004a265c00c898d17ca01fc1988d1f1a16089c4748cbb0d96003c00b86af199e07dc425807d1ba635246cf816d01e226cc45d8db1184e016438586cd0ce61c5c5898985007e04ec35e8c5112721f944c48c3516ba19d44d48a7506062dc460081ec80770a0423b4037802e081401b8d6f0b7d00de00b86af126200644c68995153607dc3218025132e0a642d08087006e)) (q (ReplayFast.packedGroup 6 0xa7461a8ccf122a2fec6308b250b7628ec5c388031176035c0ac808f11d204b43708d9f044e32ec56283a3035e03bc5ae8b71009601b46d886cb042a213c3bc81d2842b24545fd8b97164a16ec51d8b87199e32ec56288e9126a2a246858c311a4e32e400b4045933236cc10d8b9707b62f9403f829d186a333c65d8beb11d224d408580d702b224545fd867d02221b2c02f8b250b7628ec5c38ac504320e8c0778045124205fc5b88763089e085210dc99709b624244bd8539079a085c203840506f633fc2df86a3072e086665d8ccf172e2c942dd8a3b170e2b145f588e91a1631fc0b980ef18622dc4693844f016632e400b405f8fd61064333855509c6017a0e9c8e9188624dc0e94055845e015457b8131001e0ad4470864d0fde22ec587808f0d8e273c2a383ec8423101c2184055845e01520a6c935029903fe53a80fe80ab089c02a800f00f606740e0895280ab08446858131001e347c15a8025126a166410d8b25122a2fec4748cbb199e36cc4cc800f185219340e88b9717ca08641ed80d700fe265c6cf8673053a19f44c28c350cea05cc2dd8a3b170e2b14077842f00da02644668cb900a9086e36387eb0cce155427187671695086649a859902161b1c3f789090a720f343e284071565085e4cb84db079a229c2038336842b01b44488d9e842304c4007802504221cd4485894b198225544a782b50b5e0b244108215044a1f1c255803a842b1b1c35b890b03da1abc3f788bb06ea1c2c220849d0b9108464cc836f004a242c098800f12960ad449a8bcb05922a341fd84ab00772ab401d420f992e082a0f2c19703c9082e217806d98020e6403641fb999e200c0f3419b96e230c410540ff935203fa058cd2714ea2d745ac8c970097012c05840ff831e2dc40fd842080db065c0cd806c816302cc0588db10cfa03fa106c6690971082e69381ff96b2113c05940b1877202c2059c8c3135a063c21082f1032e068c059898283f707dc17840b1831e065c05841f99b8e02cc1e241f79802065a059c0b31b3d07c6348831883df009c34841ad835a1a42031c38b00c5074e0e98b588397347c04c40ef94ea03bc3d081ca8133058c0778d27013107b63f788fc83cf23a40b641d9999e312c0ec401d986203146728267003905a63d08168818b333c06241e58316260c2108dc705f90786237857b05a5076647483a283a7349c0e5cd0b186106d6523837b09c6179a0d7cd1f02f904ae2d5812a824b04944cc40278c16009c04641ad8e7a0c442b241ab85aa369c39241a99b9a19ea0d1cdcd1999066e6e58300832f372c66641919b4e36da0c7cdd30605062e6e9896882ff32d41c0417d8e1a0e020b9c6bd070105b665a898882d31c344c8415f82be300a0b3cc4f180505964658d1482c7314c68a413b93f604ea080c1011331040e2c98102810f021c4c74045808a263a0b0c435131a2c94425815e8183030411e4159886e006a0abc34b003504ae095837482ab1d0c40e86be829f1694264414d8b32352a0a5c90b0b3201ca0a4c9350b32046a09ec56d0ae21ec2038c50300e1026e0bc893d0b36026c22d8091012e121c1ba8219083904ee1af812706aa0dc43e241338caa087a097c909129a1222096c9350d5e22ec40a84ef011e1d2a095c4e90e65046e08d88ee824b1abc45d84e50a3a1acc4678a7e82433574439411f834e13a46b4411d8d0616b208dca4f11e903c65ac8d2f01e1046614b81d306c9045e1ec8936822304c40d7410d8c9a0fb2085c4550bda0eaa083c39b075a2aba081c93d09de196430a41018d5e13944988d2881ff1ee44cb40f9934a201c14b81d3073d02ce0598d9c81e3246c63e40ef98ce0e0a070c7ff0552131a01ec7fd0e8600f206dc73f126a1e4206bc07f0661035633f84cd134d033e2d88a2a81932ea406440cd920e0792064cb9712562002062c42b1a2502fe45d84ef0b7102ee27a8a3c801324bc00440b99b4e0ea205acd331a6a09c413b896a816719f45ad409f8a62123a04ec4ef1176106433385b8812f24d445d86af09de121c4394093858e254a047c6af11761b2c281408d8c162702043c5ed03461722039c93500e501e649a8bca80e71cb447a406f8ffa036a036c2f108410156495805480d730d4030c67514e9017649a81d880ab245438f405199862dc466b8c311839012621f85c880772b442ff402f87d60dea013c03b08450096117800f004e00bc6308024804f264c0bc80e0804b00bc22e8025001e264c098899919ee12ac365830d011208cc11a83c71772141c49a80510b02165402a873e804b003c4c9813113320c344748cbb0d9633dc6d98dd3199e347c0178c291a9202246508233046a1b9c5f28b97078e063c14e8bb90a0e21b418a845d046e30d44be8b2300362fac2dd8cb517de15dc0138025070201841268935039601244cb8d9f0cfa2d742cc872d135201746858a7502f901860078993026202244cc8233046a0f1c017823708ba1b2c16787fd0b3224d456e800b1a8a1ac41c38b328093117425587fd09b6242402c85990b8a11141148a21085a0124351806f0d2a0a943c682f914a501560f3845d03ea1ff402a85b304521d9c0a187c10de1017e3b3848e80bb11746998d350eee1dd43d48b83148e216c207804280b7018402f40598dfe050c29140558b462e0a028c7fd08fe) (ReplayFast.packedGroup 6 0x4bc1ba82778216105c27e427585321ff420c88a701121444573821b009a13f425784008477072c11d420791761abc0b5877b082214da09ac9950e5a00844c6841918461ff409a800104a609d209ac98d0ffa008420c8127132e1a641348c99107e00cc09a84d9040e18c213acc99107d081e10e82071531082662480fe81970a944ca8699121631ec1048441019509c62b78210826b10643fe8c2d026a25344ae837484df229c321850d132a1a64396890b184602241e481b903ae10243cd876a84db2b8c56485d084c71abc49888bb1ade05be2df84c681c71cfc41e40cb8d92038c51f4095932e229c4cb84db1212190c28685a10182029417a88c11342085c065894d0d460254142816f0a99029614c80890506029208bca75022e03ba0ebc9950e5a242c611864d09b609a41e68bad080e101451e812f01e616940eb8b9108ee027e36b8533013d072e09b81c9833a254a097c1c9025d019e6858c311a4e36cc4cc81cb121a02cc03683e51b863714561834100cd097653a8b7103f900be13f802e84530c2426e822880f701ec1238ae70ba500ee5f58ac51a3e0e8c07781af0075096e49a87ef0e7e1a8c12b805d10f109662228b02810f11540438afe84af1a8c1314115926a06143338599022a095c27483f10ade185212bc6670fee106401e845d06ea02844378d5316dd07f60fe8998849b24d431a810b02750916684899512360e0c5b8869d16ce02ca121cae106f6081c1f8423d88ba24d453d403f951600fa0e4c81d039107e65ac890d127e06420d1c6b701221b4c1ba40d789b6265445387d90d32035c3b74191817206444d681a3031610840fc82fc83fb36cc0fe40958d2a025211bcb2b06e908c63f787dc845b07d4509422b931a2c9442588b28453284c2e6422589aa2e820a3c1470edd088e1bf83268437101c2b78a5f01ad0696034899681f7265c286893700ce101c2b780fb0a4e0cbc0d2421981a60344481421582e21b142be420f97ca018a0ffc40705b107f64cb8d9f0cfa00920f6c9ff155a15a20a4c047029107a627189ff0266199c5d240738e7a30a4039414f97f62ea45cb855680930dec523804881d703dc07580e50cce06d2097c8a7029e04ba0e4c8a7129a053e51e840509ad04be0a7837480d3192c0344115926a189a06bc40719bd02ee2b78407126a16644848955129e292c45384db19ba04ec294850f025e229c2b784db080e292c49a85991212337409d85290a220f34326897b12b602ec288893512b61fac29f80d70f8a04540e440bb931a01ec0e48047022a1f14134853f017504be0a6812f106a116c1d583d707ba1bb20e9c749158907163338ace8303229c26d87f9079a14a4288886c822b060c0c0882480e72e1c08a87f900e5061633380a282ef07a40bc85d3142614441f641758ee62eda0a4c185038504ce2f58aad161102d615d85e3073a02d45cc413187420914419411198c226342f6845502160f546b840d78b3225544a78a4b131a199c22e87f31526278450b84a507ae1f2c3de80a1045606ca03fc7ef0d8e24d42cc810b03da054c3578abf012e19dc44381330b6d01ce39e8ba9172e24ac6418c46808b0f6c4578be5147500fe53a803b96e200965ae806c804300942cc8045132a04c401f8021114201e2010c03f004a1664022899500421b2c02289950e5a01cc6ce803b1a920dbc0228995007e1a6465d8be5004a16646848131001e30a45658db30c1601fc06b86731a3e1e8403c8a49151a12ac1178ccf046608d447489850fa60ce414e8b5d186a19d453a8b7100da11cc54540218042266207fc379041d01ce01d8d49197600fc5f28025122a01144ca8d09001e30a41178287199e2e5c119823511d22cfc1ed87d31b6601fc06b8bfb053a108c51d8c3502b22e1c33a8beb158a05a46188d1f0f42349c53a8b7103fd00ee022803f0076192c034c9950e6a13443df86ce807f089c01f405f82a6052201fcd9f132e2f940128599008a26544858d090262003c6148cbb045e333c474803b1a92347c04087a100e6009449a8599132e01144ca890b0e5a01e43d0822f0102347c0448d9f1a1204c40078c290cfa0a1c5d786cb172e01a4119823507b600fc3e9807f01ae263414e82b5186a056455686750672287423b80f306f611bc53a8b5d147228d402f86c280e726646d882dd131a2c9415a88e106222ab45cb807f01ae16ec33987e5130a30d419c867516ba29d40398b710b1e02cc5ac8d2718622b1465c806280e736c44cc86e1051e03fa01fc599008a26544858131001e24d439687fd08ba29ec2f58aad007d00ee04480250b3201144ca890b001e1b1c03980790fa213fc0a48999022208cc11a87d300750526369848680bf213c5b88db300d900ee022899512161cd461187d90b3204c4007803b12420ad40e285eb131a07d44f04045845e003c11982350fa60114365894b131a24d402f4057931a199c22b8997114e25ec22f883680a71cfc0a4403f9706071200bc8e91a16312400b402990b61c4438a815315ee00fc014847700ae243c25d805303fa12f202ac73f02a61b4c21c403b8b32242c01d40458262003c433804502ea05dc4a94045801e01544708b9707b604c45f280d700fe0ad43268d1f045e00944a58d4918522fec14e8935122a30d40ac810b044e01145cb83db00fe)))) (q (q (q (ReplayFast.packedGroup 6 0x24ac4578be5071502c649a8599004200f410987fd012a0aec05385bf071a072406740a78ffa1174041850d0cb213dc57f80a70a1a19640d381b50142080a053c9eb171613a41258614814300cc10d4099926a020c28686590b322634508803d08321ff45c584e90496185436586b880ff2844317814a805b017c6a48021002e020c5d48b9707b624ac45781f10d22333c48a8d1f00fe005c0db81bf026e04e402f808905321194365835106a6254c148880b012a0e14026884d158e00b405b80aa805b26644c6803d08262af401680cf101206640ca832480ff2654684808102961e8438c862f09fe089c65d826f067a01b45928c8302ce25f44c2833903fa2dc453a867518362c4c0b0406d8e5a0204041850d007a1ff411e85d90495017e4cc8021002e020c32c859917522e5c1ed892b115e07c43488ccf122a2aa44ad8cb913c62c4c0b3848509061f240b080a712ce306c21b801b044e32ec4748beb00522b141d18999132e19f46cf8db30c86347c0a5817d132a342c07d8208807f166449a810b08ee1f1433b803304c100a64c6884b164a2f941e8401780422ea45cb83db125622bc0f88c2900d230d421b801b007e02745928c8300a600a400b80291a92333c614802117522e5c4958069186a00fc04e8b2500a6200c49983db115e07c421b801b0b32347c1138cbb11d22b141d1817d00aa017a00bcd49199e200c010809d131a347c1138cbb11d22b141d1817d00be333c401822711d232ec56283a31a3e05f43578d4909de24cc2cc8089011e03bc5b8844f00da2fec088812d0dc2367c01d804b1b62005c48580790266213c23b837b08de310200bcc29122a2f9400b406d811207040ce895280bf26546848b3f0f4230c46cf80b080ab1abc01084ef0a22044c09b8139013a263445d82990396119440586cb0216273c38587791102221c1f783ed0e2219a424c4029807e083435b88bb09de24cc2cc8af702a6017c02a86af0e7e1fbc12d887900f212dc256894f1a46038c3858ae111020ac424c89a7005201fa029cba9172e320c61483db125622bc5f28062808b229c10d8225038d00fe01f8db300422ea45cb892b00d20f6c45781f1185230d421b801b0b32333c48a80891a3e01144ca8d0900f21e840298d49067201b42888227197619d44748a7516e207f422780b3105e2d640eb8d270bea1be46188bfb03a501b668f8045132a1e84684802117522e5c495806907b622bc0f88c29186a10dc00d833900a635242cc8079010200fc113867514ea2dc40fe882b105e20d43bc821b08ee043c1bd406987b622bc3488be50fc9019e4c681930cce106422e87fd030a276457f8a7b09ee1e643ce856f0286287c45f802f04420bac29340539a3e01144ca87a11a1200845d48b9707b624ac457820118521a442cc80790bea059c61a801b0672052c3e884ff133200fc33e8db3199e089c65d867511d20cf44a68d9f01fe349c6188ac517ca018a022c999007e19f46d98c2900422ea45cb83db125622bc0f88691199e245404480531b3e019c1138cbb11d219cc4c28233046a2f943f28c3500d200fc4cc8067044e32ec6678c2900422ea45cb83db125622bc3488233046a2f943f28c3517d607c433988e9130a014c6cf8d1f0cfa36cc48a808900b2316c5fd8045170e2b141d181af01de10bc03680990e6e03245ff40699a9200ec5c38063008a320c5fd8c5b164501664c68a1100b200f428580a080cf014c6cf8999007e19f46d98c2900422ea45cb83db125622bc0f88691199e245428881370d96089c4a98cbb070a01344748673130a019c425819d17f60a7461a8beb00d200845d48b9707b624ac45781f1197619cc66788e9130a0a6468f80890e7e04545928b1315be32c456281d90e6e06bc0778099041501a66a4803b170e2f9451d406797522e5c1ed892b115e07c46148673199e26146cf8691164601646418d4902ce30d4107803a80b31cfc49a898d0326284401e866701b60614313811f0141014e49a8d1f007e36cc614859900422ea45cb83db125622bc0f88691199e2454044897b121201641138cbb11d2019c339898512fe30d42fa8beb046608d462d8be517f6042c0f48063189a2b145ff83a3035e1cdc07781630132349c22780b301e2352412d805301760dea033c8a71212136c49a85990112263401e8667083211743fe80eb0d9608cc11a86fb00de13f42b781431996060451e853f1582071202cc97b126a166409c80570d9608cc13c4057804214444c68193030a1b2c1198274807f30a40108ba9172e0f6c49588af0d22265c11385f502ce30d40f88cbb0ce6333c4748985114e1b2c6ce8db31a3e00fc6d986cb044e08cc11a8057126a347c65d8ccf185200845d48b9707b624ac4578691132e17d40b38c3517d607c433988e9130a229c4bd8d9d0b322454044827918b62f945fd810b00c631345628bff074606bc0778737085e0264033806d0d3211cc5454057932e242426d8d9d00ae35240108599131a24d422e80eb083229643fe8667032630a45d48b9707b624ac45786910bea059c61a81f1197619cc66788e9130a229c48484db17ca1bec031806f09fa11dc01d88bf00b21c24130887b05fd00fe4ca8d0900d2020434c87a10cea35242398109007d09e614c8269114e144409b8ae7043611941c2819d1016) (ReplayFast.packedGroup 6 0x2744c688bb002e022414c823f16fa1b2c11982350e1601ec1e3805516da087a005c1530345002600b8999059e002c00e89950042020c2868593011224d4137890b0e5a020400489970002007c00b8999059e002c00e8995044e0084041808108ee09bc4cb850d0e5a002431d89350cb2164c0448139026e06fc0de82490d960d3c1a8895300ee00b43f687fb14720ab403880f3036622d400183bd14ee2024114402d93322eec531867715c2000c35883f11012359a00fc0a1014e298c23780f306f608cc11a87ff14721db43c7829f055a00141e3844508c209241608469015606c455b401d802e2664167823f003a02241198235078e24d411386cb05322df450480210016020c321850d0b26025415e83a10002042c23b8c910cee283435184fd037228dc05084f9077a06dc57384cf03660e1402682af056602dc0ae401d803a265411380210016020c2868999002e00c400f401d844e1b1c3f780210016020c32c8593002e2664167895b00b21cfc49a809513c6095c15e87c1153e00e401f401b87da08b4051400b8b3200845d48b97125601a41ed88af03e230a461a84370036005c4cc8db3199e24540448d1f126a00745f2800b132a3424485872d01021e8419c802d1a92011438c8227197619d453a8b71089e015c2e98bfb14762e1c5628c311a4e2d640c8893f121a1cdc0648bfe80af32ec3d08d1f172e0f6c49588af199e263459181931756320c58984b500c62ce4562817b18621cdc69381f8808b02245568148805b005c0058995121624d42cc82cf011200843f780590ba607a400f82270059007e49a87ef0e5a298c16780a08017005c49a8599059e02240108299047e2df40058017047e0a645be89350b320b3c044802100b2174c00f8227074a1b1c016863503d219a432a85450a862404608400b8d9608cc11a83c70386141c43681f50016235c47587430e8a2ab42798217147a0dd415e80a104ed00b636383a50b3224d408587c5007e22fc45a85450a7e1f5c276401f8b32008449a8017011201642e9810b0e7e08fc14c8b7d0d8e028412b837b021a052200ec599002e266416780210a2204e409b8249005a2654396801d008a2c940c289350cce1ff456e8bab003e002a022c0210a2200b44ca80170e5a0074113800917522e5c495806907b622bc0f88c29186a10dc00d8d091a3e1e8419c867514ea35245b8844f11d232ec6d98999199e014c5628c311a4e2d644618191135a24fc4868737008a212c61480211256229c0eb895f029d01164cb8d9f0cfa079200fc6fd143d00260408935131a064c0338667083211743fe818500122eac25883e713b2007a00ec02117522e5c495806907b622bc0f88c29186a10dc00d802d1a12347c4ca87a10672005c28889350b3236cc66789150112016442582271976069433a88e9074a000453a8b13006205dc2f5818501462fec1d58b250cd201cc115845b158a00745f2812f1a4e0f7c6cf8c9707e610bc0c84031932a1f6436381a5004201643f78081002e1cb4485813702720924288893513320b3c118847701ae0d740ba823306a2254c0018677077a037403b88090d62088c44b402d802e04dc09c82490a2224d42cc899901120a645be8031002e04dc09c824905322df40108511126a1664044873f00b21b1c12b802d0216089c01c80a307da07d4509818312a500c64a98a090d9608cc1a78385009a060c42280450e5a235c475874309e60e3c20b8031052a00b415580c304f2042c0f68a130b4e13f427c81d5039e3592018c299002e04dc09c8249059e015c4cb8131116e09ac1d980650062016a022c017026e02244a9818302720d3c365824914120a645be8511126a1664167800b04ae07d43338a130b4e26340ea81cf052a00b4155810b15c206e46b28bb280731b1c09b813904920a645be851113320b3c3e2837b08ee0dc400184070cee08cc1a78953008a1ac406e8077132e0e8440484fb063e00e42a8402d802e05e411d4029926a1664043401780422ea45cb83db125622bc348802d013a2c94641816703e224540598c1b086e006c00b850d0cb202fc20b88bb14d208140418ccf1a3e1abc08189370b5a03b4133825b1b3e1b846a48227197611dc5f5816d16ba2c4c0148ac500760e8c0778db116e2012c5ac8d271862342c4858b7508de1a4c42786c280932654485872d18461ff411e402d80be35246d98999002e00845d48b9707b624ac45781f10d22333c48a8d1f044e32ec474897f12fa261405d80171332017c016822711d2333c65d802117522e5c1ed892b115e07c4348809912fe25f44c28d1f1a92020c3218915053202c459280b318362fac02487470e5a1d0c3a2880b1a16025433a82bb02fe029428680c1129a04aa052c0fb04b9012600b899900be00b41138cbb199e00845d48b9707b624ac4578691013225fc48a80b1164a02cc60d88e903e225f44c28d491b66036c33e80e3126a008404186430a1a166428b84db1212229c0aa811b0a5602940608375028a2f044a8857110b2116c0248a770fda13da071cd9f00762c4c01440db926a190c2868599132e0254453811b0a5602943f687fb12a215c453b885881772654684826f02961e844cb8d9f0c5e0ce433e802509fe0cf45b8806d14ea2c9433a80b3183502860508a1e81672ea45cb8c8307b6)) (q (ReplayFast.packedGroup 6 0xe8401880f503be0c2a01dc90b0e5a00b4002899305021434321863b125a22e419e803112ae00ea01fc9930a1a1cb43a9827d091a106423b8271175500ee32883750032095201cc6430a1a0a041e480c109b6101c5d9816b01e6027c68340378586054201ac9990d5e00144c988bb0d0600b452d86cb0ffe24c40808d6f08ce0382018ca5b0d960382016c005098500ae4cb866d074200546ac4025976619fc3d9813c80470b642038242800309a40008996804334cc69a89370f4a1eb410d8407115a035200fc8c313060ee400f401d8316007200fc1970352371c00ec2fd0841005e3578701082e1adc498816e8017308c0374009926a166422e80ea800b08bc00481270466002c4c680170bd6001427781d1011224f465b859310ee08d4176400b802e17ac0028009024e00842fc800b0515005e00289330b32005c0048127046622ec277808903a2011c35786cb046a140c1768615154619c413284f5043e1a942f48a65012e121c3f687fb0f0621fc20f877f11f623cc4a88ca0802f0014514898c8017166c31183d2800b0024093802101120744023800b000a00744ca801f04a6008c00b898d17da3292011c009000a007c04482350d96094c00e8001132a1cb44858c2308ee32442478411082e03cc0b5837518320ab200fc0050016002400f802317da3292011c98d00420024093808903a2011c4cc8005059e00744ca8997123a1a6400f84e309b21064011800b0b26237c22e80ea8047281442080330899007e0048005003a26544cb891d00462fb40058593126a1cb428b810b08ee0094002801d132a1cb44cb80091332089c34c82cf024e0a7c06580f30d96007a012c02b0d960094247402b932a2474208841702d625343ab4025803a265448e8023001226641138699000a0b3c00581270112074402388bf116a00cc519814708121f843ef80a90ed60f8c53b80d90faa0b6a011c01d13320014167800b0012089c093808903a2011c3658134803b2664002800b0b260024093808903a2011c14c823f003a094c15e86cb126a18d45be810b192100764cb801d0012002c015800514222fb4652401d8532001411f8b7d00122664044812703a2002c0158a110d962fb42da82cf0b26145c49a8269021632441b88a0d06aa08cc11a8359191e0f1c0f981e3020e03e457882930f6e1a6c2048445168227c200bc0f701ca1064302880f0c223232002c021000a002c0414005800a26544858d090016164c0048999044e23a465d8db3024e008404481d1008e333c48a8ba9126a00dc03f814b0e5a1e846a4895712a2308c23b8017132a052c31784ff0c5a1cb448580890a2e1a640668a3f082e280400e83fe802f265c6cf82530cfa1b2c037848f19222c9420887ff0fda1cf40d680f308de07c44bf8b130eda25f43f38035130a034468f8aff08c2290419c821517f600946238b7118360182002c01700122664113800b0b2624d4011810b08ee00ac5088299024e0744044835f04a60aec365835500de123c64882350836104420b87ff10160dec3a38465000a0e3407a802d04d205341ba882f08b610f412c81c6805b19b42a88469061e0fa40dd8c16802f1b2c0048999044e23a46678cbb00422ea448a802317f60d14093800b132e2c4c0f7802b142202344bf897d130a164c49a810b002a05c45948d9d01120744023802d1a9236cc5f28a3b183600ec6348c4d0fce1ff400b402d8b260ccc6a7824d132d008e004800b005628440e8819d0f9e254a005c009024e3284005401f80661bd2005c6cb0016342468f8009044e23a46678c29197600845d4891501120dcc5fd83450ce626144ca87a106721fe42cd807905921cb4485812703a2011c31a8935021611dc00f899704a604ec0378d49164a07f40d68b71053a01aa00fc9950d32229c5198473003b1024237876a80372b1400d400b8d96002404481eb004207444cc822706e61fe42cd800b03e6049c0e680470c6a24d408584771a3e23a46678c2919762ea448a8bfb068a19cc4c28db3003a0464129867d016a1f14247806f1a921044592873d035a2f9414e8a3b186a2e1c562801b0076342c6cf80791056310a00ec021011200240e88999044e0dcc3fc859b00160a6449a810b024e011c31a88e9199e30a465d8ba9122a2fec1a28673130a36cc4cb8d9d114e005c3f787fd1016352459287470e7a06b40a68be5053a28ec61a8b870d1a00ea00dc8e9067219d453a819a802f0a6423b8c910cee0dc450686a309fa2b84203843101b2004c4a3802302b60b441aa400b926a042c09380470c6a26340c983e113c217bc36587fd083201bc52c84fd117e094c29f8533080e12cc24c83eb132e22b42ed40098042002445d84ef002e24f4357800b0b261964286808314d21854387801b132a024400386b709fe0eea00dc299047e1b2c5be870a80170084004809d131a2ea45cb83db125622bc1008691164a320c0b38c29186a245402986d11a3e212c00b8ccf011216640058d49003a265468487a1047207ec53a8b71089e089c65d88e916f22b146188d2716b2006c2e98be517f631345ff8737121a24fc0c880b91b6219f41dc81970316108417e8dc7162606aa00dc99501021cb449e88bb09de144409c81370226092400f87bb0036105c04d401f932a03cc15689cc803b0024357893d0042) (ReplayFast.packedGroup 6 0x285420c87fd08f211f417b80311331005e00f898b01160a6402d8291002e1fec0158021000a000c5cb892b17ca00a2010c04b132e00144c98643000614346998d350042094412787a90f5e19442608ae9146d012e0158d9f000a000c68f8d4917522e5c1ed892b115e07c434385f502ce309c61a8159199e200c0f38b5d00962c4c4c58003131a212c592800512562e5c6138ba917ca05ea025cd9f11d2333c0ec8c4b01de2dc4024804b11d2058c11387368097349c5ac804a805700144c9808b13160a64001898d1a3e35244258b2517522e5c1ed892b115e07c434385f502ce309c61a81590502333c1e4800701820a0c08e8b13081224dc6d98adf015a200c0f380d30ad600ac5f2817a805723a466781d9189603bc5b8844f135200ac0cb88c316b2349c0b182270e6d005e00289930116262c14c805b05221d1c00b82690792001c0608058802f00144c98003002e266468f8d4917522e5c49585f50c860a044cb8d9f057603ec02b8b5d00922dc453a805d17ca00a202ec003000a309c5d48b9707b624ac45786870bea059c61a88e9199e200c1d18ac5044e32ea02dc98b000a264c0458003131a1ffc68f884b164a2ea45cb83db125622bc0f886870bea059c6138c3502b20a04667805d000e2c4c49b8adf1006079c02d8be502f501764c580051326000c4c687ff002e266468f8d4910962c946138ba9172e0f6c49588af0d0e17d40b38c350c860a044748ccf132e367c15d80fb00ae2d740248b7114ea089c65d8beb07462b145898ade80b7347c6a488e9199e076462580ef16e2113c4c58d1f0532352400289930a1a0a0447489090792001c06088a7050614ac08e8409126e15c42b68db3015a034c06c856b135200ac0cb88c316b2349c61881631a161cdc396863b0d3211bc37586e30ee60e4c2ac8a1c80b3136c48480051326190c2868935179e0dd43b4818709ee17f202bcd1f000600145d48b9707b624ac45781f10d0e059c6138c3502b223a4667816d17d6089c65d4017800a264c14088bb0d6e005c51f81871ade1a12024cd9f132e26646d9867d009100c6002899308f2000c20c8a1508fa14343fe82f71b6612046a48ccf184e00c45f28ba9172e0f6c49588af0fca30d42fa80631006265c15d867d02ae190c1408d9f11d203ec68f816d16ba26a4015819718022dc453a82391a1601b202acb970be9014e3ce892915fd01264d481f70055011e103825480430fb4010400d81be0032016c00301190006000898a805700b4015818e808b001425f403f800a324a01dc00517a900e60028a72806f001459d4035932e0d7c10c89b8806713bc0d0402d805a1082002c005131500c65f2898f00062ea4214402d85e200ae117898b0002263a014cc731752309c2fa806280472e2c5d18374803f263c4c5802c8007000c4c5401b999e006a00ec7370489006e65d89850035003e168869f0065000e002800f132500060028993000600744c6841904e611f43fe865f0002033c446401d800a264c0078083000600144c9898d001e1064139847d03261ff432f80011932223428b84e9132e159c024898d145226641db8036801b03a445381fe800f101c1e44003800a264c00780830056367c01180051326003c000801f0052089c49a808100060034485872d132619642c988bb000e13fc1dd89db08da29a45ea85c318e900360168d491a3e1e844748ccf000a264c0078ba9011a07c46138cbb0ce62614684833916ba1a444cc8db30cfa26a45f287e5186a19d453a8b711802065c00e8dc713062d646938c31158a2c4c0028c270102264c2c9800f175224ac3218063007e1f9a001c35f173e1cb4016807d000a264c52d8299047e0e8436587ff00063294006803080072afc50e899900060a82015c0051326003c11380231326020c4c985170102000432c8477132622e44538237020a1b245194029800a008c0c688e5171d008e00f802d000200144c9800f132a296c3ff8023005226541d0835f058600b452d87ff00fa08cc365823f053224d400289930cb2164c0068ca514422c0423b8c910cee0dc450689110d6213f434f8003009a3584015823f05e6004c19380b707122112014c999010a13bc45d86af0776097c02e4023800a264c00789971212264c32c850d031a136c45388e511ce21044e380290045007e0028993001e2ea40168001011a07c434889350cb2212c68f88e9199e35246138b97050224ac0c688b911a62394473800709e626646d98b8b164a2c4c0af8adf186a10dc40186d1003e1e84040816d08ee2e3c33e80390cfa00144c9800f1256212c5d48b97184e2b7c321850d050200b468f88e9199e35241138a5b047e0e8465d86cb0ffe0034562825717f60e8c08b81b919622dc46cf8737089e30041cc8165006900e66848039044e08e46cf8cbb14ea00ea00fc005184e212c5cb8993001e2ea40168001011a1a4432c88b9031a23942798b8b164a2c4c0af8c3503e210dc4958adf0da2001c4cc82cf1b66239c46986430a1a0a0449a8d1f11d2333c6a489951a16089c52d8029047232ec36587ff02e62b1412b80ef186206e45b88d27132e367c07d844f16b219f400f403b96ba2b145b889a91862300401ac1971a4e267c00e4031805a00144c9899911761abc04280011262001c01d835f0e5a0b0c1238953006a))) (q (q (ReplayFast.packedGroup 6 0x59c61a81590c76242c2d086430a1a0a044c5884b1a1223a4667819f006e352423c8b2516262b7c11c87a11846177408484c10dca004e5ae8cbb00a20122007c0051326255c3308044800f00444ca890b0eda00144c98281000e11ba005c001002226543968227001500360018ba9000a309c4c9895915bd002e00a8011132a242c611801708ee002c00b8011132a242c61184771316001403e87a1002636cc65d803b1a12309c474800317521b2420b802d1626123c0f886910ce6003c0028993082e1b241be8011132a242c2d084031466262c03e80051326190c006856f0a42265c2188d6d01b208cc091813f028202bc1a4804f1315003e237847109fa1db414f87fd088a1f9c4dc80d102e2059c61a8d1f00362f94031400b80160e140b58411004200444ca890b184608d4008899508ee1b2c119800f080e28ca010c6cb091d002e36589350006002c5068371002e00444ca890b184611dc3d080051326004c65d85a10076342461388e91752333c5e582c9129a265c6cf835f0a36008400880050006004c65d8d09184e23a45d48ccf0ffa2c9439e81ad004619d461a8be50fc9008e0028c2700062ea4592873d03e219cc4c289930b4226545e5894d1b3e1e8401d8d0902122d740248b711a3e29d2010c4fd0cee2584354802106ea07c434881dd0ce626140118003000a264c5d4898b04962c4c3f3402382ce30d433a810916ba01245b88d1f14e9002e00b8011132a242c6118477131600144c9807d0f42004c65d85a10076342461388e900062ea4667800b091e2c94208873d035a11bc23881f10eda0a7c5898673088a1f9c4c289b901a205c40b38c350cea042449a8bcb129a367c5ae804916e2347c53a4017800600144c980828027005400986cb000a264c2d08011132a16bc42784e51216005c5bb895112ae008c4ca80051326000c22082550f321e742ba860e804700144c985a1002226542d789310e72000c45d89db090e1ed420b888914b2288c38883e316e5004e0088015004600144c989951216005c2d08027002200540028993132a004c5bb40278eda11042d78823090e28fc4444013800a264c4a88957117616842d7846f03c2217c2088012804726544858c2308ed00860018ba9004d005e432885d0d7d005600289930a1a00144c98999002226542d085af004226644118005132600444ca801716ee25444ab80031176242c2d08a3f08821db435787990f3a00544cc80051326000c27287b50f261aca00ac16b008e07842088015145900864cc88230022265439c88bb12161abc2818003133222ec00289930cb213bc1dd81a107e208740b5401780221cb44ca40158c3611aa009c0051326000c2af86190ac500464c58017003e0a640118997008235b401f801113320214357808f1262008401a80011316007c14c803f002e008c0208011010a266401089310d5e01f44cb8d6d000a264c321835f0b421b2c11a8013003e005c0208023132e0d7c365898b007e00444cc893100fa1abc04280151ada0a6407a855103be098c40580e71372034c62280328027254c23283850522202c0708d6f024a00aa008c01500fa265c1af823305320aec1aa823506ce0dac0098011057e015c025403f8006005c0118997008235b400289930c8614342d0898d0832197c01f865713b215844ab851f0ffa1b2c5a4883f0e22107c136404193160a640948123028204fc1198462806b0b2407e80931026090440587da8027265c15d807d03b60a64232834917d201340098189074e00d2011c26900460104002864313250106113805b000a264c28c86c9114e351c20282cd162d008e0008909000a264c021802300b209043a3898b0532005c03e804100b2010c0028993000204746d98419046a11941c68375044e0172020c0410ffa017c1c6895280bf00144c9865f13160dd45c584591aa60db44dc404180b200144c98001023a090411380431b6601741ba838d12a5008e4c684190cbe1ff401180c700821b6c2cb837b00b70014006899280b3262c0028993002e00042d0801f0532016403e8be900b6089c021811d1b6601741ba851680bb262c0018ba916261f9c00f8d1f002e01f40028c2703de02345f287e5186a0d2c14c8d49132600042d088e900ba0014141899280bb26e4069805d000a351c4c9405d8af2018c006833b1272342c00d405b817a004c4dc8953088a0e342df8375171627da02cc98b0532202c0218005132600044848017131a106432f86cb0046031c1c6881f00821b6c4a9859700260dec23b84b50cee12843c387891a99008e011898c8087262c14c86a30e1e016438786a3008603b40018017003e00540b8898b1a3e090407480f7126e1c3c35180051326000408e8db3184e2ea458981ef011a2f943f28c35069635242d088e90d96089c4a98b81071a1f9c1ba806300360cec6854043931a1064365804280b3202c3658676805700144c985a115b210e401585be80af039c06989b8809701f44cb8299052a254c14d8bfc8077007c6a4403196ba2dc4024402b932e1abc49888bb000a264c04288230e4613ac15d81208043262c3a385bf101635ba00bc00513261434321803b000200144c9801708f2106423e850d0ffa16843218021121209a400388a709b614ac68385330a6e1a8c2164021800600144c980170a1a) (ReplayFast.packedGroup 4 0x2c946a4817b018a0072003cb13000e002c0088005132616844ca890b0c76003c00984cf147e136c6cf876d00062ea45cb83db138207c4613892b0d2201540b38c3502b2190c28682811a1223a4667800d034e11dc00a8017001600144c985a1002a000c14081a708ee367c5d48b9707b627040f88c2712561a4402a8167186a056428680111a1226544748ccf0fb2352400c841104361ba465d867517d62b143d0848f186205a445d8c1d00610066002899300160a04008846f1329005e11c87f104f61cec09e841700ea10142938d490dca1e842478cbb021222ec00b400d80222654005800513260a0431d800f121600343b64017958a2d746188a710091005600289930c86000c4958b971316212c6138ba915be0adc2468b2480271db400289930c861434140899509f2174401287df075d003623781e108221c54108400780222654485876d0016003c00289930c76190c2868007002a262c425800b000e367c0088995000a264c485876d001e000c5d48b9707b627040f88c2712561a4402a8167186a056431d86430a1a0a0468488e9199e1f6451a8d491626003411c87a11956177400c879b02121ba432884c1002500563f8827b002a194400c40159b3e00444ca80051326002c007800317522e5c1ed89c103e2309c495869100aa)) (q (ReplayFast.packedGroup 3 0x13e4147800708862ecc57080010d6e36cc23b8b13184e2ea45cb83db138207c4495869100aa059c61a8bd71216212c68488e908e21a8c2658b81164a2b7c68f801a801b000c002899300160a040088995000e110c23b8b1308822ea45cb83db138207c4613892b0d2201540b38c3502b2262c4258d09147e0034060841700ea084c6cf8d49164a2b7c11c87a1091e042445d8b5d00922dc468f8a74801b00444ca8007088228fc1ba8be5002234240028c270006002c5cb83db138224ac5d486911326000402a8167186a00a411c89950e7236cc140844308ee2c4c0f881591316212c3d086a9021219dc5c087ef044e) (ReplayFast.packedGroup 2 0x4c7822f0d96000c000898d0079000e0008005000600444ca898d083229644c9865f0b421ff464c803912161cb4611883f117e1cb44c687fd1776064c22e800900a600ba000c011132a1cb400f86cb1316352400180051326002c1408011132a190c286800d099e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x804000080a0000080a0001000000004000800084008000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x804000080a0000080a0001000000004000800084008000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x804000080a0000080a0001000000004000800084008000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 75, 86, 91, 107, 122, 156, 173, 175, 183, 205, 207, 215, 234, 243] 0x804000080a0000080a0001000000004000800084008000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 37 ≠ false
    have hv : Q7.OrbitH7.ext p d 37 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j6.mp hpred)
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
