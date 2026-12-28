import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x159eac556)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1ba1742a81d) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ba36c6585b)) (.fork (leaf 0x16e27c4b893) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ba3346588d)) (.fork (leaf 0xf21dc39837) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1722a453889) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1528f4)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d61ac3182b) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1be2844f89b) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1b635469893)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1ea3545a875)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14167b4f4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1656c3584)) (leaf 0x1822f45689d)) (.fork (leaf 0xee1a433847) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1fa3746689d)) (.fork (leaf 0x13a26c4a88d) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1021fc3d86f) (leaf 0x122894))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1f63dc79873)) (.fork (leaf 0x1da2f45682d) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x63e)) (leaf 0x1d234464889)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x1822844f821) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1a228448889) (leaf 0x129822))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14c69128a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 48 4 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(pinD h 57 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(prev h 51 6 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(finish h)⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1606b9296)) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1021842c821) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x13e2744d893) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xc8589310))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1d62ec568ab) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x15687c)) (leaf 0x1ae324638c3)) (.fork (leaf 0xfe1bc35867) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ea394628a5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ba3646a895)) (.fork (leaf 0x15e27c4888f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x2023e4748b9)) (.fork (leaf 0x1e22c456891) (leaf 0x146685508)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x14f8ee)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1d21e434867) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1ba2f45089d) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1e234467851)) (.fork (leaf 0x14624c41803) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1de2c45782f) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1d636c678cb)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xb8569236))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1d638c5586b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1aa2744a893) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x2023e460881)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x15269d28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 50 3 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x15d6b3564)) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xfe17c2781f) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1b22644b889) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x19a3144684d)) (.fork (leaf 0x1021e43a869) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1da394668ad)) (.fork (leaf 0x15e2b4558a3) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1548f8)) (leaf 0x1ca354648c5)) (.fork (leaf 0xda1ac2682d) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ea394718a5)) (.fork (leaf 0x1be27c4d88f) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e635c69893)) (.fork (leaf 0x19a2744888d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x112a23)) (.fork (leaf 0x1e22c4578a9) (leaf 0x144681286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1696cb29a)) (leaf 0x1822fc5b8af)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ba2744d81d) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e2344678cd)) (.fork (leaf 0x2022043f861) (leaf 0x123896))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1e638c69873)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b6334658c3)) (.fork (leaf 0x1e61dc39853) (leaf 0xb4561234))) (.fork (.fork (leaf 0x107145) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1c629451883) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x16626c49883) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17a2d452895) (leaf 0x14ee9628c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(prev h 49 4 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 52 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1626bd578)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1c61cc33863) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x19e32c6388f)) (.fork (leaf 0x1f61ec3985b) (leaf 0x121812))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x2023c4778b1)) (.fork (leaf 0x1d62ec558a3) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x18ff1862e)) (leaf 0x19231c62889)) (.fork (leaf 0x1de1bc3384f) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1c22844f89d) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x12223c46889) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1762d459833) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x173ee02a0)) (leaf 0x19631461883)) (.fork (leaf 0x1d61ec3686b) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x202384688a1)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1a233448851)) (.fork (leaf 0x1922a444809) (leaf 0x12581a))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17e2bc4782f) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1121cb)) (.fork (leaf 0xfa1d439855) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1f23646b899)) (.fork (leaf 0x1aa2d44a815) (leaf 0x12c828))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x4e01c)) (.fork (leaf 0x16e29c4b837) (leaf 0x1566a5290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(prev h 50 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(prev h 63 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 55 7 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(bitC h 36 1 2 (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x14a864)) (leaf 0x1f22e45a899)) (.fork (leaf 0xfe17c2d84f) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1be36c6585b)) (.fork (leaf 0x1ae27c4b817) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1da374688cd)) (.fork (leaf 0xee1cc33837) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1722c454889) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1538f6)) (leaf 0x1ca334628c3)) (.fork (leaf 0xe21b43584d) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x10f1e3)) (.fork (leaf 0x17e2844f81f) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x15a2744688b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1622bc56891) (leaf 0x14267d4f8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1686c929a)) (leaf 0x1fa2f45689d)) (.fork (leaf 0xee19c23827) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1ba2744d88d) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1021fc3785f) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1f63cc71873)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1b633c668cb)) (.fork (leaf 0xea1cc31853) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1de3b47586b)) (.fork (leaf 0x1c22844e891) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1be35c698c7)) (.fork (leaf 0x13625449883) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x2023f47d8ed)) (.fork (leaf 0x10d1b3) (leaf 0x14d69328a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 49 0 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(bitC h 48 1 1 (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 52 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(bitC h 24 1 0 (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1616bb574)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xd619c31843) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1762744d893) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1a233c6584f)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xca58d240))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1762bc5588b) (leaf 0x13e8cc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x15787e)) (leaf 0x1ae33c63847)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ea3746a895)) (.fork (leaf 0x19e27c4788b) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x148689288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x150870)) (leaf 0x2023045e8a1)) (.fork (leaf 0x104169) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x2023846f8d1)) (.fork (leaf 0x17a2744a81d) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1c234466891)) (.fork (leaf 0x15224444809) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1de2fc578a7) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d636c658c3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xba56d236))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1d632c5586b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1c23646b899)) (.fork (leaf 0x1aa2744c895) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x5)) (.fork (leaf 0x16e2cc4b837) (leaf 0x1546a128e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(prev h 50 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(pinD h 62 0 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x15e6b5568)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x10915f) (leaf 0x19222424809))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1722844c889) (leaf 0xfc5f125c)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfa1ec3985b) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1da3345686d)) (.fork (leaf 0x15e2b45582b) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1558fa)) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x1da1b42682d) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x17e27c4781f) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x19a2b44680d) (leaf 0x12781e))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1622bc48831) (leaf 0x145683504)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x16bed029c)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xe21a433829) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1422744a81d) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1a233c64851)) (.fork (leaf 0x20220430841) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1de2fc588af) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1d63346588b)) (.fork (leaf 0x1e61cc31853) (leaf 0xb6565234))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1662ac51883) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x13a2644a893) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x2023fc70881)) (.fork (leaf 0x1722dc598a7) (leaf 0x15069928c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(prev h 49 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(bitC h 46 0 4 (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(pinD h 60 1 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 53 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1646c1580)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x10a163) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ba3546689d)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1be33c6384f)) (.fork (leaf 0x102a03) (leaf 0xce595242))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1f63d479873)) (.fork (leaf 0x17a2c45682d) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x2b9)) (leaf 0x1a232462889)) (.fork (leaf 0x1021c437869) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1f23a4728a9)) (.fork (leaf 0x14227c4c821) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x14224446889) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1762dc59893) (leaf 0x1458da)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x176ee65ca)) (leaf 0x1a631c61883)) (.fork (leaf 0x1d61ec3786b) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1d6394718a3)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ae35469893)) (.fork (leaf 0x15623c45883) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1a23346584d)) (.fork (leaf 0xf21d42a835) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1e23b4758e5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1b235464859)) (.fork (leaf 0x1ae2644b893) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x72064)) (.fork (leaf 0x1722dc5a899) (leaf 0x149862)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(prev h 51 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(start h 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(prev h 56 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x15aeae292)) (leaf 0x1822e45a839)) (.fork (leaf 0xc217c2d84f) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x19a32c4684d)) (.fork (leaf 0xfe1dc39867) (leaf 0x11e88c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1622a452889) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x17aeee2a4)) (leaf 0x1ca324628c3)) (.fork (leaf 0x1d61ac2582b) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1e63ac71863)) (.fork (leaf 0x17e2844f897) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e635469893)) (.fork (leaf 0x15a2444688b) (leaf 0x12689c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1622bc568a9) (leaf 0x141e7c4f6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x165ec4586)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xde19c31827) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1ba2744d895) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1021fc3d83f) (leaf 0xd159b244))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1ee3cc71873)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1e61dc3a873) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1131e9)) (.fork (leaf 0x1c22844e899) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1b235c63897)) (.fork (leaf 0x340580a012223846010) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x10ea1b)) (.fork (leaf 0x1e62cc49833) (leaf 0x14ce9228a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 48 6 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 57 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(prev h 51 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(bitC h 51 1 3 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 89 [73, 121, 25] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x160eba572)) (leaf 0x1762ac4d83b)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x17627c4e89b) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1de344678cb)) (.fork (leaf 0xfe1ec3585b) (leaf 0x120890))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1de3ac678af)) (.fork (leaf 0x1762bc558a3) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1887092ac)) (leaf 0x1ae33c638c3)) (.fork (leaf 0xde1ac3382f) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ea3646a895)) (.fork (leaf 0x19e2bc4888f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1448d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x16fed829e)) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1d21a433829) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1ba2844e81d) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1c2344668c9)) (.fork (leaf 0x18628c41803) (leaf 0x124898))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1de2bc5588f) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1d633c6588b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xb956b236))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f63ac6586b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1b235c6a859)) (.fork (leaf 0x1aa25449815) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x2023c460881)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x15369f28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(prev h 50 4 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(inc h 61 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(inc h 54 6 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x15deb4566)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0x10415f) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1722644a889) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1021e42c839) (leaf 0x11f88e))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1da3945686d)) (.fork (leaf 0x15e2b45588b) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x181efc2a8)) (leaf 0x1ca33462845)) (.fork (leaf 0xe21b42682d) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1be27c4d81f) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1e636c698c3)) (.fork (leaf 0x19a2b44e88d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1161f7)) (.fork (leaf 0x1822c457891) (leaf 0x144e82502)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x14e86c)) (leaf 0x1822fc5789f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x20230440841))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1be36c6789f)) (.fork (leaf 0x17a2844e895) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1a233c66851)) (.fork (leaf 0x20220438861) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1de2c4578a7) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1d636c668cb)) (.fork (leaf 0x1e61ec39853) (leaf 0xb5563234))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f63bc758cb)) (.fork (leaf 0x16629c51883) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1a62cc49883) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x2023fc7b8df)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14f69752c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(prev h 49 5 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(bitC h 46 0 1 (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(inc h 59 7 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x14c8e8)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xe61ac31823) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1c23746689d)) (.fork (leaf 0x1b627c4d893) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1de33c6584f)) (.fork (leaf 0x1f61ec3583b) (leaf 0xcd593242))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x17a2b45582d) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x2b5)) (leaf 0x1b232463889)) (.fork (leaf 0x108a0f) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1e23a472869)) (.fork (leaf 0x1822844f899) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x16224447889) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1f63cc758db)) (.fork (leaf 0x1e62d459893) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1518f2)) (leaf 0x1c631461883)) (.fork (leaf 0x1d61b43582b) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1e63ac728e3)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ae354698c3)) (.fork (leaf 0x13623445883) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1de2bc4782f) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ba344668cb)) (.fork (leaf 0xea1cc2a835) (leaf 0x11d80a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x15e2a4538a3) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1b235c4c859)) (.fork (leaf 0x10e195) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x6704e)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1576a7290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(start h 2 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨(conC h 3 (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x15ceb2294)) (leaf 0x1f22e45a839)) (.fork (leaf 0x1be17c2d84f) (leaf 0x12620c09803))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1b634c6585b)) (.fork (leaf 0x1422644b889) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ba3446684d)) (.fork (leaf 0xfe1dc33837) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1d22e454889) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x17e6f52a6)) (leaf 0x1aa334648c5)) (.fork (leaf 0xfa1b43584d) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1d2394718c5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1b635c69853)) (.fork (leaf 0x19a2b44688b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1622bc56831) (leaf 0x142e7e4fa)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x168eca29a)) (leaf 0x1822fc5d8af)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1c237c6789f)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1a233c668c9)) (.fork (leaf 0x1021fc2f83f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1f63cc69873)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x19e3346588b)) (.fork (leaf 0x1e61d439853) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1da3ac6586b)) (.fork (leaf 0x14e29451883) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ee35c63897)) (.fork (leaf 0x1a625449883) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x2023f47d8bd)) (.fork (leaf 0x17a2d459835) (leaf 0x14685c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 49 3 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 58 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(inc h 52 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 90 [89, 94, 26] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x161ebc576)) (leaf 0x1822f45d8ad)) (.fork (leaf 0xe619c31843) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1762744d88b) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be3446788f)) (.fork (leaf 0xf61cc3583b) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x114a27)) (.fork (leaf 0x1d62bc5588b) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x18bf102ae)) (leaf 0x1101c7)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x14227c4e891) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1aa3144a855)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1762d459893) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x172ede2a0)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xda1ac3182b) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023846e8d1)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1e234466891)) (.fork (leaf 0x15226444809) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1de2bc5388f) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x394368670cc1963084504a)) (.fork (leaf 0xf21d439855) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1aa2d44e895) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x7)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x1488e0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(prev h 50 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 62 6 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 55 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x15eeb656a)) (leaf 0x1762cc5583b)) (.fork (leaf 0x1021842f85d) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1b22e44c889) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xfa1ec3585b) (leaf 0xc758730c))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1e23bc758af)) (.fork (leaf 0x1d62b4558a3) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1857032aa)) (leaf 0x1111c5)) (.fork (leaf 0xe21bc3584f) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ea35469895)) (.fork (leaf 0x15e2444788b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1e22c4568a9) (leaf 0x145e84506)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x16ced229c)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xf21a433849) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1be35c6785f)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1c234467851)) (.fork (leaf 0x14622c41803) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1de2c45788f) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1b633c658c3)) (.fork (leaf 0x1e61cc29833) (leaf 0x11b806))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1f63ac7186b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1aa2644a893) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x2023f470881)) (.fork (leaf 0x1722dc59837) (leaf 0x14785e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(prev h 49 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(inc h 60 7 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 53 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 91 [92, 89, 27] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x164ec2582)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xd219c31847) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1b62ec4d893) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1de37c6788f)) (.fork (leaf 0x1021f43d875) (leaf 0xcf597242))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1da2c45682d) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x2bd)) (leaf 0x1d232462889)) (.fork (leaf 0x1021c436869) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1d239464869)) (.fork (leaf 0x1c22844f891) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1b235c69897)) (.fork (leaf 0x1a224446889) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1776e75cc)) (leaf 0x1a632c61883)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1e6394718c3)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1b6354698c3)) (.fork (leaf 0x19626c45883) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x19a32c6288d)) (.fork (leaf 0x1ea1d42a835) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x15229c52889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1b23544c859)) (.fork (leaf 0x1ae27c4c897) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x79072)) (.fork (leaf 0x1822e45b8a9) (leaf 0x1596ab292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(prev h 51 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(start h 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(prev h 56 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 58 [42, 26, 122] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x15a6ad292)) (leaf 0x1822e45a899)) (.fork (leaf 0xfa1742681d) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1f63746d85b)) (.fork (leaf 0x1ae27c4b893) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1ba3346584d)) (.fork (leaf 0xf21dc33837) (leaf 0x11e80c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1d22a453889) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x17a6ed2a4)) (leaf 0x19a324628c3)) (.fork (leaf 0x1d61ec3582b) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1e63ac718a3)) (.fork (leaf 0x14227c4b88f) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1e6354698c3)) (.fork (leaf 0x13a2444688b) (leaf 0x12681c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x141e7c284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x165ec4298)) (leaf 0x17a2d45689d)) (.fork (leaf 0xd219c23827) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ba3344e85d)) (.fork (leaf 0x17a2744d895) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1021fc3d85f) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1d236464889)) (.fork (leaf 0xee1d439853) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1101e9)) (.fork (leaf 0x1c22844f821) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1a22c448889) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1e62ec59893) (leaf 0x14c691520)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 48 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(inc h 57 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 51 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x160eba296)) (leaf 0x1f62ec5983b)) (.fork (leaf 0x10218428821) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x13e2744d88b) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1a233c658c7)) (.fork (leaf 0xfe1ec3985b) (leaf 0x120810))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1d62b45588b) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1568fc)) (leaf 0x1ae33c648c7)) (.fork (leaf 0xde1ac3384f) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1b235462895)) (.fork (leaf 0x19e27c4888f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x144858)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x16f6d729e)) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1d21a433849) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1fe37c6789f)) (.fork (leaf 0x17a2844e81d) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1a233c48851)) (.fork (leaf 0x18624c41803) (leaf 0x124818))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1de2fc578ab) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1b633c6588b)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1b235c6a899)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12b826))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x2023c470881)) (.fork (leaf 0x1722dc53837) (leaf 0x152e9e28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 50 4 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(inc h 54 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x15deb4294)) (leaf 0x1f62f45d83b)) (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x12222408809))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1f636c6585b)) (.fork (leaf 0x1422644a889) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ba3344684d)) (.fork (leaf 0x1021e43a859) (leaf 0x11f80e))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1da3946686d)) (.fork (leaf 0x1762bc568ab) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1816fb2a8)) (leaf 0x1ca354668c5)) (.fork (leaf 0x1da1b43584d) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ca38c628a5)) (.fork (leaf 0x13e26c4781f) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1e635c69853)) (.fork (leaf 0x19a2b44888d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1141f7)) (.fork (leaf 0x1622bc54831) (leaf 0x144e82286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1696cb594)) (leaf 0x1822fc5b89f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1422744a88d) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1a233c66891)) (.fork (leaf 0x2022043e841) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1e638c59873)) (.fork (leaf 0x1622bc5388f) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1d6334658c3)) (.fork (leaf 0x1e61ec39863) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1de3ac7186b)) (.fork (leaf 0x15629c51883) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1a626c49883) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x2023fc7d8df)) (.fork (leaf 0x17a2d44a835) (leaf 0x14f69728c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 49 5 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(inc h 59 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(prev h 52 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x14c868)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xe61ac31843) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1c23746a89d)) (.fork (leaf 0x17627c4d893) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x19e32c6384f)) (.fork (leaf 0xf61ac2d83b) (leaf 0x121892))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x2023c4748b1)) (.fork (leaf 0x1d62ec5588b) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x2b3)) (leaf 0x1a232463889)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1e23a4728a9)) (.fork (leaf 0x14227c4e821) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x14224447889) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14968b514)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x151872)) (leaf 0x1a631461883)) (.fork (leaf 0x1d61b43584b) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x11e23445883) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1de2fc5782f) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1a2334658c5)) (.fork (leaf 0xfa1d439835) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1ca2b452825) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x1f23646b859)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x6604c)) (.fork (leaf 0x1ee2dc53837) (leaf 0x156ea6290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(start h 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x14a8e4)) (leaf 0x1722d44c839)) (.fork (leaf 0xbe16c2781f) (leaf 0x11620c05803))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1f637c6d85b)) (.fork (leaf 0x13225c4a889) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ba3446688d)) (.fork (leaf 0x1ee1dc39837) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1d22c454889) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x17def42a6)) (leaf 0x1ca354628c3)) (.fork (leaf 0xe21b43582d) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x1be2844f81f) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1b635c69893)) (.fork (leaf 0x19a2744688b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1e22c4578ad) (leaf 0x142e7e284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1686c9590)) (leaf 0x17a2b44e83d)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1c237c6b89f)) (.fork (leaf 0x13a26c4681d) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1021fc3783f) (leaf 0xd259d338))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1f63cc698b3)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1d633c668cb)) (.fork (leaf 0x1e61d439863) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1f63b4758e3)) (.fork (leaf 0x14227448821) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ae34c63897)) (.fork (leaf 0x16625449883) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x2023f47d8dd)) (.fork (leaf 0x17a2e45a8b3) (leaf 0x14d693524)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 49 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 58 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(prev h 52 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 90 [89, 92, 94] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x161ebc296)) (leaf 0x1822f45d8b5)) (.fork (leaf 0xd619c31823) (leaf 0xea1541a815))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1b62744d893) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1a233c6388f)) (.fork (leaf 0xf61cc3585b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1de33c5786f)) (.fork (leaf 0x1d62ec578ab) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1578fe)) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0xde1ac2782f) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x14227c4e899) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ea3746a855)) (.fork (leaf 0x19e2bc4788b) (leaf 0x128820))) (.fork (.fork (leaf 0xba15422815) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1762d4598a3) (leaf 0x148689510)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1508f0)) (leaf 0x2023045c8b1)) (.fork (leaf 0x1d61bc3686b) (leaf 0x20238440861))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2023846e8d9)) (.fork (leaf 0x1ba2744a81d) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x10112b) (leaf 0x1c234466851)) (.fork (leaf 0x19224444809) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d636c6588b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xd214424809) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1c23646b859)) (.fork (leaf 0x1aa2d44c895) (leaf 0xf15db256))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x85)) (.fork (leaf 0x1ee2dc59837) (leaf 0x148860)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 50 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(pinD h 62 1 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 0 (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x15eeb6294)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x10aa13) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1b22844c889) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfa1ec3983b) (leaf 0xc758723e))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1762b4558a3) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x184f022aa)) (leaf 0x10f1c5)) (.fork (leaf 0xe21bc35867) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1d2394628a5)) (.fork (leaf 0x1be27c4781f) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1aa34c62895)) (.fork (leaf 0x13e2444788b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xea15429845) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1822c4568a9) (leaf 0x145e84286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x16c6d129c)) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1d21c434867) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1be35c6789f)) (.fork (leaf 0x17a2844e88d) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1c234467891)) (.fork (leaf 0x12622c41803) (leaf 0xd55a3344))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x17e2c45782f) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1d63346584b)) (.fork (leaf 0x1e61cc31833) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1c62cc51883) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x16a2644a893) (leaf 0xeddd43a6))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x2023fc60881)) (.fork (leaf 0x1ee2e45b8b3) (leaf 0x150e9a28c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 49 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(inc h 60 6 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 53 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 17 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 91 [92, 89, 123] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x164ec2298)) (leaf 0x17a2ec5683d)) (.fork (leaf 0xde1a433863) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ba3546685d)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1de33c6388f)) (.fork (leaf 0x104a07) (leaf 0xced96242))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1da2c45688d) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x2bb)) (leaf 0x1b232462889)) (.fork (leaf 0x1021c437851) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1f23a472869)) (.fork (leaf 0x1822844f891) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x16224446889) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14b68f28a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1776e72a2)) (leaf 0x1c631c61883)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1d639471863)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1ae35469853)) (.fork (leaf 0x15626c45883) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ba334658c5)) (.fork (leaf 0xfa1d42a835) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x16e2bc538a3) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f23646a899)) (.fork (leaf 0x16e27c4c897) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x73066)) (.fork (leaf 0x1722dc5a839) (leaf 0x1498e2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 51 5 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(start h 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(inc h 56 7 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x15b6af292)) (leaf 0x1722d454839)) (.fork (leaf 0xc217c2d81f) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1be36c6985b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ba344668c5)) (.fork (leaf 0xfe1dc39837) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1d22a452889) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x153876)) (leaf 0x1aa334628c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x3c43c8730e41c630851062)) (.fork (leaf 0x1be2844f88f) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1b635c698c3)) (.fork (leaf 0x19a2444688b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1822c4578ad) (leaf 0x14267d284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x14d86a)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xce18c23827) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1c237c6d89f)) (.fork (leaf 0x13a26c4a81d) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1021fc3b85f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x19e334658c3)) (.fork (leaf 0x1e61ec3a873) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1161e9)) (.fork (leaf 0x1422744c821) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ee3646b897)) (.fork (leaf 0x12e25449883) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x110a1f)) (.fork (leaf 0x3642e85b0b416628849032) (leaf 0x14ce92522)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 48 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(low h 113 [114, 115, 121, 97, 81, 49] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(bitC h 51 1 4 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 89 [90, 91, 93, 81, 73, 25] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1616bb296)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xe61ac33863) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1b627c4e89b) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1a233c6588f)) (.fork (leaf 0xfe1ec3583b) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1de3ac5786f)) (.fork (leaf 0x1d62bc558a3) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x188f0a2ac)) (leaf 0x1ae31c61847)) (.fork (leaf 0x1de1bc35867) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ba35462855)) (.fork (leaf 0x15e27c4788b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x16e2d459893) (leaf 0x147e88288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1706d929e)) (leaf 0x2023045e8b1)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x116a2b)) (.fork (leaf 0x13a2544681d) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1a233464851)) (.fork (leaf 0x13224444809) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x15e2ac4782f) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1d633c6584b)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1c23646b8c9)) (.fork (leaf 0x16a2744c895) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x20238460881)) (.fork (leaf 0x16e2cc53837) (leaf 0x153ea028e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 50 5 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(inc h 61 7 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 54 7 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x15e6b5294)) (leaf 0x17e2ec5983b)) (.fork (leaf 0x10815f) (leaf 0x15222414809))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1b22644a889) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfa1ec3986b) (leaf 0xc658523e))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1d62bc568ab) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x15587a)) (leaf 0x1ca35462845)) (.fork (leaf 0xfa1b42682d) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1da3a4728c5)) (.fork (leaf 0x17e27c4b81f) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1e636c69893)) (.fork (leaf 0x15a2744680d) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1e22c457891) (leaf 0x145683286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x14e8ec)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xe21a433849) (leaf 0xba15426845))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1ba2844e895) (leaf 0x106e0640a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1c2344678c9)) (.fork (leaf 0x20220438841) (leaf 0xd4da2342))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1622bc5382f) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b63346588b)) (.fork (leaf 0xe618c29833) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1c629c51883) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xed5d33a4))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17e2e45b8b3) (leaf 0x14fe9828c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 49 6 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(bitC h 46 0 3 (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 17 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 91 [92, 89, 95] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1646c1298)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x17627c4d88b) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x19e32c4784f)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1622b45288d) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x2b7)) (leaf 0x1d232463889)) (.fork (leaf 0x10a16f) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1c22844f899) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1a224447889) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1762dc598a3) (leaf 0x149e8c516)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x176ee62a2)) (leaf 0x19631c61883)) (.fork (leaf 0x1d61bc35863) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1d6394718c3)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x19623445883) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1a23346588d)) (.fork (leaf 0x1ea1d439835) (leaf 0x11d88a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x16e2a4538a3) (leaf 0x126645488)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1c23646a899)) (.fork (leaf 0x13e2644b893) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x6a054)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x157ea8290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(inc h 51 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(start h 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 56 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x15d6b3294)) (leaf 0x17a2ec5983b)) (.fork (leaf 0xfe17c2d81f) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1f636c6985b)) (.fork (leaf 0x1722644b889) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1da3346284d)) (.fork (leaf 0x1ee1dc33837) (leaf 0xc4581300))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x154878)) (leaf 0x1ca334648c5)) (.fork (leaf 0xfa1b43582d) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1d2394718a5)) (.fork (leaf 0x17e27c4d897) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1e635c698c3)) (.fork (leaf 0x15a2744888d) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xe615429813) (leaf 0x3ec3f87c0f71e43985b076)) (.fork (leaf 0x1822c4578a9) (leaf 0x143856)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x168eca592)) (leaf 0x1822fc5d89f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x17a2744d81d) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1c2344678cd)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x123816))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1f63cc59873)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x19e3346584b)) (.fork (leaf 0xee1cc31853) (leaf 0x11a804))) (.fork (.fork (leaf 0x103145) (leaf 0x1f63bc758e3)) (.fork (leaf 0x16629451883) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x16625c49883) (leaf 0x12a824))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x1468dc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 49 4 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(low h 123 [124, 121, 127, 115, 91, 59] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(prev h 52 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1626bd296)) (leaf 0x1822f45d89d)) (.fork (leaf 0xe619c31823) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1b62744d88b) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1de3446788f)) (.fork (leaf 0xf61cc2d83b) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x2023c4778e9)) (.fork (leaf 0x1d62bc5582b) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x18c7112ae)) (leaf 0x1151c7)) (.fork (leaf 0xde19c2782f) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1822844f89d) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x15e27c4780f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x148e8a512)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1736df2a0)) (leaf 0x18e31461883)) (.fork (leaf 0x1d61b435863) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x2023846e8a1)) (.fork (leaf 0x1ba2744681d) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1e234466851)) (.fork (leaf 0x19226444809) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1de2bc5382f) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x10f1cb)) (.fork (leaf 0xf21d439835) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1b235c64859)) (.fork (leaf 0x1aa2744a815) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x87)) (.fork (leaf 0x17e2dc4b837) (leaf 0x155ea4290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 50 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 62 7 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 55 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x14b8e6)) (leaf 0x1f62ec5989b)) (.fork (leaf 0x1021842f821) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1c23746d89d)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfa1ec3583b) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1e23bc678af)) (.fork (leaf 0x1762b45588b) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x185703604)) (leaf 0x19e324638c3)) (.fork (leaf 0xe21bc3384f) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x19e2444788b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x2023e4748d9)) (.fork (leaf 0x1822c456891) (leaf 0x146685286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x14f86e)) (leaf 0x17e2dc5789f)) (.fork (leaf 0xf21a433829) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1422744681d) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1e234467891)) (.fork (leaf 0x18622c41803) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1622bc4782f) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1d633c658c3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1d638c6586b)) (.fork (leaf 0x15a2a4528a3) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x16a2744a893) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x2023e470881)) (.fork (leaf 0x17e2e45b897) (leaf 0x1478de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(prev h 60 7 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1656c3298)) (leaf 0x1822f45a8ad)) (.fork (leaf 0xd219c31827) (leaf 0xda1ac1682b))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be33c4784f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x122814))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1f63dc798b3)) (.fork (leaf 0x17a2b45282d) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x2bf)) (leaf 0x1b234464889)) (.fork (leaf 0x1021c434851) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1d239454869)) (.fork (leaf 0x14227c48821) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1be3646b8c7)) (.fork (leaf 0x16228448889) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1e62dc59893) (leaf 0x14be9051e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x152874)) (leaf 0x1c634c61883)) (.fork (leaf 0x1d61ec35863) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1e6394718a3)) (.fork (leaf 0x14227c4d897) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1962ac45883) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x19a32c6284d)) (.fork (leaf 0xf21dc39867) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1622a453889) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1be3746d85b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x2102202402803004)) (.fork (leaf 0x1822e45b839) (leaf 0x159eac292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 51 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(start h 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe241c28312871f0bec1cf438d871e0e34189444986b60d8418b4447a16243021bfc37f1dcd110e1bf8ee4887f0dfc771443d86fe3b8221dc37f1dbd0cde19b8dfc88730cdc6fd4437866e37e2219c3371bed10c619b8df4868f0d1c6f74423868e37b2210c3471bd5107e1a38de8883b0d1c6f343498692373220dc3491b9510661a48dc888230d246e34403869237121ffc00b1b790dde1bb8d6c87f70ddc6b543cf86ee35a21e5c3771acd0f261a28d5e8287050c6a443c78286351a1a5c34b1a6d0f061a58d3486b30d64694433f86b2349a19ccd1906720cfc68543b38672341a1d7cbeb0be50b365f482cc82332fa408c40a797da029a04ccbe90131012e5f4804a875b225c5fc43a596e217b43ea439f87d60f621ccc63b177620a2024cbf1009203321c1c7850dd61d2a1c0c6bb0d7a30221bfcedb00023b721bec96912da30221bdca8115060c521bcc74b18f21d221bacd3f1a82025e2f7809717ed0d266e083211b850d1e6f18de5025f04bc5fd43439b9e30dc6e8433d9bfe1c6470043379be20c9c6f943319b5a36ac6c18c311b09002e6b8800b068a0ddc6d383311aba35b46be800b06ee050c6d383311b5236446c98d831b0a35e46b583791ab10cc66cc8d4f185e3542005c37b06fa0ddc6b783451ac20dd46a6834b1a7a0d2419b833d06860d1c198800b217e42f4666400b8016336a198c33119d10d1e1a38cf286870d0c680433d867a344219bc3371a410d261a48d2e86fb35c46c0437b86ee0d140a18d951b2e360c6c28d711afa35b46af83799a8e34fc6148d4086730ce467a831d19ed0ce619c8cf886ef358c1918d64868b050c1ba8d4a82870ddc1bc8345067e0ce468d8d1d1a2a34246858d0519f2050c67b437986b234aa1bbc34b1a710dd61ba8359069234b21bac34b1a750d6669180031a490d2e698831f1a650d2619b83451a3d0cde19e83371a1d0cf61a1833d19fd0d0e1a3834319e10d1e1a38349217a42ec6654349801633621a3c33119cd0d1619b833f1a190cde19e833719f90cf61a1833d19dd0d0e1a18345217642e466443458016335a1a1c33119c90cfe19b833919f50cde19e833719d90cf619e833f217242dc663433f8016335219ec33119c50ce619b8ceb06720cf485a90b319850cf60058cd086730cc466f4337866e0ce485b90b519890ce60058cd2866f3384198cbed19b9002e5f48cce8013002463b800a865f002463a800a865b0024639800a86570024638800a86530024635800a800f002462a800a800b001460c8006864f001460b80068647001460a8006800700146098006800300046088002864300046078002863f00046068002863b0004605800286332fbc5f58c04862f2fb45f48c02862b2fac5f78c0086272fa45f68bfe8603002c5f3800885db002c5f1800885d7002c5ef800885d3002c5ec800885cf2f5400542e59742002a171cb9d00150b865cd800a85bf2e6400542dd972e002a16dcb3100150b3e597800a8597230c00342c99182001a15fc8bf000d0af645e8006857722ec00342b99172001a15bc8b7000d0ad645a8006856722cc00342af9162001a156c87d00050aae43c8002852721dc001428b90de000a140c8670015097e386800684bb1c2c00342598e12001a12bc707000d0956382800684a31c0c003424f8e02001a11fc6ff000d08ee37e8006845b1b6c001421f8db2000a10dc6d70005085e36a800284231b4c001420f8d9e000a106c6cd000507d630e800683e7186c00341ef8c32001a0f6c617000d07ae30a800683d3184c00341e78c22001a0f2c60f000d078e306800683bf182c00341dd8baa000a0edc5d3000507662e88002839f173c00141a98b9a000a0d3c5cb000506562e480028323171c001418f8b86001a0c6c5c1000d062e2df8006831316f400341878b76001a0c2c5b9000d060e2db8006830316d4003417f8b66001a0bec5b1000d05c62be800282db15ec00141478aee000a0a1c573000505060038571000904fe003856f000904f6003856d000904ee003856b000904e60038569000904de0038567000904d60018565000104ce0018563000104c600185610001049e001855f00010486001855d0001047e001855b0001047600485590015043e00485570015043600485550015042e00485530015042600485510015041e2a68008820b151400441038a860022077c5150011036620f800881930bb400240c785d60012062c2e9000903061738004817b0b9400240bb85c6001205cc2e1000902de16f8004816b0b7400240b385b60012058c2b7000102be1598000815b0abc00440ab855a002204ec1410009025609f8004811b04f4002408782760012041c1390009020609b800480f704d400240798216000203bc109000101d6083800080e702f4002407181760012037c0b9000901b605b800480d702d4002406981660012033c0b100090196056800480c701d4002405f80e6001202cc0710009014e0378004809f01b4002404580d60012017c069000900b60338004805700ac000402980520002013c027000100960028025000d008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x190c32a85bd0b75175638b8b090e8e148c2bd821315e6147c1bd85c30bb20c6204dc09b2129174e04d90928b972c2400c8035006600dc01c802900060c742e545d190b621942ac45cb97e2172c2e9885b0ba1174e30480e10b76136c3768bf88b972fc430480e1049a084c2e5851e8ba321942e445cf8b7a1a8a2e6c2bd059224522e5cbf10c1209342e1831903d217642e385c910ca16ec26d85cb062a0a2c14989168b971b9c5fc45c984ce312c13145c797e220dc31286768b870abc15989148ae715cc2e088650362098a126c6450cae09342decc7f0d4915e641b85788b77190c32a86a28b07129c46589188af31c842914575912a2fe2291c74704aa1d1227ed07f09fa4202109c1ed0425094e3908bb715e5093632286570d45084e2918318803303843048a610426040c00c803500662fc401c8003063a09342998212849b2c2438b8bb90ade2194129824d0afe151c2c188430af61d242728207040115be01a803317e22ee438b8b09007200a42ba857915e615ec28b874684271824530803500662fc401c80290056000c2de85bb0426000c01c803500662fc430480e114c200ac01485bd020e219451a8a410ae216cc4c9856e8427084c2a345c194ca16b42b245bf97ea128c1a942139096084c132456f96121c5c3a3857b0add16f653086090b76099c62582628b772fc441b86250ab61c4c2698477146a29044c986af0d5615ac58487468b7318842eb45b784ba095c3a145b58dda0c622d9ca4314560f62269cbf109a6156c52183d88a47148c15f89148b63228c4eb459fa10e143c844452383da148a2cbc717164a15de5788cc115dd075e3c3878b181102a65948bd6814f245c6568914814b27c4604409ba11e0cb4848409998d20f7a00cc1d70aee0c740198039006a2fc404b80a5049a094c08186090006006c006853316122ee400c81d709ed00665fa840d014e02a400c809b013230ac43287170afe151c42185830af61d24272820703fd160e01a803317e200e42a3884910821c5c4328b0900060c740068af315060dec2a98621052e175c33d8b430d561ac4264856b06321d2411d877e8aff159438b8b09146a29042b887470eba2bcc2b7899106f515f611d823f0e8515de01a8029006600e45f88097014a075c2bb84f70a661c5c5dc8b0917ea1824206857915e615ec28b87468af71d743ac85648af300d438b8b0900662fc401c800300520c740068a8306f6154c31085d70f8a09b4425854708ee1d1c51a8a410d5e1aac2b5457783ae18240198bf1012e15dc0198bf1014a182453285728aef2fd4206857580662fc401a88370072189423b86ab0d5e156c5208a3500060c745df871310b620a43e085530ad62c243a345738b5a158a2b3c7c30f820c520ebc03317e2025c01c802903ae28ac2698547109606c413241d780662fc404b8039005215cc0198bf1012e006c00680a50c12159c5fa80a70152006404d8099081a075c08380350072000c0158a35148629041ec838b10ca2c2438b85710e8e1e1c2b5856f0d561d7434f45738ab6151c42581b104c9154e4c885528ae3193433086a28adf1e1c3c5856b0a8227544f88c090adb2eb45eb451385b2273a0ebc03317e2025c01c802903ae28ac269851283af159c5fa860900662fc404b80350072000c014802b03ae103441b86250ab611dc51a8a391486290435786ab17ee0f641c587130ad9144e28985468adb15ac58487468ad71e2c3c285410ad3132418c4567814a2994304803317e200a42d6856303ae21942b2c69d19161a7a2b1c85b0c4a1a722b0c7bf0f7a0c522afd0551632415a2a3c54717e1157645283148ab72fc441b86250ce9029605280590056009c2ad80a508162fd22adc35517f5029605288cb16121c5c5928aef15e233020edc1db062915660e582628aaf1c5c57b4555841a1d122a9c98f06291546425854d837a09922a5c777192e1de22a4c94f12a230222a3c675191619ca2a2ca4314560f6a0ebc26303ae099a052c533185a029401481b104c5145e42584b689c307cc18c44db8e8a325c3a140a5806600e45f88097106e029401584db08162fd4584871300662fc404b831d001a138428b454383e6129c18c82bb122915065c18b87181114f645289408a470aec18c451f93ae32ec4e8451b85960c6228bcb2511962edc1bd8af689b714cc26d44d397e220dc269451591262dac55245139096099a288cc910a2111ee23d8bf68a231b9c18a88c71112245a285c995062913de299853709d32c2438b8b2511962bba1aacbf506aa31641a8435586aa2fd2273c40b17e913963798bf889c70a7c13644e1932218a43e185d689bf20dc39084ce89b7134c5f883db0c4a290c33a44d7918e1356443891689a72fc451586310ce9133e2ca8b090e890bde17b82f1062513264e782b513a9131e19087b30dca1b72262c12d089512fe3d98b7116ad12f65f88279010a034225dc279037a09a225cc3210dca1c7436e44b7836209b2259cbf1012209e406844a792a6253418c44998cf22fc223cc9df08f112561f983d909270e441c9831288f711744da847993c60c6223bc67d17e111d6564877a88e71424051822088e303a4075831688df31443ea446b92ea25e418a4469845630ec113446787e62fc222fc94717e911765fb89b1057626d222cc38f08af) (ReplayFast.packedGroup 6 0x3fec5798e911dfe40d45938b23163a3a8c784905f1d723c5c7638f251daa3ce421f8f4f1dee3d947838f771e2a3c8c79a8f4b1ec23dd47c68f9f05c615043588541138e259453942e385c625dc4de8bf71ef63e942b984fd1f0e3ed46048f9b1f923ec47ed8fc51fd23f647fb8fe7200e3fd4802901d205e410c828905d20ce41c483d9085211a026c84e90a7215e111c85690a52136174c845908320ee41bc832905b209a40fc815901720161b9c4478b63155d15a60198bf1006a20dc0148517053a02a45dc87170ca213dc5fa88491082016401c80030056009c18e85bb0ad22bcc5938b1d0af60d4c3a482d917f21b9c18a85530c42273c32986a2849b00d401c857f006a00cc5f88039063a00dc0548a6109ee2fd40818003003e14cc38b8bb90e8e102c32b88650eb22bcc1bd86030ade09342ea465797e21c5c32887470f0e1e2c26d82e10a8e175430183150dce2fe2171cb5f13b20b8c4f38c088ca71ac42a0464593ea27bc18c4569863a00341bd862113221a8c2dc86ab168615a22bfc7170a450b8638b8651146a29042bf85410bfa180c18c8645062a0dec47a88fb041e2d545798b5d137a272c59188c505c23022328c8d315022bb2322c31506f61c74576463f91a6245a26bc4a712310d461a88bf48153009c054802b00b2135c1aa8bfa8b7b38e472745459d0a08dc74344d7806600e4054802b17e200dc2a28029006a18742a38003063a2c2426b8bf70bf616f438b85228c37276464389d28c33170c18c461393722fda307c1a7041e0c522decbf11192189c48c86770d56129a2c1c9d91912275a2a1cbf10426150c339455b8f0a1c4436f87488aab1abc3cd886c8a93152448c42118422155228fc71b09a71b9c36e40a9961200cc5f88029006a187401c80a90e2e148a054c55b004e134c53080a917ea00a40198bf1006a187401c803700b2000c015831d08161024202851f0b061d8c3ac87468b07187430784db17f62fd4258835305b215940ef83190c26084c38b85730e8e1e1c3c585830a820cbc5d28bd116ce2fe22c1c9d90aa61b9c5fc451f806a00a40138033007200dc02c800300560c7428f88650b91147e5f88bfb0c3a136c04b8bf50a3e187426d8c850c8a28d452085b3049a2fdc30b838b03220c6438b87470f0e1e2c2a0856d181227b44ec88a1062a1b9c5fc451f84261c5c3a387870f1616f45f8861d0b86147c2b98583170e2e0c604832f174a2f445b38bf88b0727642a9820d0b920a5c2c187768b7b0c640ef85e90bce147c5fb82d90b9213940d88353051e099424f827b180e13e42de46138c8a195c350460f8eba1d943a345bd846a07ea2c1c6830d1a19da2b9c9650c1d156e53080a917ea102c204855b161200d4014803317e200e430e87170a45156e01a8029004e00cc01c802b00b2000c18e8b0917e218742a38a3917ee16cc1c58a41146a156c2fe87170e8e1e1c3c5854113aa27c460488630aca1d742b6455b97e218742a38a3917ee16cc1c58a41146a2fd418c855b0e2e1d1c3c3878b0a822fec258835305b22c8c2b9455b86322fc430e84db0a8e28e45fb85b30716290451a8bfb0e2e1d1c3c3878b0ad6180c2ad85bd0d1e160a2dec54117ea15b460489ed13b20b644508353062a12bc10687768b071a1423b455b8d061a3423b44d381522fd4014803317e200d430e8027007200dc02c800300560c7438984d314c2102c204855b1612148a2adcb0910b62fc4312861706321c4c30e87470f0e1e2c2c185c70426170c358855b0c2615022adc9d9131e16f2269c0a917ea00a40198bf1006a1874013803900b2000c015831d081a10242a384d30c4a28d4520899308ee1abc3558b090ab5185e0ef81e90d45184e1978ba717a22cdc41445838c3a1c4c3a38787190a28d452085b317ee0e2c2ad457da0d20cac835455b90b61c4c5fa85230e8e0c643c585410ab62fec258835305b227644f68b23181115ce30d8c088ab715042ad8c0913da276445085bc8ab72ebc5eb40a9805200cc5f880350c3a00dc01c802b01522fc4001855b17e22c2438985230e8e1e1c3c585ad14c2216c31286170632228c30c8b290b0628d452085b30a8230244c9861a8ab72c242d6855b0f0a15f42e48b25052e0a743bc455b8ae62c9453085ad0ab502a60198bf1005202a4309884b0c2a145a309c03500662fc401c80030c7e0a6414b829d0b8217f45928b0914c216b4309855a8c7f00a405485c88c3b20dc42586150a2d15ce53081df0ae6039c2e4461b93da276230cc5ad14c2216c312855b0c2f077c0f486a88c2b313c13246138f0a15f43bc455b8632129c45188cb129502a601a803317e200e4001802b106e1c4c530855b09a6216c3128a351472290423b8bf70d5e1aac1c58b090a461d1c18c878b114615044ec89ed181200245d780a88c230a5c2ac460f8d6229ca306c837052e145a2a8c8370aa1181618c888d1371135e05385e90bc2135c446860506320c543c287110e91181605385e90c09182e5ac8ca316bd18162f084d7111a0c5436f83188bf70f6c63283d68be73ddc7c545f18e2e2c9446585768bdf3fac1948fec8bcb2c9457b45cba116174a2dec8370c4a2edc3908567105103864c4899307ad006601a803700662fc401c8003063a006453085cb14c2182407085bb049a14cc5dc85d48b77))) (q (q (ReplayFast.packedGroup 6 0x114e2298bfa88a311445fd4145864e0512260c32b09811b7619086dc8563001c158434f869e2fd23f8caa917f11fbe5558bf88fdb2ab45fc47eb865e2f421abc35717e90d361a68bf48fd300245eb47e795462fe22ebc31f0bad1f96004854e8fc71c5c58487488fc31e2c5868748883332bc48d43cf97f22c445b782e286b310641e78db51b6e36b46d5833106b20f3c6da8dab0d6636b21accbf101e236646ce8d891ae20d621e7c3cf0fc21f8c1e78d7106b2362c6b983cb0dfe0dd41e0833f0e1e0ecc6818c1f1a091f8e1e78d851b1235c41ac47e19b0636246b883588fbf06c43edc29904dd19167d186451f491f4e1fc8a2107b5171e5f885950b8d1e36719878d1c69145628a8bf88a4f0024293854e8fa327dc4fd8c088f9f2bcc6588aea8e1f1c3c68b47038e06421239ec70321050f3e1e78da286eb0dd46a146ff8dfe354a17fc2fb05fe0bcc39e8aea8f9b2fdc4498a3b13611f2e0dd86f28f8b417c83084b117f51ee65fb83f90f6f224c4dc43639ea60d8c7aa46f3863e0e2437947b19d0a1fec74347a39f4627947d247a188ae0fbc1ef479f90b616843c047839d820a7475f47799d263a547428e871cf2314c73847719ea625547aa4467825a114a024c46700911dbe24984ea8ecb2c0c36647638a5e09ba3afc3dd18b60f5a3abcbf505e6102c3394743964a156c575473d964a2fd239dc9e113ba302239ccbf101aa30740684737845e08a21f0c3e5080a0f82398c4ab029a121a2c0c8d90b1a245a227c71d0e460c520eac27d04c9074e0ea81d306251036205840d07ff181c34e43c782aa09921dfc185031a24521b9c3bf13ca2fda1a9c35317e90d26398873306290d1e2278bfa868b0c742c043438e5a1c9c18a43379ea60dcc7aa400b86861cdc19b8347069637841a4800b1ae20f1c6bc83ff06623632005c3ff06620d146c88da5001636fa39bc33d1c150d0e70f8e1d0e6e0d0c706473786963774211843908370cf4704434b88361cdc1e78da506960d146c947379b760f3c6d08d991b7236b46198daa879f0d2c6c78d7106b30ce46ba434b86720f1c6bd4339879e1cdc39c834b06b21c3c19c473986ea351239bc6ff1aa91c3e68a85af1a251c3676680071d9d1c2e78580051e191c2678c87091e320c2c78d470997ea233c78d47079fba29847ef470597f2415458a90568e072fe48408b6f20fd0fee850832f21450dde854800921550d161e38d7f06ee1bfc1a28d5c878f0fec3818375078d1c0e37f8d5886eb34fc1ba8bf101263502380c7011dfe3bf416c8bfa8e032fd477e88a91dfd1bfe6a786091aa11b2e6d58dad0d961b1c18c46fd9e9a3d847b18f531eaa3d1c6318f3c8de7022403e46db8b2a28ac05346d9912226e236bc58f0e991b565fc82b7055e2a8a369ca3714623022368c2c906311b0e4ab86c28d9f2e945838aec8d9b2bcc6598aec8d87256c18c46bd94ea1aee5818af08d37188c2c485808d3326142f085d68d2f198434ac6210c460c52347c8cb0d1b2c04578468b97ee17a431189b305160c52344c8e111ce0f62343d03308b640d2342c77b047e07ce0c7831883cf079c0f9869e8d0726bc5fb423f8eee08fc3bd4681824a0b8233ecaed19362bd233dcb6f17f119e642d869c8ce72fd4224831700aa0d52335ca7714f20c52330c6a103c6197635683188caf102c1ed4653836606d418945d58a660f6a2e9c489091a301a2cfc67b17e115fe61581fe8ae308c408b8200808711c418b804301ad15be0e381650a660a64131456989f208d40fe455f836a01f2089c2310366044c100455b91be239418a45138916123c603450b97ea29841ab44fd92ce25c418c43d197ee224c510897f16d60f121e4cbf7136a32a44db41e38d42078c34e43c593622fda171caa517f10b861188228810308841138081049b08cc18b414381220332081c9f913fa0c62054c7951811014e58088d315d900e62f08674806f1e843cf8c088057265c285402791a20c5200cc0a900b200ac013801909ee0d545fd40358c4e286200ccb09003100ce3bf8c7f0ef90066054852f00a638cc01a8e0d005237fc0278dab07fe0d246b880271a260ce41ac834b02860f241bb8d7d0066360c6c88bf106ea35146ad83fb1af236346d28db9083637841a383371c16387401c8d050766345c19f83c11a86355c1e78d751b12368c6da84191bbe108c21c8e091c3238c472280191a9e354c1e58d731b0e367c6d884111bb6108421b8e071c2a38bc7208e5b0152040c02c802b063a298412688411086212472e84f71cda2fd42998717177219441e883c5079a102c2028fb91b322fec80f8d9b1b5e100c6eb841f086638147088e2b1c7a395c7348e83006e1e142ad8749062a154c11d86210c0616ec2b788650d461ac414b877f164e2c741a985410a2500de2f7857d1f1e3da47e680a91772426401b80350e2e1944823803317e220dc27b8f3f1092428c4258eaf108639744208ecf1d363f7c83990a90abe3c9c02c8f5300a638cc00f8f0b0072000c0158f1900520c7430685170362167c710829d1c9238947608e531c7239947278e7f1cc23a6473d8eab1d2a3af47538ecb1d763b64764837f1dae110c77d82e30e2e21042b8864d0cc2180c350837b15e62c743ae82e10e910b8e2b486070bfa180c7388319062a0dec73a85c30b9a) (ReplayFast.packedGroup 6 0x24fe40a87f905661a1249ec71f0e360c5249dc58d068924de01d8142926b0a74304869c825304a408849318e562c94575492f97e217a43558498925b2fe43f687ef111e1bbc18c42bd8fde0af4171492b9112206a493c7211051249613c81b104dd248e5b68b56812f025c5f8491189ea24445ab416385f6058a0a1cbf1050e050a0a5c03b02961fca0cfc42f085a0c4a0cec19d033e0c5a489c29704fa0524137491196de2fe23b2c7210ec924365b58a7516ad058e01e81630fe5241e31985d68803100451d8bf692030c3c188831291f729f453f831491ef29f4478c8a51035070e0e1811503f123be5fb8a2107891bfe81b86fe91db403c8144881a01e408a21ecfff1fa610f243acfa91f7921ce2b98f9890e33dfc7cc486f9efe3e4a436cf591edd21ae1e08f4290d33cb47a1470d9e5a3d22384c70d0e11219e7458e9e90cb3a2c752485d883a39d23c1ce611ce91c2e7308e7a867b0cf47274031806238aa382ce111c551c0e0188e248e03384471245f58b7221d47d545b98ae621cc7ca45738ae621c47c04573887621bc7b8443b883e1e0c7ad441f87821c2c7a243c18ae60f0420f843b1de115ce3808f2e878315ac1e0886d1d6d15ae2aa886b1d41155629d88691d1914ee20e88671ced107620e88651cc510c63c387890ad5107619e885d1ca10cf617b84311c750bde018841d1c4d00c6201833d1c25003e007800d063a016c17b80308a7328d41948572800f2104003855488272984209451f9322177c18f87b50c0616e225ac32114fe1f0428f4447978a17d2168c4b505a1105629d8414823714e408d4339867222021bac3391b3a0dd43828db288070ce420184471b3d15f62be870290f321e4381487d8afa21f2473c87910f9236e8189044918b40bc82248c3a062410a460d02f208522fe803901c917b401c80d48bb9f92110a45ccfa11f6d22de7cf8fb6916b3e847da48b39f3e3ed2458cf771f1922be7a78f64915b3d447b248ab9ea23d9a44fc4371e710dfe755837e913b3ab41bf489b9d063a5a44cce811d2d225e7418e98912b3964736400b8016391a441c00b1c8922066ce84028673220419c8d76910335cc6c54377a1320dda21cd09706ed108e84c909c8837425c84e434b869638ba1d9c34b1c59002e1a5800b1c610d661d98e148697220420d843908460d641a58dde91030ecc70d487f8766385a1bbd09b06ed026e846809a8e0741f4381487da0f61c0a39ed0790e7921ee83b873c8afb414c2be4879a0a215f2387d04f0e1d21de826870e8dff412c37f4707a0921bfa221cfdb088510fe7ec843e8bdf3f5c2f787071fc917be2f78ff290eb3e44439cf7d10e33db4437cf570f073d04385c7011e5510de77c843688673bd421944219de61082384ceef083d1c0621d87090e163bb43808f008e171c2c78747098e123c721bfcebd06fd104675d841087973ae41e5470d9d6a0f0221dc86d08761c3475987831d851c363868ed090db3a74435ce8910d339cc433ce5f10cb393442ece370863388c20ec33d1c1d100e6d88374867b1c1419e8431083a374c6d78402867b0cf470147059b36111e6b98d86867f341419f43fb9a060cfa1bbc44706ee0fec853437786ee42ba223c4470e0a0fec852470586ee42b22bec57d20ce1c1482e457d8afa41c2387c70f20ca1c1482d470f8afa41ba37fc6ff20c61c1482c46ff8afa41b2221c4430e0e3fa2221c5ef1fed10fe21f87071fcd10fe2f78ff4887b10f43838fe2887b17bc7f84437886e10f43808f08887b1c2c78b44378e123c92219c433086e1c0478344378e163c52219c7091e45108621084330e023c12219c70b1e2510863848f20883f107c21087011e0510863858f10883f1c2478f437f86fe107c3c18eca883f1c3476c4411888610443c18ec888231c3476b43cb887e0f2c3c18ec687971c3476a43c1887a0f043c18ec487831c3476943b3876610dc1ac8dd908410ece19e8e0686eb0dd4219841f082237521bac33d1c090cfe1e586ff06ea0f0419f83b30e1d215e53f86e90f661b7234dc44f0ab60c542d4869a815327844ee80a908f1139e46a88db1196139c1eb48538a122fea2afc31f0146157a3dcc3ef0f7121461f78bf716d61ee2197c32f174a2f4203ec31f010a01f2423ca6113fe0f7241dc6cd15e612c45fa46d78f121b5a34cc31f014601f22bfc31f0c421a622b8c231022e15fc2b8456d863a1a6a269c32109a50b8618f855e8247048c1704009801215b201ccbf10c5200e2411c31f0b7113165fd8b8b0989145e41b85168cef09e425b4419857a0b2420c85cc8a9f12a400484090a4a153a23bcbf10cee321423b480984ca3104134453f87e20cbc246851d0a7d187e2f58323101227ec30f40bf864602fa225c44b17f5207e003886c876f0edc5fb481b8002220240ccaa717f10cb61968ba2902b25045fa4813865e14fa068c0d117e119d633a8bf0901b19dc5f8480b8646187a403c9b717ed20164d98bf6858300041604801936a2fda2e2c0030b891ffe1948a728ffb25245fa47fb92862fd23fcc94517e904461908110876b0ed45fb43b987722fda1dec3bd17ed1096194842487770eec5fb47f7863e01f2065c0cb17e1035606a8bf0819b03345f840cf819e2fc2069c0d317e11fce18e803085df0014177444d889a2fea22ac45517f5)) (q (ReplayFast.packedGroup 6 0xd62018c33f0f8a00c21a5c7c5069515ce19f8a570f8a15cc7c9441f8f8a295c19f841e90d70cfc3e28a5710d521763e2833f10b914ee3e2833f0a7516e619f8a570f8a16e221dc33f0f8a295c21d8f6e8e070cfc3e287028ad71f1419f856a97c30cfc3e285551d3d0cf63e2833f06790bde3e2833f05ed100e3e2833f08050cc63e2833f066110763e2833f083a39ea44ac00b112921ce3e28a57067e21ca473c3fb11cd15f61fd857c90fb0fec43e470f87f61c3a43bc3fb10ed22fe59688be917b2cb445e443f949210fa221ca491f96110a5efcb2d200518a659690048a4b18a4316831485531434250840f055214943f24bdd825604425edc2990ced2f664198bc497af05640ae831297ab2fc41f9804e97a72fec5e8c12d04512f3e311872d0e512f360b2816706252f2e2a28e9297932be457f8c08976704ec2d086608daf1b5c2c7878917652f1e2429046978b216c395882881a7034c60d80d09003201465288009787260c4c28314977f02f418b4bb98e9a2ece6488746807b2fc41f9803d01992ebe41d8bfa975714dc5db880885fb0be417e831297471eec5c48b54974317fc4e94b9f84f220225cec14f03a924c65db8930973736b43598daa973314cc1c74b9789ca1bc41004aaf91f60c544458aae964323ec5908314972b057c14b826a9727410480f90269723224418c4b8f90861d125c5d033157a40d25c0c29904d10d7e19f87c505ee1e342de435d86ba0d7c6034b7b949e28625bbc44905aa0d5a5bac09101260f125b9cbf1019e309c06945858b3616141a24b6f811608cc10041cd8f5e073414b826c96cb3cfc5fa8f611ec62d1e1b18f4716773c9c7984b379eba3d7c1b18f2710d12cd604d887b0b962c9a4fccb0913f12cce13c852f10112cc62328bfa965f2c0457a4b2197f22dac441c88b05c5002e3e28883165e38840d08b2100152cbe1d9800a834306847064b2d9ff22a147fd47c59b9e13946e843fb8f8a2fd45929060867f0cfc2cc83fa94933f3c7e68a491653290c5f84b27a13e0dda590c359069525f64be8bf68c0318d430085d695bb054c56e4b1f82aa2c6e2518486927718e42d3893a9633128c2254b1582a62b42028c05100321fca589cf3f1e8d2af655f8abd063103c66d680f11b552c361f783e2960b2fe43778afd91120b8a574c6350c720c52573c78913ef1c5c4fb4add80b62b4256dcbb514ea2d82568c03b0fe506060c0818b0d3d2b3e351817f0d3926a615b89a8925b2fe418c892d111e0b2448f4acd971228ba565c6af0d6230221d6cbf7075a17b41e24ac7990a184a562c3190b461982561cbf5164a16b41a1893e9583129424348238c02208a55ccbf914ce2c044c68a9c95672fc442185950a8d2ab658485569557057c14f85c895532c4437884da954f2c14197481597ea2c942d688148573246415c89168dc30c541a186f50dc12a9616b82c0954700fc3f946b78c0e159235ac6b70d6a302254fc7850df21e024fec4a713fa0c6254ec4a70632223c48f4a9b86d20c5a04fc50909d501fe04f807e942719ec03e8085040e07f20f7c297142507960f281ef0d3d29b65c38a6c95331e1418c4a978f0e1dea1bacb890c0e273a19cc1e903be1a7a198c33906620dd2158c5990b2a033207cc0f905612a5617e82f903752a4e7988f469523210c1d24a8fa0662afc81a404f81a2013c06641a19c66068471a49ad97ea254c4d64a8d8ffe3022545c60306291b861bd86e0868f2fec1a38c5908a52a264f185fd13a92a1e809902694f72cec59c8aec93a327443a44a73883610e2538ce5d1cc9221e5a28b4115d507d6540888682073e8c0818fa483d707d40f5880094df03e418b4a6d96420022535cb0915d929a630981ed0789299e5fc8a7514cb224c5808256910f221c40d4283850609f4584838294c70c241818312838f071c0e48312837706e40dd831288bf2fd43fc8cab08bd17c658485f094bb3dec7c14a579dd215d47754a4d8a1e2fea524cfcd08023f3a51fc893155d28c65fc8a7516021bbc28a46df8dbe1b72517cb5b19822d62516cdad1b5603dc07e8316944f1b7418a46e1862a1b8436e4a1f9f363ec20c7c18f03061e0203fc07f0fed286e09d813703061a12509c15f04c5052e02e814a941f06140be869e9403280423c89d48ffb2fd4253831911461ff2500cc890bfe267a4ffc3ef07b127f6447891a93f71d140c3874a93f3113c57649ad935a2fd24fbc7e313a3323c3a349bda02e40ac81f437386e60c5a4dcc183031a1a7a4dbc335098126d61ee8c5f07b126ce3888715062926c67328e78935b26b46558bf50b4a2c9422f49af9232329448d49ad97ea169459287f893530b2c4eb44e18c0e275426484e10d45267e23c8319114627622efc5df0bad26761f783dc84af0b8c12b87ec9337098c61e82688b0f161c1a249998d4e321c350498d9602224c0c4c9170312247a302cbf708f611e42f5860492fb11e418c888d100d25c635585fd0d45259e5fb889316fe0f124b1c5951622245a4b0c6030bad257624e848692b32fc42f688430ce9255e13a828f04d1251641b894492a32fdc5bf87cc844f089461c822692930c5439283449227072c489494790622516389882882030b7460440ff820203fc60347298b160d12392c7290e4a0c524a1cb1f0f161dea4a0c29704dd) (ReplayFast.packedGroup 6 0x2c7457b4cef8f661ed418a4ced9ea613f47aa4ceb97ea12bc030834c99d3264c5aa4ce796062fe264ccbf1193231e449748bf9d620a34757434b917e0d2c6238e2886970d2c7204c479c6638d46238e20896312c45fd4ce591f6289a671c52b19c30e1c4ff4cdf84ee05543ef46bf8cf62dac1dc46b98d721afc18c421f83b2087c18a41b3836610ac5ee4cdd81220a1c0fbc1f9189207da66dc91114ea2fe266cc29d036209ba66bc3e307ee0fa46034cd5816602dc1dd4cd3819203041dd4cd185a60b02653c83117d120665fc8819194e1fba667c6330c6e0c52666cbf500c2102c1a64ccb94ea159c5b040bf94c20f5a034c317049a023c032c06900da019405f4cc98a66057c1374cc784fa099a30ac29d0b5a1dea133c61504cd33162058a630bf5330e1a18776928306c44a0485990b218943514927976e2164312892699732edc1a48859195f189441449e9964a155a052c9e901490ad63c286ed0e950a2e1458bf717fe2dac15a88ef078932b65298a6107b532a604881f89943224443c4a018dae28022b6c1270ad9327e2ad8c1a993b0fc46034c9b84f209924b1c88912c52f0e5e1813299332fc42f486ab0b3d325e52d86b6992307fc615cc2b0401323e04783168adb113c2b64c899d0a091c74343bd97ee0eec61583bc98a723a4475856091372dac4b748979136225c7428e871cfa314c7384c7197f22db41714c67944225fc50c4c3391d62bb20f4c80d03d219d260ac27905cf06f4137410185ce04024b7cb5719422d7a314c6330c6e0dea221cf531eaa25ba210c4430c510f2e1e5842087670ecc72048bf8696390a314c629117d10de3149018886710cc52b84371e752cae2198f36909710cc79a443f9f8e10fa258c4b116562fd2146c28d10962fc2557cb6b155d304e3358c66826704cc6194ac782662b1a590cb2117f12f663128bd897cb14cc13c815f12810026591800897a714dc5f2493b971229345e947158e2a24ea5d9c139176507d646981f4922714bc48948f7931e23da483c7ad0bc6241a233cbfb0a12119a259cbf107de12ca182c30518e12f3e46c8bce932b169c60948d1932a2342536d033206a1a1c60a4129885604a2400c80117ed296652c8a6c875f024c1d7470590fe1c12642c7b50f66320e47588e9062932064498b01122d31fe5308a4f07b931f65c48b5a98ef10a4215831298eb1ebc5ab4c73936a2fd2638c42915492a0e7e2843e897f2a0c25f4c6d8b5a1dda635c27b04e2301a633c31506861bec3d28c5698cb2c242ca891698c729d45b58b5e98c325dc5b88c5d8f522b3262dc9771712275262cc58917d1315e37486dc979f169c5e74ac397ea20544528ac298ab1e243be4469853211a25becb7d0fd5314614e899a8dbf1bd436f4c4f84f207f2467cbf9119e2fa4391866a989b233c5fc4c4b88160f8a5efc315053a0a6414b85a7068608fc34b48bd84ee07f245dc89312c50dc645d88bc86db0db41b88c0687870f0c3d18bf680cb019403381fc859b15d41664b27a01223b4820887d01362c9c2e5887b0e1e40f480f8880956b3eb42f7cbdf1f8217ba039cab5206901b6036807303f901a6034806f03f92a66011801b0532020224ccbf1093231e42cf49ab8f122a624d3c9a713560b8a61cc25d06310f0e7d183c31f4930de0118021145a2e6c5f84b93a012404c81688db11ce026c59385cb10f62e4c43b4b7996f21faa1b8cf5306e23d52619c66b1116206a1b6cf551ea60db4618cbf50ee125567a98c631ea90dc64aa837117e921d643a843c804f235c01347f98b5a1fe2617ca550d3930b652a8a25143130a61f58bf6984f053c0a9831281a7034c5f84c2586862baa467c6f116060b8a185c30b17ea233a610c59510961d125c7c0c5062d01ae0fc806b03fd2d9673c8e8e937b16545c740f197e23614078486390ee18a44de46fd8dfa2d92004c86300110936118824c88a70e1c27a84ea8173112c05c8452926f2fc41f7893717e11dfe5fc86ed05c51be63c286f90efd262e58e8b230e75261e4c3898b06290bc616282f11549307e0d88568983b1fcc1894c1b8b56306638a8c178b120d1260ac461180d304e38a856c85b30b645fd4c118c52405a607c09107a123be2f4831888c7118c5fd415b8122024c477412982b604a2606c4e50fcd302e3dd8c0597122d82600c5e111160c52194c3291811025e6008bf88127024c04b4c03957a000c18b4c01903232443f6424f849e1df25ffcbf711162dac30948d194fa23425fec229185a0892495c115050e07e2468c8d112552fce474856695fb2c2457b48a7914e1152156cbf9062a23ec57e41db82e20ab40ed4bef97ea3d743b84bed87de0e2c4da4189923e062415f8318952f033403480ce835f215454b41ab9c6638d40d581af062d1976355865c811b07e404681fc97d716b43504be98de22c0c3a248a990b6251a16cc8a905b22fd2078c331080603c46cc4be788ae27fa5f2c52f12192f8e5fc8889079d2cb627a83b6958f23ec4954a49946a290460443ad97ee2dc41d6487997ee2b1c40243fb87f621e245dca49117510f65968a4908791bfe1fd86fe8e0f0fec38345ef949217ba43fc7c510fd1c2652b870887831f1452b833f07823d22210ca57084115563e2833f0aaa3a92219ca570865227e52b889e87671f141d943598f8a)))) (q (q (q (ReplayFast.packedGroup 6 0x2d826e1cea30795340e1448d028ad715ac3844dc18b2224626dfc89316d629a26ded0331ad640d2537c7850dda1d22079c0f314dd1f7e13c87de92a3288446a8a1883db0fcc5808b7f12a21ee42f18d3503d936ee18a89078c06241a435c86b083e21b467dc3631e4d062e5fa818b0b5a296c67d4db990d221b26dbc9e3100131d65b88c749b6b235457b40ab84c602ac1324db3837e0a641314db197ea16b46458a5b1b6218845614db18bfa1a7a6d7c0a1062d36a614c82629b4f163c35684768d371a6c18a4afd91962bf2493c7bb124d1a6e18e869a8dbb1ef437d86dc9b4b2b2c23b4da38b2a2c242914da18e2e2c0c15a499f94b6267a64fca6114a60f5a148c11f193d09ae148827104d5367e32e84769b3b224c3414ba193c62e826cdc6e70d35365e3c4858f0e8d361e7108d869b2b06fc3dd827704c9101e20383e707b5364e5218a2507b1364639386fb1345361e3818d869b1f11e42f483c8868b16ac1a24d8d948628941ed4d8b851e09ba478c88b11e12cd63878b3492cf17b44b3418b83162fd25cac1b11729362658088cb15ed361e3c685bc966f3cfc5fa8f331e8e2cda5bdc97316f52b1609d8ac4904717844114d8191260f126bfcca111dd1e662d083188f271e4c3cc8318849f0964127487b97ea21ec10b8a709ae304540d94d51949a14245af443b90b610ea123ce85048e3a1a643c65d17661684353cc870d4d30b66418bcb94a6286243dcbf514b616b434e81cf0317156c43d4111822a04420bfc17f03161dea593c1250289295e56f8ae516ad22fe5da88e1185921ee5fa85ad14b6078c561427384e60a3c13547c590d621b205fca4f017d17d643d85ca887b09cc136438b9aa22c9a19fc38b1ae22f2c45f843d14ae0cfc3e285f51f792e4e6a88b9286bf2f2c6b8835e90db0e2c43643c1979635c445f83c08aab35c45e5855491630e2c45845f3871617ca018cd71006115ce1c58d71179622fc2b9486b9ae22f2c435485d9ae22f2c42e453b9ae22f2c29d45b987162f2c6b888bf0b711c0e6b887028ad735c45e5856a97c335c45e58be0867b35c45e5833c85ef35c417b43319ae20cc22decbcb0b7910765e58d71083922565e5889480172f2c0058e591cdd21ce1c58bcb1ae222fc439409b9aa2026a2e5cd510b9535f61c58f729af72f2c72a4d799796394a6bbc38b1ee917963958b01176e29d446585e49aeb296c56149679472259a5bdc8e116f535ce253845e9adf0c842494d6d88160f5a007c03f001d205652d881496f728945e0863116f510ee3128a5b12e22b1220fcbcb071635c420f886d1aa610ea59acd5110fa2cd26b5c46306462af249ac12504621a0449a8224845b083c11682e29ad335946854d6796061c845764d6596d602445fb4d6388c611326b0c97f1219357e3748c709abb16b40f1893e8b3716b4592877a8b0f166c2c3486590ca0f2a3bbc12f0eed067e0cf84ea9ab72c0c5784d59960229d45764d5794aa2faa5c7c07100c62e3a6aac5930631027604e820091af224c46b4d539e7a255479f4d5197f6421c287908887173da41c58f6912f63daa1c5cbf707163daa3bcce7f0ef1092e1df818d19622472123c24b048e0c5a5e5ce49037e392a0eece711cfa2f2a0d3c1dd034e20126a7c3f307b134868138fad1a41353629b852f16bd218e7d8886291c7304481548dd91ba238c18a4d4b8ae2352260dc8670e1118be31788e3183535261268317011e080211ece85047a3a1a5b2ce5d0a8a39945b24d478532266a6a2c28716dd350e29981ee9a83102c1ed4d3f88160f7a4c3c315130e206a69ec39507ad30a64c9898912ee30a41ef44039ae236645cd82f68457093411540f19ae2100c0784d3b9cce39e4682494b8b5a296c4a54d3990963d2a69bcbf7147217b434148639506218a69ac8d311b20c52699cbf916021fb2698c7ab0f5a0c52121c44904860d72201cb9b080534be5fb83db07ae28ec4c9861291af2fdc51086128e2b235c38a4d2d812602444024cb588f227044e38ace95e32bcc65a8af098032fdc43c8c010791205e14e88170b9134ae2978c9a9a5313941714d27880a0fa41ed4d2584ee06f41e34c9d87ce3272691c3cb1d1e3a8a690c5ef202512de13b84b69a3f06c41364d1d97ee17b468e43cb917e0f2a384c8bf0e11104645f8410913b22fc44e437f917e0dfa20fc8bf083d21ae45f886a887722fc21d4d1d97ee2dc41e24d1b96c62b2a616c627185934663138a2b1431345e33d8b5e9a2b285c1ec4d13852e098a688c4f1102530965928c24980b26246024d0f84ee250237ecf4d0df934363128833105129c609a81310b5a330a4d1ca7918ad268674987790f6229c20f6c1ed134626840c44d0b8cf62db40fc446388c62cc418b4c558b4a3152684c8a313be160a683c5ad10b608fa682c5451d1d300e5988c02987327ec61c874a9a0713cc40949a5934a268c3f34a9b9ea63d5419b8a9a933f2a244cf4d01905a20e46044cff8b4a1e243bd48ef91de2fda67ecbbb0f5e22a2601c4631805020e04184548ceb07fc0fd828d012619d267dc6030d3923be477847a99432fdc4ef8ca096332c645fd4cf9824204c438886e70df6339267bca7f09a52a660508a9899eb08d41178c0699e704bc6724cf1846204945fe4baf89462eba611cbf506ae308c1a94afb95f6) (ReplayFast.packedGroup 6 0x1ce03990329cf7071403e408b8116035273bc6ed0cb9068e20483da8303283c0c08748817702cc05d835280cb022c0324145834605122c2c585062939d6171860f078939ce05e824c9cdf1424096822097a314245e8473189221cc2736c7050f1a376a0b1c163084e2fea731c40b07ad39865fc813d02821bb461c87e682c7058c1c383951cc1058e3d28bf10a56189441b857513062fe45b58b0314ea1dfc0b14e6199ce1e945f888370aea18944c18bf916d629d472fc8790efe11e2711c595161234d448b4163836e15d44bb847910f20ec404f8bfa80bb01740b149698b2625a44904c5796fe1ba462b85ed106604bc237822888233a3c2084aeb9096388a37bc6f70dc63392412c825104e2baa72dcbf10b221ab44064e598d66035a69bc06d062d2d465a88b4d15d532de65b8d369caf3d844584b2f91962cba3d8cc1b0f6211ca72ac893122d394e44989209ca32fd479e87711b71393e1f983d886472a6c1918cec9bc314bc13b8de09957229440a4c878c0e2752446c88d11dd2bd6643831894a32fd479f83631bd11a3669a868c8f2f11e43cb873a90c3298462d47e994a22e3443087e8954b0c0c552488d911a21e2396caf50aee1cb41bd4c2f84ee06ec13243778b5a30ba04dc09b06ed274e4ea8cab13a525465e0863b12a139360db84529beb2dfc6db43cb90ca37d41e54db78bd636da725c1e706722002724ca690312184a2eec9e30bba2002723c139190d10fe7d6843e9c8b0a5c68f4e4382aa331a720cb2b1e9538fe7d7843e9bef37dc6764e3d97ea129c3fe85a508bd289e0aa8cf88e4b1c945134e3b8bd2278c4dd4d7182a235c22cfc27703f110e679f8bf51e6635dc7a38f2706c6375a1dfcbf10b220efc2cf441b883610e271cca6107ad38de2f083c49c63341c21d4e2f84ba1f9a3c8cdad0d7236aa3c7c78f0f223022716ccab17411e9e3d387f69c570bcc6254e2791420c62478ca7711e1389619887009c473d2c703cf6119f937e67c7886e9be70e1c1f583d89bcb0e441c98dee9b7f13d404881fc9b67306c3864c978b5a217c64b4da7829e381a6c8d009110136067938d769af73974732870b1bc935e67ce8fb096272c4c6eb4d778e1a375c6be87711e7e21a2239ce5d0a76151460d41d183a211ca121c9e313ad0906121824106b90286011808181420202239c2a508e534be04983c89a5704f409b88ee98a740cc601903495b72e2456d4b93886e2e4a602cbb518a630125e1c5a10ef52a961c88aa48133289404c4127824e04d45e14927906e249a67cc1bd1a55227609a87bd19f110ce44e843286ff0dfc219489f913a227a211c37f113d026e04d84228837026c20d48b19aee22c268acd771f1133f66bb8f8687670ecc6bd434b869635ea208cea90821337e71f8d78999717ec6974be59bf22fc2155cbb719950a2e155828a8dc333bc3704ac79b022fda4c1cda717e122fe4bf88be93031ebc6d949759b7e2fda478c97511e10a460908290902b20545fa49678a6e345242ec53319bd15b631d8cfc823f047c2b64133824e04ca30ac2970c291f1e0938ac68f4b06c45f24601837e1f1a28cc9810c01125e24b85188e231e946c846df92ce2fda125c1850495087e38886de83eb260c0fa411989ca04620b6c16d043d003e0a9800e8e13217438448639f36218a34cc0850d3128b66d68dab1be628b270fc4e5196138761c383ef1369331670e8cc496f325a43ff486d90d221b47c2455f8112157a51eca3d16f1343e0a48d0e97c32f8438443f5836e078411440678442019c114409987ea02646c64dff9d1e219269dcdff1a75387605186f29c3709340fd4e199f1e3e5a643c13b190d385e002824c9c2b0e1c1cf4555946630221e5c55507951d8e0e582990ec532c65fc8b0111260b8a48ec91d1962245268fc2771a3d384e7c28f8f1f2d38461f784571369254652989509c1f17f440546a78362351a330c65d0d4e1982705c30b17cd38262de870a8caf0bcc32b4e0782a6124a433c2990396266a42ec85d0a8a219a01acbb511aa294c01a4c2d944a189c6164e058d2a380e30185ce9afb3d7c6be4e01984e1f6a31ec63d190537fe6fa8e8e9bfb0fac1ef4bdd8626071c5ee4dfb85fa2a8a6fcc65d0d2a167a39ed01310ee409c2be903b01361cf2538c85f14e12cbe53a8b2e91d323ac4748c1298eb2edc63a4df7864e2a6a6fac7b11ce12fbe5f787089be7001435c4df18d9621aa6f7cc2704c937b64708cbc9bd710dc8154bef92d6219a4aacd7d12aa2fba6f4cf471bad379e14c84b69bcb15147474de3976e12c453a872b0f9d29c637d8a709bc306f41324add86122b726efc297096d1cde1bd83430f9d0a5614a87369bbb3a9c2084d03a066118c81a45198a320fc4681493599e224d26edce3d1af132f65778cbd15d53766335834315e5226e53a889a8c03178c3004dd79eba35f26eac7010b7931260e081c506251e9e10382008c031e9c3004c3586b60bba111cc49044507ee0fd8c3503f9374e2de8e669ba317a44054a7390b631b24b5c5bd0f05110e7a98f55088625ac604473d94e61c1e38385cb8e7a172a6e7cbc915e537367998f468eef1ddc1124dcb8f06306a6e4cf971b8f3d746be8f8286d33d4c1b48f54966f2cdc6be4d8196d636023c9c8931a6506ae7198e3503560c8c3c94dc596d6)) (q (ReplayFast.packedGroup 6 0xf0c1b9465b8cba0c642fe86a48c33169c31b8678882b14cc4ff438f9312411c4bb8bf713262e62026c30717e9012e02582770099036e5f883151a6a1a542c582b90cba2032026cbf901b626444c78349208e264c4bb8bf713122e642998b010096013475689cb139217945fa8bed102626d45f8856310b20fe465c8bcf0b421aac32d86f70c31036e823804b02aa14cc133404d8a6605546ca404b92ee2fdc4c48eaf17e2264c823853317da27fc188830f09060e3c4ce83ef009625dc5fb89891d5e2fc44c990470a6627fc188830f0906036c4ce404b896609e404881bb01b20ac4066804f04de012c083804d082a104a06dcbf1096609e40dd80db04dd2dce2cc8b729d5f26444c78bf9113a3aba5f4c84317d13abe5e78314855f0abc159891a902714cc75746f79322263c37b85528a3b14744094483a08e120c5e389fe9d5f0c1c6b64d7397ea2c946b94ead9d5a154c44e8bf898f731ec48d4eada08e3ab4185830710293ab6823897717ee264c4c4853313fe2fc45e7495192e6254214ac1b7052934fe1f78d3e807b00f41894eab94ea359a754c8370e261b5a753c71305692e8e5fc86f116da0af2091c123197e2e8a752c6f116da1fba5c9c2d912660d323bfd0731725146e3bf851b0fd9023e04781fa94d71c845354ea38cf613d45ae4ea1836209dc2b844fd826e04e427e4e9f960219f26eace211c1a1e346ea40838106112a654c27909ea06f46544cd1837a13d404640378b1e1d243a28849006d15ce4f589f318110cfe2b98875067e293e3d18f7a85870b0c66846ff91021bfa0c4cbf714422fe45b58b1111ae25d40c4453d949e14f274ecfaf0bdd3a665fa8cf11d2f0c5c22482d518450d961b28cf49d2b024c046459f89ca167a747c28719513a363788c708fef028c3fb4e7f8c8a21d211cca9b04720db24d0ce6503ba39fc4d04d5b8e32356a745c30b11aa17ea593c317049a2c9a741c1210ded1e4e3c98bf89a770c2c6ac441d81e221fc7148ddb1cce107469d85bc9d031654588874e9cc70fbc6254e5196062bb26e5ca391c7536466b889009af728ec1f78e48879714ec1e54be19ce22f824edca5b0bfa276a646cf271ca117e62fc85d68e9b1c4c0eb874c96532a1465843f987f22ca21c6c00d071a02243fb4c8794a6321a3ddc7bb16a900d651589890069071e0e38d12989320f45b38aa6970309e40d88b809797397473885450ae5219672e8e710a8a372a1c5d015071516f6078887f1c52376c38085bd1af6397429d854510c92e9e2488b1e9617006c00e801f0ead2b2e530840b12e129365e687de946f0b6422541339a6a04cc18a493b8e1e364481e49398b262ee202ec30700b915265888e548a472dac2914027804e346229fc85b1289149e2ca87468a4723ec5ab450792e62f2a262c4090a0e149a05ac351016a0d3223bc8cb0a910d6e16c89390699066e2498e6281832d5c5af81bf127501763d28bf900ba2dac5db819b150a25dc5af8b8717060d6c31288370252165423b8acb1616260c5fc8b6b17e216544498477012e030474144ab89f614fa0cdc72100ba12ac5db835b0f4a25dc2628a37170e2e0c5fc8bfb05aa18940d8812d106e04a44868a4d052e1f043e1888b112224ec18a8233049a162402b8477174e066c5658b0b0a4528de6318bf8898b01745fc8bb712ee12ac2628c62922f197424c47318146088224ac56716ad0d6e3d28bf0848317cc459405d8a560172094cb0f147901765fc891700ba2fc40db8bfb084e1c844bb850916d62c0c3988453194232342ca405f86b60d84120405d80ba109c5fd405d922e2fe4449805d00be2fec5528c49146e125409484e516d62da224ac52b0929138656784e0922f2fe43d28bf1106e189453a891686d70b54226419d849a0dac67a419b829a06740cd4a3792e6254221cc839146d0da641886f10e9509061228240866f375c21c8369066e091c60d4e5f9a56365c15a8318922f2fe444989169ba32dc4302418991262dac72a81890b1a23ec3bf474d9a021d326cfc9e11d0122ee51c88ba995f36846bf4495860e017424a4c8d97e2189441b8523174d31f616a8316974f2fc441b8d9e96872c443788514922f2fc45d3859508ed01961268065062d0e9e3528c8d0d3d0a9e51c8595014d069641b8cae82c72fe458886e714fe1452091c7bb18f903065588aca8167057c299848680bf058c5db8bf917f604b45b587a517e220dc48b89770aea12ac3128983052e0a9c5268a8517462d5c6a881bf052a048c1148233046a1124059824d00ae057c664819b160609ec0d2805f1cbe301c64e83a7080a1092059c0c1016529365f882970c4a20dc4c18bf917f604b45b58977121a06fc3dd8e8b149a2d0c49d83470442025c11b8609157a278c3558dd09d1725dc6318bf896d32fe45818a7505c528de51b8b689d13118422d8c069c4718ec5298e229d03277423c85931d0102ce059844c9c47009c6334dc98bde37247d649178aea1e945f8816312ee28e45fc8b6b0b2a2c2448b88370072295c3e08e229d0728e44bb8bf90a2a2dac3768e3b06312e9e2ca8a3917f22dac58880970efe2454164865c8b8715042e1861a96d32e9c5b487ea850b301c67a828503f9153e2328322854f1434153854e9b7708e41ae424988d636ea122c249048a0c5a740c0370e8d) (ReplayFast.packedGroup 6 0x20ae4158d1a99d72fd416b8cea81fb221418c40cb81fa032a52ec7a314b934962f48d249aef07f4100867b1c3d355669a85ba9a9f1ac452586a299271fb464987f09a771bc43a749bd8ae63e92485c7210349135651c84d492132c4437889bc8e8b242c484874492c326444b04d2b8b2a1d12692c6ab13c6383a2c5c58b1901346e42783989a1f2c443f3450b85aa142a686c85b0c760dda12cc25504b21f520f1c1e30d42063418c4ce591aa3562668c4631a6532ee2968d249847008c0128bf505ea112416a84a31845173620e8bfa83e7097448a85cd03e531ee5b686f114ea32c2637c3ef056131a60dd8c9a98af16342a44aa98b2a2aa2262c13b026e26ac3a3859289530a6c25484c493a335544e84c4992ee2fb45fb4b33837a2cca0d1c2f3034514f629e8bf4988b054c6634b9394ea2e4a616cb2519fd274638b89ab13a12d96322800306e5209e31b863b16ca20844138c2d0c662f1c5fc4c2d8c4a2fc413e853316ca2fec410882702aa24dc4928d710362115c5f38bf90c66240447d8a130fd52d965fd852d039614245b24bdf812233425ecc9770a452f1e47d8b9396da1faa059c2fb01652dde17d8d4e96cb109c2294b1796222c5a5abc97f0a452d2e5108e54967b2fe43788b0305792016402887901260332594c6090c0e08924e5cb77062d088e5fc80930122359469689cb0a3508861118220962f3a345fc4b0f84f206ec1364afd8bde37e47d7491f8a560c1c48f4adb9702310c5ed45ff8bfe278c5c489771c5a316a552cb89151923c646f88f0951b25dc53a8dc494d728e42ca8b111ca50b9e13b82e693cf2edc1bd8a6a923f0e1c731491798f6247a2fbcbf1144a178448b45db8bb617dc2eb48cd836209e45b7450f8a1e2fea394c8cd0e51272e5fb8137027a11e44bb880492a704fc09e87909293189c52985ce920f109c5fd48db862a169c4a443b3876638cc1a583591c1a311471a41698e3205a23d3c7ab18ad16f61f98d7a83db07b45fb41c983921e9a1e5c3cb0b7922365fb8a39111919e64b98c2c883b109c33c433d867a107219bc33717e9235e6348de4917b262456d44298f5e10a242cc83710b10e367528bf8838b07141c648b9860e34ea432ca41189114fe312853e8bbb17745fb48479b6e2fda409cdf517ed202e6378d248ff304fc69547ef91ae2fda3f5cb5d19762d5a34cc30b172510e658b843886b729841ad414b8612052a094c849025106d60da86988fc310b4552475792f2241a3a9c3f9108d0dce1b98fa28dfb1fe45fa44679652119a35dc7170d7517e62cc80cc8b7729d474f404586ae01141a6459f8bb217e2040ccf1161602043ab44ab84f612aa172cb0f16ce0b92267c6ab0931120e193864488ef2d9c68d44438dda0de21d5c4b115e50e3e44983ce8717139408a84da85cb21243f541df8d56077c35242b997ee02441db83b9011a02f40324281851a20dc13440e1964a2bf2025c98f13220d0c4c4897717ee264c8238bf900962edc2f28bf5060e10545f8885b179e159c0d2404b97f206c44bb8bf7132226244c9898f09062fc402586e7179e0c52025c9891f7240244bb8f7b071e3c9c025859f0a8a39c41d58e0d06b20d2c72e8e691cfa3a4c74d8ddd1096264c5fb81b10906360c0788e6d16ca370c79886fd19fa002c44c889f1e9a22ac2f990470a6607bc6ea88651aee3e0c7ce88b906e2388415c898f13220d0c5fc8b0917e216545378a750f1a32ec6108379099e1f8413482670f120a044248299178e19146cc85b301c23ec45cd841f14c22a0c438800918223eb42f79013205a236c172878d16123c9c59e8b6320e611dc1c58f3f088621d2172c2e30fde0af432e89ab0bfa02942dd857b10162bdc17288f31519110e22185b88a73279c525853885732fe44c9898912ee2fdc0d8848317e2411c29983ab1612263c4c8834305720c1c188848517ea1bd413342b9a08e06c44c4853303de2b5c5728b4b071e0eac4c9897717ee120c5f885951612263c4c883430b66038415c891914c2204c1468269053a0a643428bdf0dce33dc3a9837890270d0c5848bf10b2a29bc26786e701b51bd66cd8c208907411c29984831935167e1d58b09131e26441a1898912ee2fdc65d8993208e2fe453a8b6d0de231344de857517e20fbc241859f176e1ebc4a9459f8a6609e41334429976e2f621d5c989208e272c5fa830712ee2fdc4c98d0f208e14cc0aa827704ce264c4c4897717ee411c4e58bf5060e263c4098bcf0a660f844c8837b0aa60d0c65d8bb710b618942b38d0d1d4603841ec8a6108122b2c5d98bfb04ee14cc0d8815504de0a3c750856706420c1c5fc859f08520c1458d83ab0ad2144a2cfc59f01120c4c0288069000a2e5418c459f83620c8445e859f040e339417086f506260c640288e169a1f10545f84cb989ca1ba40ff4b958dea1b8c39248139312411c4e58bf51326204a4e5c9cb10ba411a59ad03b20e62cd24e5d0470b5a296c65c8b95139615942b1829d02aa347a5caccb914b616b44658b25172a263c4c88343208e252c4a68e3102aa1a1414e8d1e8d0b15942fe86849973411c5f889c90bca2fe2228cbfb08aa30ec2284b95a08e14cc68749c98a66390a4a9cbf701220edc5fc8a751d4515e658485950af121661468b948def254c2e246798a56142472643739f4a))) (q (q (ReplayFast.packedGroup 6 0x1e5e0a48e448f1f2fec2518450848717f4121436f962228fa15fc9e10f1e1e5a15dc2bb057e246a0cec19d06de09321b2cddd0e6906761b2819c8fa31f444d549ed93960772196c32d13e227b418c4e2d8a1206dc6554aa990862aa2711c70112d50cc61988ddb19be311c7124e1f9282361a36fc6df17ed32de2c6866a8dbf224c5bf8cb70dbd1df644a877c86ff1c2c4e5889703ba0dfa018c941006133f67b18cfc9a2b3d8c68a48b19ec622c2595cf611a2922ae59588aa9b872cac7a6484b909622aa68dce911b850ece1d98e6899ff0ecc735400b8766002a1a5c34b1cd1272e1a58e6a8e170d2c005435f86be1c2a3c1c35f0f051c161af8e6681e303c4382487f81e221fa198c3310e0907b61f781ec910b221418a48db93962fd238dcbbb1c45069638d81a4812f025c40c45f78c6a17da1e5cccf11b50cf619e83ca98971ef4741482d8e26213441688288d8b28d4362492b91aa24aa624ccff17ed19a6183866882a30bcc625411182a20442615c6e9185501a601080688bb718d42ed4b9596d6346a129ca7504a52c5e4c48c488d932c5c5fc42e98d920ba2411c985104529fe53f8b949c2f1acc06b477d912e1df26f7c3851799371613e8dee86ff37741bf477d8efa0dfa6cfcb09176a23545764d9d964a1a3a2eac2fb0ba9047e472811e92830cc443f476597ae25022d4cbb714ea1d9208fc5a9023d35f673885451b891ec66418af68a9b09dc2a6453b8a761ec23ffc97716d6224c6e546c5929e1b143ff455f8712157a69fcbf1080203420e2c01303892f861f982fb07b51ec63d88be098e320b46cf492b8616232c69f8bf487ab3a3c1438117062e11c41ea47e597f22c0463846ff812224aa2e5c6ff0b95143628687e49aaf210440f4cff96fe36720f4cbf10b2a07a24aaca5112aa375a664c2571c910e7e009800d08ae0e7a655c4f5192b14ac21384ea949b14b452648699bae35f46a9886898970fcc6254c55895a1f925dec9bd1a690eb65fb8977075927f60008bcc90471efc411451d962227f204bcbf90dce025c4448314851313ec14483ed0a392de617d852b090d10d65dd8d60822310d408841a58f82216c0d24a0d8a66326a3fbc0910ad11e865c4856116a90c0667f8c9518a90bb620d853501350bae1858a0d07bd0ba617682eb05d20c045248b788e832c0c1bc46c38d86302239acf3f17ea22ac4578cfb109519a61858e9e810b20dc33480851b0e21fc19880f11b32360c3388b810c4e2ef44c488d514a62862042c085106e38340a48e4486cf0d9c1b24669810a383441b87350cd2021470688370362351a39acd99066221fc6c381491c8919a60d880850a6e1fdc5fa8e0d0e6a19a445c8bf88cd3021470687f717ea20dc1468aef1b0e21fc0788d8315ba19c4334840b17b6053c3d08741081603c46c18add029e1e845fb8985158e2fe23a0cbf7010a38343a0873f179e0dec28a47f7810a20dc70687410e6a32ac3fb80849957361c43f833101e236646c18adb170214dc3668a7517f11fde41b8e0d02923912398c29d1aad13a62ad8caa87ab010406b40859cda0cc46cc80f11b060f540428993131e26444bb8bf7089e13a40428991131e0d6473683311b32385c0788d83106e193c1488b2517022fe429b8b031bb113a65fa8bed1a7e14dc45c8bf889c706ec03e41938b421712042c4e91cda0cc46cc8359051a332429b81b10a5e20dc6c3829f09c62f5c0c981b11cda0cc46cc80f11b0613a41ac8d87051a20dc2718bd7010a0e243fb419397ee064c3988c6317f137062d68dc09c2f20dc6758d868e63143c5c487309c1f0fcc1798d4099930d6414681b1106e20246c34aef8292138a274ce6d066236641ac828d106e361c6758b090362138c2748bab0e320c2c1818aef164a2fd2274cd87053e2024664853709d137e606e84689beb29d43664ceb8a662aaa28bcbf5081633aa274c78d09d2376c5fa8e2917f6102c6758e2087ab2ed44c48a531cda03c46c183311b32193c338835914320a644708bf508160c2c41b878d0a2e376c5c08e2907aa38840da815d02b20c4c6758bfa9bdf05541334d879c421e3468b477d9342377231fcb01111218fa12ec25d04a21df26afc1b1046e08a24edc2771bdd11765eb8d1283d711740f589aa932f278c4ed44a187f226d224dc49b0942301a2edc9970bb501a600d802300d134ae2b3853e928f361c3c1483d9a62251a417c82f107a30222e3cbf11a5639dc2e343a387460e840fc492f97e22fe451c8893125e396c12b8318808b011418b49bd9abe2fe2241c48306e522b64de8fa2915722ac4568d531e951c0607887009b83296c35447fd97ea232c3fe4a9d894e370454e4d059a0a370a68bce291bb5324e6498bf8972b048409881350f822e520cdc52d0335201604881fd1b7e345a3bbcbf70c2628ec4024227844e1dda607c093181d37b6147829b180d37a60d8827904d1261e5fb89730c2522164508885130d37965928dec9bab1e242e24dc59cfa3a4a293cb090a4d36de3c28378814b029418c4db591aa3a7a6cdcbf51e7a1dc46f443ff90be0ffa6cacb6b14cd1fc63f88bf899732c946364c2b89ca30ac65c4349869234d46ac4d7b976e3aaa562c13702722b1268dc67b1aca0eda129cb0304a51e4e5fc8b6b0f2530365808db48fe313946068cbf0fe1) (ReplayFast.packedGroup 6 0x2a8465382c101d2012c16c86c5154e15044ec41df97e216b43138a5503bd328e43e903b1d69133e14684da86bf16ac1af42918e261f043e18ca310421d0c148837a878f09dc1e341df97e2077c2674ec785f63852241c8991ef63b146238f83143e375c5bc84829d8b3e3c44c8f97116e311a761c87f1b0d36ee67f81dc9187409c04d904111852cd65968b348bdf147c5e7837a8a1b1024294850c828b0d746dd814484931ae425941cd849217bc13c81cc8bdf2fe42f78b6d1d8629d43f54ec38a6e092414b89249d8329d47284ebf90fa3ad638785f505d900265c380089cff25544bd4dfd961234d433e49f99322263c69a89f8990b29d45c98c851ca1218e1b88f831182375c4738b791d72026c2418862849309245da816102be33945fc4d6391ce358a620c5f501350926584815d02b217bc12488d91196234c6778bf517f21bc453a8b930a2a14dc7088bf6849309240af8c4102c22fe46ac85371bd12ea66f58421186121165d4884487030e0418c4cd7a08e21da2c2cc83089e161265bd03f0e1d233e5fc8b7f1126233a441cbf914ee220a086c10d080a335a467cc4d196e233a5bec70f207622045478e7e9447340c07d8a6c8b0b2ba42c24845944621145be4dfb93be16c26edc7171bc917be1248b3288cb407c5fd903f208240cc81a8a8f204e11942f7424984922fe244bcf8f112d31264738c489ac7230c04d4ca7916a35e462341a185ae1142018c331034200c2618c8c51861305e4738c1690c7218c2fa4c578bea106a625cf3d17ea22bc3b8489791323e5c1b8889711822a0c47388e31893026c81f88c2988f0dc454188c111c630c6473903f182f106c461c8770be92206440903c886f10dc4614c11886e40b2596cc11118522de7ce8fb291333e6c45b48979f363eca44ac89511311c2e38588968017002c44b4af1912a225a473d07311cd21f6839887c8beb41cc2fa4ac78126175a41ec83d17ed2a762878d62947f00346fd42bf93ba0afa4a5c01317cd22f63d488bc81c31c5c070471f965a2fda1b3cac717ed06761b3819c8c5b04d4625435f8c5a1c7a186c30d188d0a26382835e8383123c1444111838204422edc7b50bb524b675a8aba8e0b03c4382491384f231ba418cb25129500c60188dda9027291451f42498492244c0c1463d84ae24b2233c5f311690da675c8dd68493060c29787a515e21c846538b0306d22edc2338a7714f209240a387611979119e0c18b0310621bc439089fb153a2fec2578af10c7a25dc5bf86f108ce204c55e836e95e3060c5fb852f0c7b1e9431e81831c3a2a765fa87a50b511e761fc83f318ad1e6e322879b0f3925ee7938ebe91d736047c1483d93c617ac4098c4912f612820c6c18d141e26ba3adca2b15390ca60398c31065229b20e8c12d03a118f63958bc116060da43b0875b15e232f453b8a7911d618f441e4c0985e637f238fc71f182d20d641a8c088eeb01cc61883810ee92bae7938bf51e7a1dc45754e779cee306a75fcf311b3536ee6dd84489cd729dc0294d15965639ac68a4ebd80e630c46044e878e562c9465e4abb9e7a2fd47208aba92ab3ccc7a3895490571ebc4154e859d0e08dc7424ebb804a008c54d4eb9826e04e46764df5827e05046764b798036007454d45e397ee11e42f14abb9c0e1dc20c1c7af1d7105f60c1817d122925e65db8df48eeb40cc81a807317162aec35a414d894a109c0a647678ece1dd457945019442261a275c50109d5178e2f18979100105360a68b7889833a242604e639cc60f6228ec5950a3938267048eaa9c6728ac250486990d23e0a714ce291c653ae65db8b929ba739c46e94a35a06640d40398abb1491253e6eb8d14923328d44a789189ba32fdc4bb8dd09d6f381c7938d388f3b1e7432248bd96da22f275ace41168d3ab67988e6c910b221418c4dd39ba63ab2759cdd31c111e763ce88ac9d1f0c9c54d4e6d9b8639b2050c01b0141231e4638e8e9d63216c5f54eaf9c3e145e7108d9917e2360c5cd87030a2d33f61c383eb1c551e7e3c4879e97df39c42a28bee8bdf17bc8094b479c0e2d1c67e4ead9cf23aae2a28d2295cf397472445938b262b9a752c9730c093a8e28284ff180d24e64aa8d8081d32c4415a89ab12720c62045cbf101d2022a596c091165937466e88bf68e731ce406a8d3f0b323952687cd0f17f12b062978cd489af057c56041e983d2135a749c3f907d60f12386cf330e193a4627f84ef89de3252621c26d188609a2747c88911ed36be6d7822a958f28e45634e4f85f6393a618d033157640d25bcc49116f12a6e54d8c309d1b395c73588b09d0703941a64e7d8f1a38944b5408f8466023a73bc78d12d539b67038cfd1cd7354c7a3434f86a6317c1a749e79a6a279a4dfc9bf024d38de0aa827704dd26165fb89851c6d39a629d8db89ccf0a34418826499bf0a7442d8262988f059c02845178f1a374a0a1cbf107de050a00acbf5002e0054531851681e303c46ed8cdf188e1c0266ac29f04c52cc659885ee99a7334c66a844c90db21b47cb4e6385f60bcc5fa830b164a1c5c5fc86bc98df02446374e499c12151469145ef8bde2d947d64e458772013c5df4e4386b2250443f8e0d1b32360c1438aee9c6b36645cd87029c67376c0d083309c630c2c46a83de948f291c51fca1d143127c64b581a10f05)) (q (ReplayFast.packedGroup 6 0x3aec6fa81aa86bb09ec1ae441f9cba36e475d8b791536091c20f4a958e2e21043c385269517381c5a38ebb16f2091c691421f9c42087a318cd830c622fc23cdcd8317e236643cd4a719b061c0452c86a71c191b2e72e8d8317e2375c19b8df5128e1b2c61b8e8e883f30dc20f4a6b853206c40108023153230ec6d741ab83562fba52ccd831c6a2fc2363cdad1b5630dc3638df694af1e346fb8e6893cf395c74683631675258e2f98e571ef23aec5bc8d4a92c3216c5db890b0f8606945e789e692bf2f3c0fa831485232edc148853e92b7129c53548df9b4221266c78318902f232c743477f84ee3802318cd991736251a315c545082114d6650831889a71e8c55a877e860311946b1421f9c1a1e3471141e98c622eec4a2418b9cfe3e0a05fc0bf17ea2fe42f24103964a1c5c18040bf820602fc5f8882312c5040e0f48bf114ae14dc35381030e5e2b8c3938d1f053a062a081c1e90206295c29b8bf503622c943c48615133507a60818bf10362295c29b8bf917ea2c943c4858f0e2e18541408bb8820707a47bc8e5d020638846c18bf114ae14d429b80bf0d4e2e6c6cc87031d3615147388ec31cca39e4691862b18363ccc6cd887f069626846ee8bf90efa312c2f98bf514ea3de47c1853715762ed47dc8b25208e1aec08f88df0f4622d46bc8a830842205c4bb8b4f1682267c10f83150d2a134a361c3190bfa31442b244d38bc22582081c1e914ae2fe45fa8bf1017e2c0c38b84d303d23de472e8d831d8639947388e791d3615146918bf117ea02fc5fc82a71c42383438085350d863e0c43f834b1342377455d81b114ae2ed47dc8537208e1df462585f3053225dc1408da1020622d46bc8a830842267c5a0881689a729c4269453594ae14d4424815504ee099a424cbf1017e2fe452b8a590e2e2fd42c785ad0f121ab42e2895b12be1b5c42088490a8225dc5d6811f11e21d0439d86e71516274a52cc71717e22fd405f81e917f2295c52c84d30dda1e143a044d394b62dac4bb8ca10b5a11e46bf865b063221e431086230c9219342fe888b11f62ee42b28695133e1d4459f84d294e31bb46db4a59817e2fc45fc897703d2295c29a8b6b03620a646d482810e5e1b5c6d0888c93d32c0c4f44a5797ea2fe453a80e094ab29d407149d98a66059c2e445cb8b960bb24b1cbf5164a29c42ad885f0bfe35d2446c4791119067e27a8509070e067a40bc7a31f1e205a0f4cbf503d22fe453a8b250d76232a40bcf970ba90b062b08acc83d32fec20e80bf17ea2fc445f81e917e22fd405f896317f22dac4bb88f10e2e2fd459282fb0a662e641cf82c1070a295c5e68817197221ec10b869492f70cfc3add0150eb5258e5fa8a3912ee2fe45b588931b9625564658ab883d325545fa82fb07d607a40d78bf892ab02fc5fa8bf1054e2fe21bdc37b0f410a9e4498b11054d250e312885b11d918be5dd86310c5e159c4a2493ba07e2cd2476c5fd0d5637023cdcb9b083d1d6e80f88c5204e410443e809b0d8b24ec2fa46c39e7a39744aa878d17dd18ae3c6896a8bab2ad480485b28b73405460845b3a02630440ef8465182d02fe05f8bf917ea2edc53a8b2517e22c0c2ab88e511be159c29f45438c8a1e6c288c6ed0e8102fe05f8bf917ea06be5928a7511c22ed45818556817f2fd405f853317f214dc5928a7501c5062e6d8818a81bf10dc62440bf97ea2fc45fc80bf035e037c59285ad14b606c42a1830b102a1bf445185110e5e31443424543835e02fc5fb81b1081d144613b8266881f0fac1cf83d9070a276a17cc78d1c11037e5fb840f01be14dc5928b2e81c72c0c38b8af281bf038c54a82f91336276c3e5838901be1d7a071c3eb07b60e7c1ec838513b606ec61381b9147e038c2e4440f87d60bec29981550baa2e642e4838501c62a8c61741af97ea17c45fb8bf9017e0fac17d81e90362103c5f88bf50b5a14cc17d8bf707d63b1c5cc83db073e0e145308bcd0c3a337c2b285fd0c06264c5fa85ad164a29d438b855b15ca29646d08c2d035e152c4a18319042e228c6748a570ff62e0c5b386c2881f2fdc05f82c117e10dde6ae8bf485830fac17d81e9036214cc5fa8b9907b60e7c1c28a61179a337c2e085fd0c062b0a0f4c1b10a6636a42af8def07b102fe5fa80bf0be1077e80f88c4817f06c429983c717e22fd40f480bf0c4e06c44648a2b17f20b04588859512c6077c146875b14de1c644d9826d053a180c1bb41e990ba06c45fa80bf17f22fc4317859516220a644648a2b0a6636a462182810e5e308415a81e885832fc431785951622232451584db0dda07a6288862b03d102fe29981b1078e38846c180bf1b322fc45cd87030a8a3ee48048bf50ee23dec43f8e5d06963b0c4d08e9b1bba2bac793877d189617cc5fc8bf71e7a3994706878d0a7639246468f331b023e0c43888b71506325c73885b91d3a404c608854517ea1dc479e8e5d1c423e3c19f846511322fec80f88ed11020dc420e88c51d7d02fe0d885331f7240247bd8d8310fe39741a58ec313423a6c6ee8aeb0efa312c2f98bf917ee2fd47328e2117e2351c14c8da90abe383462182810e5e059c0b28bcd0f1a2c442ca870104e209ec6108bb91b2e0ad422b89011c921e1c3c5864507b217ec2d98bfb017e25ec1f2840f014e150c7168c77203e3e0c5368575111e) (ReplayFast.packedGroup 6 0x210c2ca86eb057504d65fc827316022fec58285091c9a10b46f08bcf184e0c7c370408997e200e45fc827301120f845fd408980722fc40448aa917f102260cf85311a8e2fc41018bfb033e2ed45f8803917f209cc1c38531136a0fb44cd829b051e0f942848b4d0a3e17a45a4872f179e2c0459c80890a120a3c14d8bf90e5e2c04139851f026a000446988890f8e1a346138c9305b212c4744844d04320712044c3150dd2215c4de8819025e15d474487e1068e309c265808884072fd446585c6811330f43e58089040e05e410145e9833e14c42a645b78686367215dcbf910322c442db42af85760abc30d444f97f21b24444844e8a9f40cc81a8a8f0a9e375a2e6ceb90c8913ae49e87290629067e275819f17ea17945fc4579826e15e22e3cbf514b616b46b989ad0af304fc3614513932a0c5227fc6dd062913ae2758bf100722fe465d8aa889db13b427f8c9489d7067c5fa88cb0b762fe21f0c3871c5909ce5fb85ed08e5067e139803917e225dc28f8bf9112629d45808bbd14722fe45bf8893160226340cf8dcb0c7909fe2f88f3e84e72fe42bc8bf717e200e42148aa90a5605541398307070e00d41f0880b02aa12a418383870a5613ac289895d180e0fb413f8d1089d713b427545c38c4a07ba227c44f121115e65fc803916da29d4580857917ee2fc429785c70072170c5f845c7921233946ac87cf11722b8c28f8d350dd2215c01c8bf10a5e2fdc3f28819057a3a2c47e88f304a21974530876d0eaa171436145c38e4e147c6aa458b87ca29b22bccbf1085200e629780388ad31ccc46c8aec874f21c457e42ab9c3222da0c7cf8f113100e62b4803917ea2fc45fb82a717f105f651c889316022634368891680732fc45fc8039031e15a45fb8a3914ea2edc5b5897702fa19a415588d509310aae5fb8893160233220becbf712ee28e44498b6b0c26328453a8b010af2234c46c82ab1382271c12b8d7f0cba05f41d3457997ee25dc51c889316d629d45808cc88ad32fec28483871956063c4b08bf0899f07ec1dc8e73076d095612a8e2e80a72fdc4f18052893335b46d382ca88e72fdc4bb8366885f1e1437687131d010b2e13b87da833f28e453b8a79062a34d42c5418f97f22c0401c8bf114ea10bc0a4872f031e00e4217815317f613d40cf80890de6266c10381fa831f2fdc4498a3912ee2dac4ba89850c261e4c28a8cc904ae0b2c69a8319041a164448e818f053a266a217c54d0071107e5f88b9b1b32360c73280311d5d0b6e5298970842719144b688ac83532bac55580be80a717a434140398a5e2fe45f88595083e20dc01c841f17f210bc5f8862517f2137c37388370e42149c4328bb70af229d41c38b110b2a014c20e8bfa80a7094c029834905b61f0c485884f1c66151c4068e5b0b8e084c0d486b10b8510be5fa85cd0b5100e65fb88bb147200e40b18d34883f2fe45f88d8f17f22c445f884f5070e1bd46748bf1006a0e1c27a8bfb013e10b421789b507ca0fb42ca8bf91c6618fc38b86751b323ee47c790471d362c442f88bcf14de3cfc20f86071712217c44e8553062a1a5418f84e114c638e220fd01f083e388414b845d10120a0418f8d751841107e7388f271b062fc45cd82891e623d1c3c6887f1cba2cec1a58e0d01e2268444f8ddd1096370c746900917f22c442ca8c2f08e6345444c8371083e3e147cb88b71506238c0ef849917e22e6c5fc8d830d561ab45c58ced1795126624c86950dce058c26d8f7b050221bc14d828f14da1cf224ccd8310fe397459d834b1c1a03c44d0889f1bba212c1448f311b863a347a38c2f1a2a22641b8878d08e639c420f8f851f2e22dc54188e303be2fc424c880d01260a3414084cf00d215a414d828f047229b45e546f597ea02fc5fd88c7013e10b422e87171012003418f86f49b1f2fdc0b18ca694e3360c5f88a71080633ac7104d758dce036a5e5cbcb0e7935762b085530b3d33a620e8bfa99bf16bc33046758abe0e1c6b68309033e2fea267c67503fa1394267473d9f2e22dc71f873c99730a3441b8264994f2fdc45d889314722dac4c28d3483370c1c0cd4c8d911a2fda560c39107262f5c5604c378a8a39c472e8d8317e2366420187831b6624e672e8c371271322614b89d898a3115c1f583e2848b2de4122836c98971f0c4c88b54842b082c10a8c908def39746c18e0d01e239943c68e488b471ab42d186f69813115c6044067825a0a5c284806686bb09c41ae4c49860e14cc2fd435186a20f3414b85c898773a5c5fa4c378f1a2fba144ce5d1c1a0a2461b42e98e76292c1744c378a8a348a1b4ca5d06d2120a52bcf271e7e2fd47d18fa5078627d452b4c2f92721e34239433f9e4e3cfc5fa8e5d10ea3e8c7d283c313ea1e346fb8e85067d135646984d490c321842fd473d91c640fc74e873c866f3cfc68d8a93066d2bbe13b8aee982f14b455540b5816a0c5a5a3ce710a8a087c6ff4b3f8f12064a59dc34b0e150dee4bb882306f52cd6397872b1bcd2cbe33e88d90f412bae1838ae3881617ea55dcf331b863a3452e8a511b012ae60d8855f179a36a2553c5fd0b9d297668a8899188e3b1452e8a1e954710141ed419b82ca059c0cd441f9cba360c5f88db9083e37d41938c891be11b2e79886ca95433a6c4968a711c911b2e79f8f470d9506ae72e8d811bae))))) (q (q (q (ReplayFast.packedGroup 6 0x8de8098465204e21f41768b7d0be904d65fb8b6b0f6d022680f8f27033e05e474d8bf11c1a360c2018d990dee3cc479f8f47026a21fc72e834b01e226846ee8dc31676108c4258e8d1736181c01c8b891f722fe45888595047a3dec756818f113a217c5e78a950e2e154c5378f8f04fe2eb45728ba501120abc11b80011112245c1098a1f1506108446081c71c4230bc7c18f97203e222448b8213156a37ac81f887d05da17d4387903b204e4024809423790be1a5411b8af484ff22742a9871714ea16544b787a116c618fc4698aad15f62c8c52441c782be14cc64481c6826b17c45fc803914ea04d429b8244826b407c7c78f3f033e05e474d8bf11c1a360c20186f71e4e21fc72e834b01e226846ee803917f208f48238f311b862cec211884b1d1a181c7dc8595113a217c5e78a950aa60c045d68ba50112402409a4245913a27e4180423d9622165451c897716d6224c26a85810581037e7c182ab1f2e2a0c21080df0baa295c1d342379aba0c52044cebd146a02246a7421d97ee329c4bb8b6b0f7a2b320fdc6ad09fa37520bcc17902aa09dc299826482f32fe40bc88d5176a16ea08bcebb16f20db412284f9192207ec08b8c8e83570aac7cb842c82f3067c0bc8797017d05e61a7817882fb29d44bb8b6b1126372c55e879282f305f40cf81ab17f208742058bf7160229d45fd82771a8e379c59a85b70a6e14a4290883b06060b5c1ab819d02f232420d5c17d1ef63a6c7938d8310fe067c72e8b3b08460d2c20f87791bba212c2f98d9917ee411c0d5901f1f7209dc5fc8039201215143cb85711c42296417c8f311d5a063c1b8823d17e22f3c0cf8bf91d3600e413f85370b760c04469823684ff3c9c7988bf1192e3cfc7a3885f1c8e3ee47bd8d8310fe397459d8423109617cc756818f06e2411c80f8bf91f1e04d454786450646287c6eb834c847b39c429886311f06306c1558a8311c62314473823d0a6e16ec44b809b11962a3c2fa8f3f064621dc6dc887108c908f61558a831836063c1b890471e4e08f45b283230baa21c413f8db8846f26442a98343046d0d36541851686032c0453a85bb11a62cba11ece85151e306c4758ec482fb06ac11e8bf911262dac4bb8bf114722c0453a851514ce05f446c88d31a8e2f4c30789bb077e11e211ece9b1e4e360c43f819f1cba2cec211834b083e1de46ee884b1b322fe401c8b6b14ea2c044498d2917e225dc6e587a31472411c7dc82772012299c0be895519da236479f834d1a7239c44b185450f2e39e469186311e621b2c11e8c1b116a36e41b88f851af22a0c7c78f970baa14dc269421d94ea1c5c6ce40df9bd630c429b80de83570c0429b899b0532067c5f8834f17f200e453a8277060214dc132872f1b3a3cfc4cd8bab208e3a6c3118621051e0a6c2a28f271b062fc472e8ec31cca388452c82f91e623d1c43f8b3b08460d2c4d08ddd109634e44f3814f02a614dc80f8bfb1f722fe480481ab0e5e29d413b821d069a2fdc3e58215184e139400084fe835739c40d586311a2a306c1bd90090a6e3ee479387a312ee2dac4498dcb116a299c1b88ced1b723e3c15d437b97ee3dec22b8f83136a3b141f6858a869b25dc5b588930582234c0beca7516d6372c3c98a6702f90c065f8834f00722fe42dd88cb1e7e3ee482388d911a61e5c5fd8301069e29d45808b351076351c2908529081616ec46988d911960c2c13b86210d2a0dec11b8bf70b6e0b5c1ab834d033a37e2180d0091e4e3a6c6c1887f033e39741a58ec31342377469c8b3b0846212c7328e210a8a407c13b8bf900722fc452c86210d2a0be41a18f3113ce3d1c11b8e71035618c468a8c1b06f62fdc7bd85711f06063c44b82ab06e22a3c541832311c636e4462887106010dee5808a750a2a083c5ec423794ea15845c4885f0c0e0dec37d86dd0fea2fdc11b8c2a869f14cc1e3405780ae0d3a11ecf271b0621fc76189cb1342377469c8f471a2a375c298823d0645171e3828e788b6f0a6468f855f184d16ce7bd8f311d5a3d1c0c78863112d04d669c8f7b1e623ab409a45319b062fc46c08c1b128e1b1c2f88b128a2f3e0c7cb85d4889f33b42278dd7047a3e0c60d82ab1b722a0c1d38ba889972db43f587b31aa9113e6768b651bae10f67c18a1f1f2e2a0c21085d484e7210c378846e833f067c5f8803484072ed46da419f80722fe40cf85370a6616ec46c88d319de2e4a0e2c68714da37b421e419f97f62fc45fc819f038a2fd45fc8aa90a3e29d41b48272838b2fe45f88aa9078e2fe45f886df155200e40cf851f179e113c0a9814f08ae3a6c6c1887f038a080c761837f1e4e38846dd8ddd109639c428b8e791a0a0f8479f8d3913ce3cc44cd84a1136a0a6c14783ed07ca29b426585e71565132e5fc8bf10a3e2f3c80f83e11e7e3d1c7938d831d8607147108dbb1bba34e453a8369208e3ee48048ced1bae3e3c52e444f97f22fc4554827704c9080e5f88bf914ea147c101442d950616ca1f0ca75118e16da1b4cbf916da2c045e78b050dc10aee8048bf91f0a0aac7cb8a830b662ad452783a684e7232c2e3420397e2113c14b899a838b2db462e898f1825067e6a38da90e32242209acf4706d1022631f8694807300e40cf8bb6807302240cf8b49167200e45f881c517e200e40cf853116722d2409a8088838b) (q (ReplayFast.packedGroup 6 0xfb65f8803487cb294c3cb87171606038c72887670ec21dcc3a085650dce180c64142c5858a012a06fc3ed17f22fc41e38bf70072147c5fa8bfb16da2e4c58186f10f66037c5f8803481bf0f9406f43ed97f22fc455443e58a660bd42158459063a0ab206fc71716122f3c3288cef01bd0f0e4c983c2878f2fe453a80e0878726245cc4337964a1cb461288a5131e206c48742df8f0e1e2c3e8403180623b0a0f5c78b12ee1bc45b885ed066e2a445178ba5175a07ac16f855485eb0bd45d343bf8b1e17121bdc78d1ba50dbe0d8834e85f3397417c436d8f12163c69d434da0260c1219fc72318b10cde53a897712450c1681382ed886e328a06fcb090e2e1944421851f0bde0c5406f873685cb147c5fc8b6d14ea0c541a186e90aee215c15e87690eda1982160cbb51725080e53a8202854f360c5f88d9917361e0a01cc1b10071036e06d8b5481bf165458484b90dca1d543a740398072037c4b08bf084f72d8c53a8bb70e561f3c5918b1d160215a42dd88d30ace189442d8bc508ee391c4178999149614e43b689711c061c9418c86e31aa907ce5418421201207ca138c6e709bd037e06f8bf1006908e63c485a281bf037c5fc41f3a02630440ef88e7203e230a06fc0df17ea179401c41a98bca2fd206fc0390e262fc441b842f01be05e43c48e810dce329a06fc53301be0c1c57140df97e200e406f8bf1007220dc217862510b6391c0bc8533060e17ec565819f0631037e3898837085e2fd42d689430876296c06f84a711461fec25a86e70eaa3a020cfcbb7179e0694695855311a622843e3417997ee25dc5b5888c81bf18942d688c714b6158c30184ea8113084c43a4039811200e206dccbf16b502265f8803480970e14182403981b614cc0cf803903de02fa01cc039033e2fe402580890a8a3a6c72e8d8302f238340788e651ce239e4691887f069626846ee8f271e62370c59d842310963a345f882a717ee3dec756818f01b614cc7dc8aeb173630dc7c182ab1506108406f853303dd037e710878d0f360a9c7bd8f83074e0aac5418a5b1622165453a88cb152a00240708919174a3af421b90092026304481f887d05da17d4387903b203e409a025cf8f1e4e067c04485451d3639746c181791c1a03c47328e711cf2348c79880db0a6629c479f8f47127206a40f98e2100722fd42a28e0d0f1a14cc5758fb917e22fe458885950e2e29bc72e8f270f363e147cb8d8301e2399473c8d231e6221fc1a589a11bba370c68a82ab1676108c4258e8d031e2a0c2108bf11736366479f8bf9203e037c0258239203e3c9c6c18bf114721e8c5b58893117638ec55a8ae519da37ac4bd42399ef60e9c4378deb067e231480a9027208221f436282ec835305e45fc81a917e107ce06d853303dd036e2f8819f17f200e453a90470112151474d8e5d1b0605e470680f11cca39c473c8d2310fe0d2c4d08ddd1e4e3cc46e18b3b0846212c7468fb916222fc42ca80db0a6e2fec80f827117e200e40cf8bf902f206a406d901f17f61484294853714ea02247dc8e0d1d360a5c7c781f30abe00545eb860d0e2e087407141f39e4e151472e8d8301e239947388e791a463cc479f8f4717ea411c43f834b134237746e18b3b0846212c7468bf917e236642018b9b0f0624e460d8d15031e09ec53a90470f4625dc5b58a1f01822a0c1198235047207ca13dd009058109c610f8a950e2e29bc071833716462c7468a8f8f04e214dc53a8595147225dc5b588930252353471d891d170615041be8965063109c680482c0847b2904172421d8ec2149a0f9c42110da134a06dc19f0112151474d8e5d1b0605e470680f11cca39c473c8d2310fe0d2c4d08ddd1e4e3cc46e18b3b0846212c7468bf100722fe40d480db043e0cdc68a818f0e2e16545888a6f0f1a38845fa90471f72407c06f829908160a0474586d7117619147bd8f8f0879037e6c180f11cca39e4691887f069626846ee8f271e62370c59d842310963a3468a818f1e7e2fc46cc879b17363e141558a83084207cc2ea8fa31f4a0f0c3d189f51ef63e3c62980de83e73c9c6c18bf110e221cc7bd87ff19d9036e5f88bf902f206a45fa80db1b52056466240db833e02242a28e9b1cba360c0bc8e0d01e239947388e791a4621fc1a589a11bba3c9c7988dc31676108c4258e8d17e200e45fc81a91e7e3d1c20189391a2a063c5cd8d990f062fd45fd84af052e143480f8f8f208e3ee458885951a261c5c404828102ba05646d1827104f6308422b86e7136a38cc1f2863f01b6151c53685e10bb23dec22741a994ea2c442ca8bf7194e28e44bb8b6b1126372c373871d06de07cc1bc4089833e2fe45f88089043a0a9c5fb823d0a6606a211ec5f1043b02245fc8bf100722fd411e853315d6087211ecbf9007208f429b824594ea0912160cf7b04fe3e0c79f8bf51e4e3cc42d98f470a9d09fe7cb818f05560dc454188e3118a11946b1423d9f1e3a6c7938d8310fe067c72e8b3b08460d2c0bc8e0d01e226846ee884b17e200e45fc823d1ef617cc10e8a75208e3cfc0448bf508163ee47328ae31d1609fc5fa808917e200e45fc821d19aa0564662427f9c421e3454a87170cd21aec58e870115ce2a84367901f175a3cc40c788ad1e8e287c54184210baa3e5c7c18dd716f23ae46de9009090502265f88c970111) (ReplayFast.packedGroup 6 0x1ef45b58977171212c425186f90d7a11e430d8293062a169c3bd86610a96075c15b87d90659049e0a3803917e22dac5c48977145e1ef43df885f1c8e0bcc11e81271a690cfe445885f0e2e2eb45d28b6b12ee14dc5f8833f10be181c38b803905e625dc5c48bf10bf6103c5308a8918b6132435b82df0b4216d43a0433f994221e44f182df054e0c642d0877b0d6e2b544df42a790be1c5c58186ed0df22abc153898a85f32fc42c789830b4207ec14080e506a90a9e12f800685132fc40a38b6b171225dc51787bd0c0e1c5c0df803903260bcc00a853705120a9c34a8bab11160a3413b8da10dae11e44308878854f2fec0a3897716d62e24517885f17e212bc01c82f3047a391c0a38bf116d62e244bb8a2f0f7a1efc0938d3485131c5c581803905e62fc42058ae3053e2bbc6c68281098a32ba093cb03132a0c5459081270dda389a13fc98317150916478869a847b04f409f8ba11a4a2a241ad87d719bd064e5da8014828f2fe45fb80150a6e00e41f58147176a195a0a3ce9b1b0621fc0a38e5d069636645f88b9b006226846ee877d17ee00e41f582f31ef6005429b901f17f62e945d68bb51f723e3c0c98e0d051222ac2f98c9710be1e3438b8f3f125a22641ec839f0bf6264c1c28a6106ea1adc16c85af0b42150c50f8a83084208f45eb82970b9108f6710853b166e3e0c7cb8ab50baa37ac82385bf06c240246de901308ca0c12115ca610e2e217c3038b891a9e2b2c27084310a21084e42f89930aa60f7c2d3840c83573dec2f98f3f125a22641b88b3715763e0c8199035151e3e5c59881aa832700545da8bf700720fac179853717e2217c1ec839f0bf6103c1c28a610372309c0dd86b70b5e28fa0a3cb6d17ee00e41f582f3002a14dc5da8c5d13260f6206fc5a707fd005606f8015017e2fd45fc8a751606051c0d8853303dd051e38b86cc802b00e400a8bf916d625dc5fd889b14ea06c46a8814719e20a6405081930532102c0d8803905e62fc4299885d0ade310c4ec871718a236341468ca11606397a0c9c2f316061c5c3668baf161630ea0a3c01517f225dc0a3890d02e1051e74d80df1b0621fc72e834b002a2fe44bb889b1afa37742a28e711b322fc45cd80311cca39e469181471c1a0a9c60d8f331b862cec21988ab1d1a100c5b58a75036200e41b187a3203e14cc3c68213201200543d18e9b01be360c43f8e5d06962fe44bb889b1afa37742a28e711b322fc45cd80311cca39e469181471c1a0a9c60d8f331b862cec21988ab1d1a00e47c788b317f60b146318b6b14ea1e340948b83170e0d8c80f88930b2a038454a80351b96071c79f8a511f7238843e28d1506e2384c50f843f156a238c809902712762e2c3ba819284273de473688b503de38841e089391f0635e40f98fb9150610847c78f97156a37ac3ad887510de1f140708f3e83e72fc46508717144a1fe44d587410dda1b9c2fb867883270df459f417194ea2dac4bb803917e228e42dd8a671962224c5e7890511a6083c30789bb13be2f920a3cbf9002a0dbc4bb8a75121a2dac38b8bf1147232c47358595179e1cfc307854681bf037c5fc406197ea2054452806081bf005406f8977121a1ed45f889770de212fc5818b21028b210c19f40df802a25dc48684bf0f6a318c5c38b8301be051453a8bf10252210c3788b0301c62c8458e8171028e369206fc01512ee2fc448684bf0f6a037a0a2c01512ee24340df834e81bf1bc458189951641029654c8e98802b00545fc40618a3e144a00ac0a51ef62fdc74d901f17f600e46c1887f01be411c53a81931cba0d2c14c81b10abe15140f98e0d160603c43be89a11cca377438b80e30cfa0bfc366883b17ea3cfc5858735081617cc614801501be091200ace7114d639e461d8e991a460094092850f125a08ac7c782130a0600e45858c3b024a2fd420582990a1a1c5c5f88761199a00540308741088211741aa84e50a420512109c21f18362cdc7c182130c12102c50489cf01ba1a62109cfb9201209fa0f9c0a50532064c06f8bf7007212dc3cb8153029e02fc2058c090405064e06f8a7517261ed426540df814a00e45fb853317f6037c67580bf058a2ae206fc53317e22e4c42e89810e3216545f440a5814a411c01c83c717ea0fb47c78fb91ef60d8c79f8d831b322fc45cd803110fe272c74d80df1cba1df445785f3134237745fc8a750f1a038c58e8b2303e61e34052904700720f1c5fa83ed1f1e3ee47bd83631e7e360c6cc8bf1173600c443f89cb1d36037c72e877d115e17cc4d08ddd1cca2fe480f87971c42296417c892d048a2fbc0c941f39c1a0a24201892d031e09145f78b371f060aac7cb81f3156a3e8c7d2823d152a15ca0c9cb371f06402413f40a5878e2fd45fb83ed014a298462440a59ef60f1c79f8e9b1b0621fc6cc8bf1173600c44e580df1cba26846ee8bfb00722fdc5fa82c506de0a244968e0d08061e345fc83ed014a2fbc59b8f8305560d8c3be88af0be6063c7dc8a83084239c458187170a8a3e3c80f8009038e388443583a710de37ac3ad88751f463e942ca823d152a27cc4fa89ef13d629bc0eb83190cba084c0c940a5814a298462440a5913a181c42f8b8916061c5c53a80090d6e16842d385530f4225bc06d8375099227545b387dd0526155c58e857b08ee1d046ab86ed0149))) (q (q (ReplayFast.packedGroup 6 0x365c23d407380e62fe2055c01b14d501ce00a853700722fc45da82f300e6195c6b68ae30532290c4c98bf716d632843fc8127002a14dc353807382fa1e8c74d80e51b0621fc6cc8bf1173600c44f68ddd03263834201837b0f1a06ac72e8bef1e66370c1bf88ab1d1a02ac7bc8e6d116a00545da8fb90a6e402411b83711f0635e454181a3002a2ed47dc817d0f463a6c0728d8310fe36645f88b9b006227b46ee81931c1a100c1bd878d035639745f78f331b860dfc4558e8d01563de473688b520120dc480f82371f0635e454188e3118a15140d880390a6e01cc73883630b8638840a38e13156a1194809887d204e106c2fa870f110221d47c7886e8347411c2ea8f8f1f2d02ae74d80e51b0621fc6cc8bf1173600c44f68ddd03263834201837b0f1a06ac72e8bef1e66370c1bf88ab1d1a15140d8817d0f4600e400a8537176a01cc0e382f31f7239c41b1901f17f60fac1cf896703463e3c8048237070a22cc1b88d1508ba287c7108a8311c6051c15d8e13208e2ad42328bcd0956404c0558a6d0609051e6c18bf10f8a051c79f41ab97e22aa40c9c17d0f463a6c0728d8310fe36645f88b9b006227b46ee837f00e6188401c8015176a3ee46608e710a6e064c7bc81ab1cba06c42a2879704ee0d3c20f863104ca411c73c8d1b18361cbc45580891e6617cc45a8f8f143e2a0c21085d51f2e3e0c1f08a50838f0bcc1f38aa28357064c5f886de832701cc01c8015176a0bcc29b83eb073e259c1c28c2704ee099a01fc2f309220bd411e842b007e28fc19d8332831f2c0c4bb8b6b194217b442186f10e2e2fa43a589fb0c923474477888b19de09620bece9b01ca360c43f8d9917e22e6c01889ed1bba0dfc0398039002a2ed41798fb91ce20d8c29b8bf71ef60fac1cf85fb12ce068c7c78405070a05f400a8bb517ee00e4179807307d6259c1c28537073e309c13b826682fb3834201878d06f622ac2f981931cba06c42a28bef08ba3ccc7108e6d0782063c6eb8f8305563e5c5418421201206c438b8bf7002a2ed47dc8bad174a14dc80f8bfb00722fc40d588e3179a12ac232861d01561b5c5368543048901ce00a8537176a00e4179807315c62fc432b8a431ada264c5fb8b6b0ff2328414c8127002a14dc3538072824f1c5c4d587410dda35fc0d88126811324b479f8d9c80e73a6c0728d8310fe36645f88b9b006227b46ee82391c1a100c1bd8015198202240f5878d1cba2fbc7998dc300720d8c11b8b2b06fe22ac746854520122c0c3d18bb51f722eb45d28e71203e3e3c459837100e6287c7108a8311c605f40448bf1028d05f679f81c710d6411c7098ae5156a1194809902705da40cc51c8893152a05f44b48ebc848b2ad41a6423780722fc4528814680e7005429b80e519822ed4044823903d600e403981b103dd01ce8238fb920121e8c74d8d8310fe36645f88b9b006227b46ee8e0d08060dec3c68e5d17de3ccc6e1837f11563a347c788b3175a2e941b1901f1656287c623903300e62a540be82e91d7907ae38b8b0316d62fc40a288430de20e345d18237110630e43a58cef1a4a200c0f5423d98ee0bd211cc089002a33045d68ba503f6022474d80e51b0621fc6cc8bf1173600c44f68ddd06fe00545da8fb9198239c429b8f8f046e39742a2879706de39943188e791a36306c455904720122dac4bb901f17e228e444985f1196238ec55d873f04fd08de5818b6b17e2147c42186f11746260c44189a71932256418c85890dc107ee4bb8bf116d632845818a391126058c2ca8a67026a05e449789851a6a394c4f0884106f9051e5b589771472224c5338e3b028d071e74d80e51b0621fc6cc8bf1173600c44f68ddd1e66370c738803906c6005429b8f3f14a22cac15d878d0f89051e465895a811303940a3819304723dec74d80e51b0636645f88b9b0062051c706840306f62fdc0c9878d1cba2fbc044801517e22b940fd40899e7e2cdc7c18039002a2ed47c78f9717f614dc16290091f72407c6c18bf1173636647068e9b00620394201837b10fe27b46ee837f115617cc0c9878d1cba2fbc7998e6d05562a0c4718465031e0dc4462887d083617d438785450e2e2c0c5d68ba51ce20d8c54a8595038e29bc71087c5074e21bc8098237204e1e2435685a1110202242e24239a01206ae8238e9b1b0621fc6cc8bf1173600c44f68ddd06fe3834201837b11561e3472e8bef0e2e3e3c00a8bb51f72330429b901f035636720fdc5ad14b61c5c581859514de07ec11c865a83f7228c4a6883083272fc455441478e2e00545da8f8f1d3603946c1887f1b322fc45cd803113da37741bf8fb9198239c429b901f2012064c00a836f19822db45818c4d028d064e72e85450f2e0dbc7328631208e39e468d8c1b115606ac6ce414791122fc428f8039179e0da447f82e481cb03945fc412785021b5a072c717028e2dac5c48977145e1efc3de81bf0072064c17980150a6e2fec5f8885f048a0a2409386230d2a222c19f865708162b8c3498a431d26328454f87f90c82190c18c81fb0dae0d54072899a824f2fc40a38b6b171225dc51787bd0f7e091438b81bf0072064c17980150a6e2fec093840b15c636346508c9913560be46bf86ed0d4e1d02093c2890e2e051c5b58b8912ee28bc00a8bad174a2fec5f8812710be391c3038d4f0f7e) (ReplayFast.packedGroup 6 0x3014283425997e2003c64b8bf4833f3e3c0cf4245854214142048c54847b3acc315423997ee04f409f8acb1b1a039211bc33d0a763ccc1e04235895a0a6c286400d801a252a0ffce1f128238a20f8d04119ad07be81f857c83d740fc66b41e1a02a409a0e9cf331b85074682387068353411c47341a5a08e0fea0d1ce571131067e4588898833717cc44c4193916222d20c7c1b1059505161f98e62810314b4040412b906e10ba081c9f1128d017e5d8805e8013297c00440fd960e2112052c1310c59003e00a800f014a2fec1c38e2c814b00e400a800f014a33f45fc8bf5014a003c00a803914ea2c940d78df306161aea052c52f002902665b18b8316c1017e59187e8801f2fe400a8bf7014a02645fa840b00720bcc01f8bf11b1a017c00788430e2e028a01fc9731a79003e5fb803f01322fd402f80fd00722fc400a80a517f6102c1798d8d075a1f845fc803905e6003c0e988bd1ada0e4c4ed40fd80b62fe202fc0a501322fd401f8bf7002a2fec01c8bf117f203f44bb805b176a2dac5d28ca1037a195c20582f31b1a1d7c1f887f9099a0e441c98ac113b61c5c4d5874109ca1bb46bf86d7051a210414081ff03f20a74151805f01260d541e485af13161dea07ecbf917ee2fc407e81290e2e00540de80a501322fd401f803908160bcc6c6897714ea2dac65087f913561d0427286ed1afe1b5c1468841197204ac4208bf7154a1efc44e8b6b14ea04a45818717180a1ec44c583c91802190c081412b9ada066c26680e303f2262c69741038b3a306207ec01517ee02945fc803f00b6219a052c52f002902665fc8015013206f401f8bf717e202940818b250a5e03f44bb85ff16d614d207ec7170dda1be43c2829d13361d02072c84917ed029604c8015037a2fc45fb8aef007e0a7c29782810b920584052803915821d7c53089771712368450040a5976a026414f80150a5e17240b08c1716061b3453a4099807e2fdc02d8bf88103109c17a405b92ee29d45b58bb7181500fe00a852f002a00fc0e5805b17ea1c5c5fc829917f614245fb803917e2351c040840b05e60014072809905021b5c46f405b97e22fec5fb803f002a072c02d86a717f20a64134828d1b42156438c86d7007225dc5b581af1afe290c32b80bf03a22b040ac82fd1b25016e00a852f002a00fc07e8bfb007214240e58cf115322fd422482991616102c1798269014a0d540f883f5088a016c095876e81fb0054297803f17e22fec5fb801503961a9c38b85090bda0a644bb826903c20fd4234812f0c122fe4478814510ae33bc0c785d7062903964b98d3c807f00542978015007e2fd45fd8bf901ca109c2d440e581ca2fec5fb803f002a14245fa8bf917e22dec0db812d052a0a945e8823517f616a4154803905f6101c2e984d681cb00540e58bf1007e2fd45fb80bf01ca1eac3d6855b06be34c44788bf881cb03945f8803f17ea2fdc39580bf0bda20cc00a8bfb0a122fe47548da116fe23c40a286f108de2ff409789a30a4a0c54235859f0a6903965fc885d17ee00fc5fa88f1017e2dfc3958bf1106600545fd850901ca25dc5db897914ea2a347438aff15f20a6447287a7062a14942ef8829138e21340d18c0081cb00fc05f87ae81472fdc5818b7f01c900fe5fc803f081600e41798bf1106e00545fb8ea9013236845fb807396d625dc6bf403f802a00e401f807317820bcc0e5849880e72fe4205803905e62fec00a803f0e56142424b81b710ba003c14c849905ce379462a8081029e2c2c0528493093e38ac1f38cf517fa11a422280a305861dfa01fc52f002b00545db803e80c32d8c5c18b5e807f2fc45fc803f17ee25dc6318015121a1f043e18bf712ee28e409a89c312bd00fe5fc8015007e01842d480390e5629d417f8bf501fa102c0cf8bf117f62c2c12984b114d606c474c850f189601ca030c0fd002a00fc395803900c22fe453a82ff17f6064c5fa840b033e2fd42058b0b14d63a8446d8de2833f30a40914193802a00fc2d48bf881fb2fe401f801517e21cac53a8e6b04f62f3c2b387ea80e739ac1388348807f005401f8bf9035100fe5f88015007e20dc5fc8ea900e62fec01c82c505f6216c29f81a5037e1f0c299819308160aa42af829915d62f341378b031d4e07ac0cf89430c5e237407e88f6833f02ac2518c231d320934281846906ba03741aa419397e200fc00a885b0c4a20dc5fc8ea9033e2fe45f88015007e3aa429f87c3034a216c312883714ea36840c9419f98922b2c5818ea70632067a0f5c1af161500fe0f581ef037e00e417d83eb00c22fec5f8853302aa00d4624839f07b200fc1ce82c70736386a0f7c0150a7e2fc20f5c03917e22fec6b88533061a00d422c41ab926a0c5a0c9cc8305b62654442407397f2005401c83c3024501865fc8183002b01cc5fa8061002a064c2f841a3946615020c9cceb017d00565f88bf91552018400a85370d4d05f638b8b0310b2170c6d08d970cb501865fc8073002a01840398bf5002a33040be8015036214dc0f7417d8e2e3672030cbf1160602fc38b812716da1bc428f8bf50b5a2c9466081b114b614dc59e838d04ba05f405f86f117ea16b4592871717e233040d88a5b15ca1bf41a780610d0a1d043a884c682fb1aec2ad84c706321b0c2fe87410ea21592093c84306d903965fb85ed0706)) (q (ReplayFast.packedGroup 6 0x36646c18b9b1ce238342e3887f0062272c0ee854508220bdc72e81031bfe1e342b581d31c0e1e8c50f8a83046e371c7cb8ab51bd61c2c21988ab08ce10844609009028e2a1c05940bf802a06dc5fc8007001e2fc45fa80bf0b5a296c0be40a397e202a45fb897701462fe2054c015000e14ac5fd8427007205340548bf1000e10a41b740a985ea02fa049c4790f2a0afa003c00717f1019e14e885b1335001e08f8067164a003c52d85ad000e2fec00a805b0a122fc4214851f16da072c2978093024e04f40548bf70bda25dc4788ca10252019c0548bf711e200544bb8bf1000e17b428f8093027a29d40048b250b5a1bbc37081210c4623941a287430aee2e945a781a515f208fc1278855074a1cec33683c882530c640c9829d052e15945628697143618243d986e90ff6089c4e2846f0c9a0f22054c00f00ce2fc4003851f012604f42d68a5b023e10a402d8015039614bc0938b2517f604a42b2860902e224fc185806717e2001c28f809314ea005401c852f0b5a02a470a41938852072c4cd417183960a5c737413d8e4e13a41a14129802a2fc400384290a5e047c0e5829d1335049e09e857881532c945da88e10a7a3092049cbf100ce024c5fb88bf0151024e53a8bf1000e147c033803901262ed44708336823f1c5c5818067164a001c00a803917e229d40d7857701c60c2c2978b4d1c2a028a033cbf117ea019c04980070dbd02a65f8800701261b7a051cb6d19422fdc0048b030e2e210c3788271024e1d2c15a819701461e1c3c5865d0bfa187c2aa4093802a14bc01c82f31c29019e5f88034800f00542978bf100ce0a44049803917ea2fc40078bf914ea019c3958bb705fe216c3128e47002a38545fb897716d608e4650831914fe2fdc5b58ca1176e1cac312885b00122c0c1298837025225144d586ed163a1f0c3a785891a562abc445825f10f2001c39d40a593c227744c58dce81272fe40338bf110b62edc3958a75160607a46bd8c3317e5019e5fc8a7517e200540db8067164a024c0528bf712ee2dac65080a90f2e02fc0b88b41023d05c65fc806714ea2c94071411f964a29d438b86bb1266265c4d58615133502a600a897717f223c4592800f14b616b453a805b036e2fec5f88b030e2e047c07186bb16822d3c05480bf052e39bc30485650afe1dac67b8314815316b44948933132e26ac0cb86ad077d02965fc80150072385418586ba81272ed46ed40679e7e016c2a28e711b062fc40078b9b1b3200c472e89b11d36348c03389471836373401c8bf506c621fc4e581dd082239044a7870b086622ac5fd801505e6066470a8bf70f46064c7bc8dc71af23ee4541842117f22dac4bb8e21001229d40db901f2012238c46280a9174a029413b8473160228e44498a670f26372c6468135012634a400189e51aee07e4119824d099a300c16a81fb186a0c6c4b340a597ee1e8c7bc803906c6003c5fc805b0a8a39747388bf11736366480f8e0d0f1a051c4388ab5014a21d47c7886e81532fc401c8bf5002a0bcc0cc8e1517ee2fe45b589771942002453a847316022f3c2dd8a3914ce1e4c64688d30b2204d447c81710c86178451e8dd90cba0b3c054417197e22fdc5b58977194229d4007847302e22c0451c8a67191a24bc09a8655151a16844e089c70d4902a62d080a90b8906665fc820280cf016c2a28e711b062fc40078b9b1b3200c472e89b11d36348c43f89cb03ba104479f8e4100722fd417983630e1610cc4558015036e2fe45fd8509203e04b414b80670f2e357c8048e0d1f1e1e3417b8bef1b9a253c0d1819914ea2ed41f241999f720dc470a8bf71ef21e8c6928dc7143e314c7cb8a8311822ad4471819883a33dec6e341a597ee2dfc5f885ed00b600540e58bfb025a142414b8229169e09ca0ccca8703d640ec13d40a583c207c40d2841b03a24024440405b802a016c01c8bf10a5e02941798e15006902965f8800f192e2fd202dcbf917ee005402d852b17f6109c01c8bf1001e325c5fa82f50e2e2dac53a825d10be249c052889d12ee32845c482fb03320e4c1c88bcd0aa2368436b827e83332fc45fb8b6b14ea0974138889d192e2fd442f8b890c0e208c01c8d930ebe2984115837513aa1adc3118695054e168414541979356110c18c40a5802a14ac5fd842700722fd417a8717037a128c5f88bf716d625dc65082fb02be09ac05284d104c615440cc81971b421b5c1a88b1901ca0cd46c640b3a07621bc65b887503de172a052cbfb002a14ac12281bd0072109c25280b30912123417d83d9038e327475184ee80b72fc40078bf716d629d412e801512ee328402d8009037a0a0412c885f104602946458623113a2c0c38b82710d2a0cfc4458aa50cfa038c43c829313160b7c1ba8841103e1a443ec8780814b2fc45fb8b6b002a25dc650852f00720964179800f10be391c11c831905122fc45fb8b6b002a25dc65082590a5e003c42f803905e6391c11c83190c0e353c53a825d1712016c00488230a9a053c3978153092602943af8a61081a275435185a713c21abc18a8bc91116095a144cda116061c5c63c8a6e850300540de8bf117ee2dac4bb803904b232845c4805b0a5e0bcc42f8809051a09dc6d0889d16061c5c6cb827f863211e411c8ba10c421a2a13dc1a503a2106a138cba5025109765da8627144a) (ReplayFast.packedGroup 6 0xe5439580e1176e079426c8a750fca22e45d789bd09ca2f7418e803b00a207840998a9719a2229a0efcbf711261cac53c8a770cd634d466783cb0b0e07ba0e3c1c717ee25dc0e38bf701c2077c4da81e597f2224c5808a75146226f40f641df838e2fdc0e68950838f03840c18e1d131203840c181cd1c3a2f043958bf914ea235457d87af0132071a0e6c1df1462060c070805f039a2fda0efc0e1162e060c02f827d03d237140e68bf701c22fe45808a751126080c4de81ed136907366e28e1d04062fe20e5c92d0061060e5fc818317ee31ea04fc241143e2a0c21088e30f1a077c6e9809e8307060c5fc41c78f5e1cac5da800910b620ac31d8399148e20d20c1c0e100be060c0e38cc7188a053c70841c780be060c6e2820281c3017c07081c707220e4c613838717ee07340f38bf504fa072c46541c797ea07340f3872b164a341c5fa88cb039a079c070805f04fa071c5fb81eb03971cac5fa8b2503961d8c137829d0b5a29cc52d88150eae2b0c1bb8339114a07944108811199e083400a87d483d7079c02f815302aa071c5fa88cb01c22fd45928931150207ca0e3cbf5119607340f380e100be09f41f78c7f03d61d8c3958bf5164a071c5398815104e18dc4128633043615720f5c1e700be05543958bf5164a2fe43478a7483d3137446b41e797ea038402f81cb1196073443380670e2e37145928b51110e2fd42d68a5b127e17f40f389d283a329d46c441c790b60dda0a6cbf511962c9411f8d7281fb179407e872f198d03f653a8b250bca371434740e197ea017c5fc81831b8a331c3978a751b39027e0d48a930836371c2fa8f971a4207c2018c2410061017e02f8785013e1c5c1418a3118de2fda04fcb0913ed017e0e38bf71612164c23c805f029a31840708bf90e221bc441e889316fe32c44e887e70bc619ac36a8ab1156e0b2469a88cf0b1a1e74729883f136a1b4c1ca8b8d0c35017e0e3814d013e2fdc28c8a530c0e217c07e897300be1c5c5fc871116061bc45bf81d1110616145748c1308f208ac2d38c870b062c743548b850daa07720e3c14d01c2071c0a68bf91179071e70e8bed18ba2db45fc409f9612164c0708307029a07a407081c7013e38720f4cbf71ba211e43e98a610c0e316a0e3c0e1029a2c5c3d48acd16da2fe20a6c14d11aa2c242c980e1038e38745fb8dd116e232940fd41c7829a235480f81e903d5053658481c7029a1c5c53d8b0901c22fe40fd8203111e387441e89d0838f053480f81c703d707342f88f3f1612164c3228fb91c1a0d646c38e211b7639c47c780e10e2e1e345fc90090306242453a8e9b1b0a2d0c5d1837f1bba1c047bd89d10e6a374c120808912a60dc450f8a8311c623140d4841b0bea07ac0f88dbd150e2de455a8f971b8e2a4c6e68f270e12383c6cc41c78e2e05340e38bf8829b0384113814d013d089e0f481cb1c3a2fdc4bb8b711612164c2f1860509420e4c1c88bcd1cce233a0f4c1b11612164c07081e917ee37445b88ca503f72fe43788b6883d30c1c20a800d070a2f345fc81831935062e13a8d8a813f2c245fd84270a12072c0708307046a1c5c0c583ef070e07a427683e3013e2fe44ab8715080a13c43788a75180e0e345d18be308b6274467783470bb633ca0c5cbf716e2062a0a6cbb517f20b0453a87b3029903865fa80e1164a1c5c11440e197f607ec113841d17ee25dc0e68bf50e2e1744616899f168a2d0407041fb845e089c4bb81fb04f2099a117c22f17ea232a117c9ad17ee089c0e68bf5164a1c5c2d68a5b102a1bf445183190bfa09e43ef8cd90d0a092434f422b92e62dfc65e8bf708f2280c23d89870bd62e42114c8cb0d7a2fe2113c22717ea17c209ec5f5027a07c2113c485044e2fd4242816502ce2f9c0d78bf8844f2fd446589ad164a2fdc6e88b7112ee1f4c4238a610ff907ee3d78bb7115218a463a41f397ee25dc5b88bf5108e129c71e845f0b4a16ac6e885e3062a35bc3a941ef8b3211e43bb41e98ada38720f0c8fb137a0c52081ca1f0b9a040a0eec6b50701074628c88e88167381c05941c7976a32120dbcbfb068e1e3c092c12518f906b63ba8aa71715069632584da832729f40c941a39c1a39f20cfc789178503e613e8e891ad60a3c11781ad01f1062e584859303162fda0ccce25024d031e27284da8167067c6e382ab01650116063804483272c4447d89b30b1a29ba0c5ca211d4905365b686f10e2a2c44015814d055905f608a8c9082e32f34133414d8f6a248a08fc11f1ced051e6918e40827b4024543400b8766002a094c1ff19fd049e7598eaa823f3aec5bc82468207287c15587a303a102fe50f80b280630dc401840b386e22a0c02d40a987623dea051c70d10d1016e4718b2d00b5017679e818a80b706a40f58c408063287c4608a830352238c0f58c56802b2dfc5fc400f8b7207aa003c007002a14ac0078bfb002a001c21385091c99003e5fb8bf916d602a44bb800f176a07ca007c007002a2fec2138bf701462fe45b581b7015225dc295850900722fc47dc8ca1017e08d40188e211f1e016c3128e9b038e003c81990350d0e11846358265188605940b38ded09e61dba02dcbf117ee2fe40048a7504e207ea018c05d02be1842007d01f1ef200e400380150a5602a4051805b17e22fdc4bb8bf916d6328405f8363001e)))) (q (q (q (ReplayFast.packedGroup 6 0x2d4c40886031c06166456380ff01a9014e2978bf9000e2fec2138b6b000a2fd4580889309460134716897700a6055403986ed04ae064c687831f157e06845e6405392ee109c5fc83071636174c0768a7503de014c1ec403392a20e541c38bf911260c1c01984791a5a1ee43bb804f01a20f6c2fc832514c201ec0ef8adf0bba180c48d83190566275a03dc7ed05c635dc6b584e500de07e426181b68067095412b8ae115a600cc128823b0fcd01d63d2800680e70c1c44984790a0221441ec405388f21ee2002cbf90102001c0298073000a16b40538cf90e322c9411f40058086296c2d6804d00a600fc0038015037a09e42978479015a18242fe8e7b06320014448897710a62dac3dc8d2d009e03441268dbf16520804309807500f6240418b83d901ee281435040ad92ee010c2d68a5b00a61a7c0268479007e2dac2d883190d720ce4259880081032fe40218007009a01cc1c98391179a02b41ca8a5b00e616b4029803f000e06f413c8005112234246fd89df0c12214c0408851009e0934112812f164a152a056ccf9072a0e1c0298b6b14b616b405383191c95029e59287171a0d02066968d6480e71e94003404d800e1e9438b80430b42000c02981bd014e1e240cf878117f612c40978427010214bc026878900a6010c2d0847500e61e04003803f027204ec0cf80a70cfe061435c81810e8e12cc106881117ee33e40b28167092602b41f98b77097a27f457440ad95b20632039c053008601340cf8789014e168400186a1030a010c003801504f206f402984b117f6109c3c0812f08ea1d2427283ff00e5020634f8bfb0a1202e40e3407396de142405c81aa809b029c02185a1027604e4029803f01ca1e243bd847517f6020456c812b01ca014c2d0878917f60204183852f084e2c7c247848b000e1e0409781110ef612c45138155009a00fc13c88270c762fdc693807314761f4c250849315a200ec1a080cf089602b4751412b9332078c0c286b9135e07ca072cbf50f12014c2cd40a7800e29842978a5b14a62fd45f083071c3a0f6c5fb83f900e716840298bf9160226344498ad914361dec0c38914809b014c00381bd0a5e12ec60a8e3702ca059c38c8493033e1e7c0978bfb00e6029c530804c814f1e240218053159e283c4088ac90e8d013652d8a53009a0f5a039c6090c0e14241104053800e14bc045403f97f2010c01f80070a5e022c723864f0c4a33e451387190dad00fe5fc852f0086001c045823d17f6014c3128073014e2fdc5b580e5072a2c0c09f83190876013401f40e58a5e010c003808b17f6014c03980a717ee25dc0958625063210ec07282db09422fd209fcbf7106e1bb43c2874f112619bc33383c4814f0e1c716407397f601cc1c38e2c80e7029c183852f17ee01cc6c9839516d63282039cbf7028201ca053c053008618940038bf502a2296c75886590cca197c09f8141000e14bc588888f094e029c49088c919c62ddc1ca897c82a304fc0a0830b05f61472029c053028204fc0a8830b060e0bec28e8bf482a3001c67c816502ce124c5fd8e2d00a605040038cf902ca059c249852f17ee2dac6c989771afd014e0038cf902ca059c2498a270a5e010c11e8053000e2ccc513852f0086022c11e8a5b0b5a15942fe89ab08ea065a029cbf5060e2c0c0cb86ab0bfa252420a84a117ee2dac449805281170a7442d84ba807f2fdc4768bf504722b2c01f4043800e14bc00a8279037a08bc5fc808b17ee073427a8ca907de02445ef85750772139403680bd07aa010c23884b31606139c63284df122e19c467c87190e89022e04580ed9b2a2fe2045cbf9011614bc38b822f09ce224c5808b6b12ee29d410185bd1b3a31ca045c08b048a05445fc8b11045e005413c852f17ee073427a83ef123e02445ef8ce10aea0ee45fa86db017a11c40f2408b845e14bc273897717f22dac0a8890711260914588822f037a09e429788bb02b610041f483ef07ee1e742de81ed0f721f3472a8b7514d20c9c37688fb134a022c39c8c0317f60c7c07684711d22126c123415b91262c440ad83d8848f29341698450848b08bc18781b514990546117852f17f2393c0a881af17e908f6397871319f108d65fb8df71536278c53488070cf63a52117c38717ee08d41c88393045e309c2978b8117ea102c5e68b090e322edc21c8bf90406224c53a8b6b14ca094c3348ccb164631c44c5415b82b60ac45a541ef91aa07ba11ac391072608bc5e685f0845f14bc3ef408b8b32199c04540f597121eea04ecd0301ea29b2043c087013908ae14987a083973cfc4a0834b1c3e26843be8ddd0e6a06640e54229802a001a0ccc3311c421e340cc422795063e5c2108ab50279086e5158d3e827b37ac46281a9027a026a0fdd0091a06016a0f6c3f907de07b45fb41f389662fda0f8c01503721bfa0f7cbf7144207b65fc8893199107ae72e89410696387c4d08e211c1a1e34712823c83d32edc48641e781e226c400a8e5c8197010406541e587de03420f0c72f1ab107365fb83ef0e3d071e1268b28834714245fd4183925a354c70340e19c42068a05fc241017d026e20d85370135028e6e6805f814633ec6e34015802a14bc299853717f216ec5c988d911a633ba00ac183038e0e1c5fc86df17ee224c5808bfb0a1200540e6805f072209f41c98757184e) (ReplayFast.packedGroup 6 0x2fe2000c63b005606fc13c8c43053628340b2800502ce14cc4ab80150c4e18e40ec8a11142e2fd4183803917ee0fbc04884570fee2c345fc804f0572043447d867b09f62d7c6f68bfb0a1e127403f800100962c0c036831480ff029c271807f039208646698317010e02540db844d08da26da036c575045900e65fc8bf50c7600ac0df8279188628340b28167002a189c31c81d9142a281447d8bfb00720fbc04884570bf2152416280a709c6072410384e5189e0e3a01cc02b037e18ec6a180270c4e285c0ec8639000a284447d8b6b16be09e4621829d0a6601b450a8a05015a02c418a8217026a278c4d587810b4211e401c8b0314de012460740399442235401c8c8116022dac53a8c0f0c9600e446a827903da17e2058c88b17fe270c40d40ad97ee277c36c402b8056284450a86270c6a2fe400280ad0312303c1f78279009d02b65fc86350056284450a8a1703120fbc31d863911f62d5c5e382790a6606c448882670572059c0b28456814f14cc13c8170805700145088a170c6a18e4015863b000a09e4299826702ca059c0d880150c4e0fcc5088a170122115c5ea8cdb057235845fc402b97ee148c5fc4027804e2724003402797f62fe40028bbb004e00ac0038c0f050e217442d863b015a059c01d8ad10b5e02c41f780a7133102c6002831d177626240138bf707a22dac0c887ef11f6271c5af402b80562fdc1e881910e3604843e08b568057001c1438d7108ae14cc01540658b1a0f2a015c02b12a22fda015c989015a001c1f78b0d0122298403280070122009c304802b05c231dc5fd402b815a001c58680d9038202c461f848b005502c60568bbb17f21cac0aa8a75090e235458084b115ed01960698bb511aa3462015c091002a249460f8dec804f217405887c1004e281c30c802a804f009c5fb80b10f861f0438d402781621f0c3e0871b0162001c5fc87af012206fc143857107de1f0c3e0885d1a1a2fd442d863b177602b452986190d3a1a8c2b385af00ca00045fd84a31ae2115c189807f004e234406582d9062e16fc06280bb077902c600289890172217431d885b000a2eec00381b1002a02b4529869d0b5e02c4351898907de02445fc803500822fec6b88457086a336c26740b997ee07a45fc40b182ae2b42056c0ad060e2fd400383d317f634340da8d90815b2fec304830f07a60c4400384e31ae22402053c0d70d660332052c3ef00cb00ec14380911cb224da011c01b0042008c03240a394ea03d204cc15f02c23b02045c989113a084a040d01f0279018e02c806301ad01ee5c4856116b901e680f813c80eb14dc5db8c9a80e71afc05e8b9480df2fdc27c81fd01de0ee2036c7190e26099201fce5d007d01ae1dc804f00da2efa029c6250b9d00d613c8e17019900ce8198c53026e03e2002c033176e2fe40028a7480332b3c4d4861706310016019800500322fe4003852f0e2e254440b8bf51c3a038c58e8b23160215a473589770872159c04c8163199e20b405286d3006901363238659133100d64bb81348067001c00a8b33037a14bc38b84bb053a006413c803317f200d4272804d000630b42d0878917ea1e04097889309b213442668b6b14ea0d1c0358cd0809b139458183951126133453a822303f100d65fc80190069010e696804e806b29d4581851480672fe401a8032807f371c08f80a2806700640028033000e14bc38b84bb053a010c4bb820316d629d46ce8bf5136a12843dc87cd12ea29d45b58893160233240b1851b1a6a16841258195133100d6002871717f200d418582f317ea2c9435e403597f2001c1f980050a5e0f641014033800e00545998cf9000a09e465483ef01222f7c03b8033019a00a40ba816902d6046c08c4033806a001c1f783870a5e2ccc38b84bb053a010c6708e1d07ba0c2c5fa8a610b822c942d685fd127d00660028007002a06f413c8bf7070e13d465483ef01222f7c0e684e5077201b405e8317009e00cc06b80410032137c67c8b3300ee05a40b5811b023100ce003801504f22fdc5ef81bd09ea0e1c1f78091077201b40e680bd062e03ec019803f000a013c02186b3150a02c46548bf900a62f04313804d00f200bc06184e50a5e022c38b89490cd2266430487cb19ce30746138af30eba1d02029c043000e2fdc1f7801504f202445ef81bd09ea0e1c1dc806d039a02f418b804f0c4e32a427280050a5e33e425d829d0e2e25244cc86090f96309c3a0875d1ab5013600383ef070e010c2978bf50d12013439884ba809b00145e08d66807f001c5fb8387039a2fe405883ef09ea02441dc80bd000a010c2978ce11c3a0f74185803f082e0b440a282cc807f104c0838d7b097500ce5fb81bd0a5e068c2294005800e00540de8279007e00145fb838709ea0fbc6df809117be12cc0e6806f1c8900160028bf5006612a4029403397f200145fa8bfb084e14bc5808307009a00fc0038015037a09e4748839107262dac5e6807519f200cc58d4053800a2fd418380070a5e014c08e8d27021a0e441c98bcd12a233e2029cbf9000a2fd45fd84270a5e2c04183804d007e001c00a81bd04f2014c1c88393179a33e458d807516d600ca029c0530216001c087852f17f206f45fd8b6b000a2fd45808893060e013401f82790086327c4bb8e2d12ae062c039872b02aa095c730819314de)) (q (ReplayFast.packedGroup 6 0x9e40d887651b320a6c1478e211b0e06640f58e25015a0224028864f0c96365c2a184db177213943c381f9201213ec19481ca80a3001c13c82671bd23a6c7dc8bf70122007c38b800501962c0c7bd80290bf20bcc5318a6f1e4e01dc0898323201208545b2809e808f06c440880c71ad100a672e8e9b003e38341ac834b000e2e046cc83310efa37a414b81eb033222ac7bd800514ea1c5c044819b1c42389413c82671f7215145fb80910f1a032c5818d850bf20334537802917ce01dc0899009042a28b45b283711ce22fbc11b8a1f00ba2a0c7cb8ab500f1010653a8b03176a285433e403b97ee032c53a8b0300762ed450a867c8077001c4da89ff17ea0c2c2cb40338efa02b43b888ae803f00145fc801f0a6e023c0038bf7176a27fc4ce8c5f17ea001c07e401f97f2023c01d800717ee02441f786bf0cf60a1c00a8033008201cc0d8801e8077001c01d8a750fd606fc02f81d50a420a1c1368105002a2fdc80480b11d3600cc0238f27008239747bd854501720a643cb828f06e6366408b8e1f040616ec4d08fb91196234c46c8ddd1e7e02b403d8f8f1a7209047388e0706e226c450f8d2315062a4c6e48080807705ec019c0151cba001c1438bf70122023c7bd8bf920122c0453a80511f720fbc0a180cf00761cbc0a481e11cd61b341d58e21061624ac46c8e3117ea3cfc1d989ff1b32298420480d901722fec80f826104b6148401a8e1f1d3601bc04d89a1015a37742a2803317f219ec0398b950d7e35a414280f30aea2e3c3f8817702de1302019c7eb00f6083c1168e71103215d447f88f313620eec7938f551a4601c469c8a93006602ca01dc00717ee02441f780cf02862fe453a801500760a1c0478e9f061624ac46588d311b238c453080350172026c09883210e6e016c258867b172a1afc0d884cf171e00bc1a980af183a01f4509860900a62c3a02dcbf91602001c0288bf70286023c53a8e9f12560fbc7188a61012200d404d901f17f6005472e8d9912820d2c18589ff0a42033c06c88cb17ea102479f88d911a63ee480482871ef61fac03d805b037e017c7388d7d1c3e3a6c1368545051e26c46ee80ad1a46045c720822d11fe29b47938a930165026e53a8e9f11a638146aa405f94ea2c042b4881d1cd6159a02dc7eb0f2e15a42b3405197f2080a01dcbf914ea001c01d828717ee024404783ef126e035c028800702962fd446585ba80a338841018e9f1f720c2c49588cb11a60f641ef8d9917ea298406c8409002a250470f81291f1e39740a98b150a421c2c4d080510b5e016c42f86b680b72fdc18e80b906e6054c00a8e5d1e7e001c1f782870122023c7bd8e710a8a06c402f89b120120ae4208867b08661cd43f582410ace0dc474d8d23125a287c5418bfb203e071402d408f97ee2fe404781bf014a29d4580809b0ad2159c40e86508137023c0df8bf7000e2fe400a82870ae2151405290090122397453a8f7b1d3602c406d80f71bbe2f6c25b8d99051e041406582031d3e387c7dc830b1196234c46c89a1015a14845fa8f3f0ac237747c78e711362348c496809d17ee2fe400a808f037e029453a80f71bbe3a7c4658f3f1d3602c472e800717b6366470f89a11bba3dec2a288d911a6158473889b11a4624b41018f8f17ea0a1c06d83cd0a4202b47dc80cb096e041414787f7201202440e1811501360e5c6a28bfb203e06747d180bf038a034c212409d88ae00ec02880d706e62fec80f809d017d03de0a7815308ad036e0038265173a07840a982031c1502960038537176e01d45ce815308ad023e5fc8bf7011e005458080070f2e03e40a580f717e9023e5fb8bf9002a29d41c4838501f224dc07d8e9f11962fd40478c27053a001c42d8676811f2fdc5fc82031f1e0e141c480db1326005472e8e21076635f47dc8e710a8a22548048a75000e3dec05c81b1184e01d44888e9f0cd207c404788cb11a6407c22b803b15ba01443f98d991a060dcc2d780a51c3e26644d886250c42104474d834308661cd46918089017d03ee0038537176e311207cc3851326001c22b86530dfe336c29b8bb71739036e00389931712028c06d8a2f0a6e19ec0f88c4508ad03de395897881eb37fc3c6896a804f2fe453a80270e42367a013c027000e2f0446a8b0917f229d407b897f18ce03b43c9843918c62dac44985bd148a0b7453a8bc10e42303459188d515f6001c6078d010202075c54a80f5177103de5e08007004e1c845fc8a75181a2c8c46a8afb16122fdc4c480611026340407b8a2916ce0cba07bc1d712262ee207ac2790bf103be70683591b0e1e3471087011d662d1a024c279009100e601c83b681cb0474084810c813706e400a809a80d701ac00281a88167001405940e387e607b206ac0150391027604e800681a7288c00340739aca01ca068ca6517f1033e13c80d681970fbc00340a3976e028a062c99305d5030e5da8d60817b0054627405f802a307a02ec05f00b902ee00a88cc8173005475040b1802a39741a583b31c863882056c9a10efa0d92053c9df13c211e40ee8b1d02fd026e13b817c812b38340cc406b80d6026a043ca6114160f6a03fcbcd1419005600a800680db0054003406b800a17d2025cbfb08c60d1c0928454803f023469b401b9876006c00f867280730234035402b94a62a9a000c001035e) (ReplayFast.packedGroup 6 0x2c8c58e901f0e2e29d4581820317ee001c01d891303623ee400a80911cba032c7bd805f105a1fac33d8b671ad201a445684e50e92137c3b08d85009e03bc6818089201202fa007c01f002a397473881b100a6151479f814717ee00bc0038bf50406007c002803b1f1e1c5c581891314de00540d88f3f006e3ee472e878d019629d47068f7b001e3c9c1b18e070336006c29b8bb7175a2e945d58d411bd200a47108d99053a25c471281991766065c5f78543111e373450f8041007a2a0c210807880372fdc017800717ea080c00f803b1f1e1c5c581891314de06c400a85451ce23cfc01b8fb91cba1e3453a8e0d14aa19f41d58bfb11fe01045b28a1f15060144210801d0036366451683311362348c6e68bef18360bdc0708d850ece1d843b986a10cc6149a007c01f007600542a28e71005e3cfc5fa803704063ee472e8717160638340038f7b17ee06c44898a6f1f1e00842058d9900120cc44d88a8b1a46066c54981031506108400e8537176e2e945d58de900523884070829d12e2389460d8bb319da00fc6dc8543035a0e9c437843710ea003c03540219ce200bc101801f002a397438b8e0d06b2001c5fb804714aa00844d881e71b0e36143b080850a4d00860038bf7000a032c00f8091040600bc0238bfb005a407c5fa8f8f0e2e2c0c4898a6f0a8a3cfc7dc8f7b1516348c0cd8a9302062a0c210813d004200f2029c7171c1a0d6400389b103ce361c6c28bab010a087452a401b97ea102c00d405183622dbc01184e5079d01060488231011a2e5c1e7401d84063ee40028f7b203e04f401e801d004300840fd403d86462d946e4402f9e7e2fd400f8e0d06b2005472e834b0e2e001c185830918be0bcc18188b91af63c9c74d827903762eac6c389a10066377469c802f000e0c2c6bd827917ee00545fa82030e2e22e429b83091c220c0c0dd8c6900ee0854134402f9ce200bc4d88050806f080c00a800717ee1c5c53a8b0314c201245fa8037007a0c2c1848303117235ec29b8c6904f206ec1348e1100ee085201ecbf71606001453a820314c200dc06580470cfa0314180403797ee007c5818a7504062984024803b002a1c5c0658007006e3614017804707be0f6c52a83ab0362264c5fd8a61012209e42948521005a014c0fe8b970cf60de415e87850eba1d640208660806f007c002803b002a151470683591cba0d2c6be8e7117ee2c0c53a820314c201247dc8af1000e1c5c7bd81e7082210cc39a803d006e14dc5db8bad174a2e046f48e9b1f1e0a746918a4b1c8e022480f8a951d7a150c8048030806f001c00f8005040600f400a85451c1a0d6472e834b1afa39c40f3841115e210cc5fb8b0314ea2984024873517ea3ee4048871701963dec52a867d075619a40d88bfb203e2c8c1ef83db018a3e3c03082790a52148401b820317ee2c0c53a8a6100922fd433480cb000e0f6c29085290cfa03145fd801503621c5c1d5809100820154075835500b2033a01bcd991736292c3c18dff011200b402981fd172e0e5c01b90091f4636f405f402f800e007c0028203002a38341ac8e5d069635f47388bf7160629d40248f3f17ea3ee457880910e2e3dec185830905e60c0c45c8d7b1e4e194c29b8e9b203e16542118b9f1702384413c8ddd14de38846c38d991f1e044c39a8d3916ca0c8c71289b120122a2c04f402d84f2018c1aa802f005a033a020c299015609e45308053100a11a428780dd0d0202d201ecbf7003e2c0c0028a7504062984024803d1c1a03c4738800703ce00542a283591cba0d2c6be841115e210cc39a8f3f1e4e34e4028867d11b21c5c7358bf50cd23ee404880cb1ef60f6c7c78a6114ea2c0c33e80c517f62fd43348717075638341ac8e5d069635f457884330e6a1514738800704f206c42948521009e014c0fe8b970cf61254020405397ea09340ce850a80a32fdc00f8b0314ea080c0248f3f17ea005470680071ef614dc5db8b811d36366413c81b1133a2a2c40483891f1e407c7108e2500a1012638b86cd0b2e0c2c023403d803e001400a8e0d06b239741a58d7d15e21514738800703ce10442198a6104063ee45fb80910e2e032c53a8b031ef62fd439a82f3008e295433e83ab17f62c7459183df018a3e3c1c4838500c209e40d8804917aa00f408988db16de13941c58a4b008220e43a640478a6e17ea01dca75160600ec29b867d142a007c0028a75160600ec29b8007008e014c37384e504f206c46b487eb00b9011e002803b0a6e2fdc53a801f1606001c38b86cd00da016c2a28e0d06b239741a58d7d1ce22bc40488f8f1f72032c7bd8d8503ce10442198735008e13943738279036235a43f5805d83b237f2023c0070a8a29d4581804110421fac13c85f9008d010670680071b0a079c0368e5d0e2e29d458186cd1e7e407c52a8e9b04f2348c2fc808914de1d240cd87890ec2191410f804080b7001401d853714ea2c0c33e889d03b60c02029c64f0349010660d8a1f1b9a0174113403b803e1c5c0028a75160638341ac80071ef62fdc01d80151cba02441a580411f720e241c28f8f00a62fdc00f8005000e02440658a751606016c5db88210fd6189413c85f9008d016e18580411f1e007c00a8007160600a4327864b0c42136c3738d3480a735ec33e86cf0b2e3a6c5c08de9175a2fec80f8bf51e7e))) (q (q (ReplayFast.packedGroup 6 0x2dac03b84e50176340c00c8017003a00fc004871701da06c413c8bb7174a09a414e800b08f2271c4e0809300f5002e00380010056005400e8019007e36640f5878d1c4238341ac8d171c4a2fe45b5807709ca02ec68180171712008472e8bb71d362fbc0e98279036209a403a800b0766268421988ab17f629d43c9901f0a1e3e3c3d1846312ee03b4449900910a234b44da8d77074608c412682051ef20c8c16a844d1c0e11f40184025806e2ebc0258025000e2fe44bb8055007e058c38b80ed036209e44ef847913c627042d080e9101e326c1348481053a00bc6aa402590a234b44da8d77074609347bc82d500a22a74240820504dd005e00380010056007471080151cba002c1d9878d1c1a0d6468b89a1007e36640f584331c4a3e3c0b187a317f22dac03b84e512ee29d43c980ed112615140d882792012017402c80531d3609a404a88ab004a001c000827903622fe453a8b6b00ee13944bb805d04d20a7402c8015007e3e3c00e87170f4603b44ef84790f2216840cf8ad715aa013400b83a3136900964288d2d0c3626d46bb82b7074608c410587911ef221e440081a7064639c45f78601048236140e987c906e208dc7038447007a040c1d78a83151201b418380868033001c3d18bf914ea1e4c5b5807709ca02ec2318d0312ee2c04449801d1c42005472e800b076606c413c8f8f003214dc29985210a522f4c035867d00be407c6be8bfb119623644698e9b1e7e37742198735005a33746a58c9107620ea416a819d05dd006600080071f1e1e8c5fc8a750f262dac03b84e50176118c681897701da224c0d88279003205540a9814f1c222fec01f806702e605ec5938777004a11e451685a1009900660038bf916d625dc53a8793160203b40d88c9b031e01d442d807100ba19a4410805f196a01240308801195a01fc4e68018805b00ac33e90091ef200b473a806f12063ada01fc007007e2e02026c0071ef200745fc8a750e2e36747108d9903fe01443818d85009a0d9a028c02b002a397400e8e210766268480f871717f229d400585450f1a4024759841108661cd40188089024e00840398e9a809300040038533060e2fe45b58893002a06c413c801113fe0e8c024804509ca1fc4119826f05c6118c1048205150a0d1a024c007002a06c413c8091074207f2022c001000e10541c48bcc803b001c3d280070452003c4bb8b0917f2058c53a8b6b1126007c3c9801d04f206c414b805117561c5c1368b9f004e016c02c83ab02b2057429085291a6a2fec0ce831f025a0c4c16b80571539007e007801f00e100fe024803f17f20112024cbf7001e00042058c48808b2edc4bb8055003d00fe5fc8007176e0c1c4bb80550f861f045fd8a7516d6012403480590a1e06fc67884a30816179469a8061007e0b6416a81f5026611c41e58bcf16e500fe01f80a1008901fe5db80550f861f0469a81f500ca04ca030cbb712ee01543e187c11a6a2dac53a801680930004183847f1a8234d400b40058056060c002403b9ae22fea01cc007036201fa015cfb900032ed40004027804e001a000cbf9000229d446a8b030cf9009e14b80990ced0006003802717ee2354529800118cd009e46a802717ea00ec5fc4027800e26240138279002a06c43fb809111aa01841f78bf90b762b6c6218307069e2834009853300020a3c14d871902ce32b46338a47143231bc5888a6f08ae3464514821b01ca00e433d84fb180e0cac0158e030d821ae42a082ae8057001c5fc8b11004e23542dd8adb0e2a262452381b104f2310c14e88fb0092025c2a084190d8200ac3cc899880c32fe400382f3004e0ff44c4809111aa06c413c8a750b760184621834f141a004c299800102ce12046568a190012115c0418bfb05e2139406a8bcc8107001c13c82b1143a28a40eb87e2810302ec6488463049a08141b5407d800e19ec6b28b6b076901ee50789b90b42029c2e24017800e2fe458080e28027001c0098017037201fa03cc989000e2fb42998977001d01de5fc8a75196100ee53a89e88023001c0088017061e2f9a01bcb2503a1009e0038027000200da002c0050075009e002802680e700140514071800a07a2037c005017d00c6002803080db001403c4061800a0182035c005060101a6002812280c700143f5405d800a182a02dc005018101660028c6280ab00144864053800a2d62024c00516bd008672e8e710a8a0082014ca890052090a022c455010601141ab404781523de200dc1b1003500fe0738e82806f00dc5fc403b801e3e3c3d180be806f001400780271042030a016cf5511ea00b201ac53704d100be0ec81cf0d3900b67aa88f3046900a62878a36804326c407a400f801e2fe200fcd7b0f821f0c69a401d800e09e40d8829700361b340b0826c8037001c29b8b9e801f29d400f8b03000e2fdc38b803b002a080c01b800f0b522c943668597009214dc1858279001a27fc1c28f8f005237a43b28b81053a2fac2e08c6d0cc6197c30182110ab5003e01b8203000e2fdc00f80050076024438b80cb14ea2c0c5fa802f001e2e2400d85370cfa007420580c50601007606f808b04560dd200dcd4117da217c30384e10b9e29bc2cc8034801f001c13c801f002a151470683591cba0d2c6be8e7115e206c4029841108661cd47c7800f1d362edc00f800514aa) (ReplayFast.packedGroup 4 0x1c5c5fc800f16d629d4580851501a213940048537000e00044bb8bf9112600540d8827916d60014001847910a234b44da804f074605e2004c007001e2fe453a8b010a2a25dc5b580d1112609e400280031ab239ac02a88d90c1e11e44288d2d137628e402740058002001c002800f0a6606c413c830717ee0044022826f002a02441f78bf914ea2c0438b8075001219ec6858023017a0934104820500162fe45808a750aea01f406480b717f62ebc226400b8fe2118c5fd8baf06d500260008007000a003c1838bf70a66004402281b100ea2fe453a800d0072018c3e187c11a6a0024444806506290026000800717f229d40d88005001e14cc38b830717ee0044022801500ea2c045fd8baf001a00e403c805d0a1e09e41378d3305c613940404005800e2fe453a879316d601dc27280bb08c6340c4bb8b011126007471080151cba0ecc2a281b104f21e3480487a30032383438b83591a2e26847c780090a6e14cc290852917a613dc035801f0cfa39ac80f8bfb1e7e39c474d88d9006626c46ee8d23005a390404880411922352400281f7033a0b5402383a905dd0026003800100323e3c3c6801d1c4238341ac8d170e2e1e8c5fc8b6b00ee139405d8d0312ee29d43c98b01112600540d88279007e366471280170a1e2fec012800717f2)) (q (ReplayFast.packedGroup 3 0x2fe44788a7517a621ec017816d0e86085c661400997f2001c00281b104f200d45928a548003000400380090362004c2998a0d02ce12145f34009836200246a1801b0e2e002c002801b1966009c5fc400b80162fe2004c005164a001c002800317ee00240d88a5b0b5a09e4621829d141a1c644bb8c6d025e120423e80290299002e53a8b0315e500262f8800597ea000e005800717f22fdc5b580090a662c5c13c8005112600345fb8005000603b423c400d90a221e4021400b8002001c0048533000a0c34708803b0002001c00483070a6600340088039000a0c34708804504f20fbc048804f17f606cc27284de8013) (ReplayFast.packedGroup 2 0xbf9000a17940038003170214dc5ed80010e5e2fe40028a7516061b32001c007000a000413c81b100060a7401a86770e5e2fe453a8b030d99000e0008009000e000c0028a5b0002003c4bb81b1052e2c942d6800b000a1cbc0008bf914ea3672005cc9b00ea))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80840008020000000a00080000000000000100840000008a0000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80840008020000000a00080000000000000100840000008a0000004000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80840008020000000a00080000000000000100840000008a0000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 53, 55, 59, 86, 91, 100, 159, 173, 175, 205, 215, 230, 235, 243] 0x80840008020000000a00080000000000000100840000008a0000004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
