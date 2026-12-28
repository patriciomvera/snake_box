import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xde1a433827) (leaf 0x131832))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1622b41882d)) (.fork (leaf 0x16e2bc548a7) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e23bc678af)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x123896)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1de1bc35867) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xb4561234)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xeb5cf252)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ee3646b857)) (.fork (leaf 0xf61bc3582b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ba3544e895)) (leaf 0x1da2c4568a5))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1f23d4798d5)) (.fork (leaf 0x15e2444788b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xdfdb824c)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e6394718c3)) (.fork (leaf 0x1ea1d432835) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xc4d82302)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x11620c05803)) (.fork (leaf 0x17a2844e81d) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xce19431823) (leaf 0x12e82c)) (leaf 0x1be33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 16 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 13 5 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 5 7 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ba3646a895)) (.fork (leaf 0xe21a433829) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0xee1cc2b853)) (.fork (leaf 0x15e2b45588b) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f63dc798d3)) (.fork (leaf 0x11e23445883) (leaf 0x141852))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x12581a)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1e61cc29833) (leaf 0x13a844))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xbd5732e4)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x7)) (.fork (leaf 0x1b62744d893) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xf1ddc256)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b235464859)) (.fork (leaf 0xda1ac3282d) (leaf 0x114e22442))) (.fork (.fork (leaf 0x102139) (leaf 0x1be35c678c7)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16626c49883) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1288a0)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1021e43a869) (leaf 0x13e84c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x121812)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x4207c0e81b)) (.fork (leaf 0x16629451883) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xff5f725e)) (leaf 0x1c2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(inc h 18 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1b635c698c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x107607262))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x20230440841)) (.fork (leaf 0x1722a452889) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x18624c41803) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xd65a5348)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1021c434851) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xb8569236)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1422644a889) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xee5d5254)) (leaf 0x19a32c4684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x17e2dc578a7)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f23d4728d5)) (.fork (leaf 0x16224446889) (leaf 0x146685286))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xe2dbe24e)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1ca38c628a5)) (.fork (leaf 0xee1cc2b837) (leaf 0x12de54278))) (.fork (.fork (leaf 0xca13424845) (leaf 0xc8589310)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xfc5f13e0)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 17 6 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 14 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 6 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 21 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf21a432849) (leaf 0x10d613266))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x2023e440879)) (.fork (leaf 0x1131ab) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1f63cc59873)) (.fork (leaf 0x19a2b44688b) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xdcdb2362)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1be36c6785f)) (.fork (leaf 0xf21d439835) (leaf 0x126e46274))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xc157b2f4)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x72064)) (.fork (leaf 0x17a2844e89b) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xf5de4258)) (leaf 0x1a233c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1be3746d89b)) (.fork (leaf 0x10616d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ea3cc728e3)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1aa2744c895) (leaf 0x14685c))) (.fork (.fork (leaf 0xc214426849) (leaf 0xe7dc8250)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x102a03) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x122894)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xea1941a825)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1025fd260)) (leaf 0x1c234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 111 [109, 103, 47] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 4 7 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 19 7 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 15 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b635469893)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x105e04406))) (.fork (.fork (leaf 0x720d419815) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1622a453889) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x2023c4778ed)) (.fork (leaf 0x12622c41803) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xd55a3246)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1de1bc3382f) (leaf 0x11de34270))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xb6565234)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13225c4a889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xed5d3254)) (leaf 0x1a23346588d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1be35c4b857)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ba36c4e89b)) (leaf 0x1da2b45282d))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x12223c46889) (leaf 0x145683286))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xe0dba24c)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x1d2394718a5)) (.fork (leaf 0xf21dc33857) (leaf 0x12be50278))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xc6d8623e)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x12222408809)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xe619431823) (leaf 0xfb5ef3dc)) (leaf 0x1be33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 10 5 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 17 4 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 13 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 6 4 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 21 4 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1d21e434867) (leaf 0x133836))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0xde1ac33863)) (.fork (leaf 0x1762bc558a3) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ee3cc69873)) (.fork (leaf 0x15626c45883) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xdbdb035e)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x125643484))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xbf57723a)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x5702e)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xf3de0258)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1f23644c859)) (.fork (leaf 0xda1ac2682d) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ba36c6a8d3)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1141f7)) (.fork (leaf 0x16a2744a893) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xe6dc6250)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1f23a4728c9)) (.fork (leaf 0xfe1ec3583b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xce595242)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1422741081d)) (.fork (leaf 0x1c62ac51883) (leaf 0x151872))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x1005f93f0)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 19 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 108 [124, 76, 44] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 15 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(prev h 22 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e635c69893)) (.fork (leaf 0xd219c32849) (leaf 0x10960b264))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0xa213c2684b)) (.fork (leaf 0x1d22e454889) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1f63d4798e3)) (.fork (leaf 0x19224444809) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xd85a9248)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1e61ec39853) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xba56d236)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x2023e478881)) (.fork (leaf 0x1b22844c889) (leaf 0x14a864))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x12b8a6)) (leaf 0x1da3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1c23646a8c9)) (.fork (leaf 0xe21b43584d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1f63cc5d8b3)) (leaf 0x1622bc558a7))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1a22c448889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe3dc024e)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1ee1dc33857) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x105145) (leaf 0xca58d240)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x7a0d40e815)) (.fork (leaf 0x1422744c821) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x12f8ae)) (leaf 0x1c2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 14 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(inc h 7 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xf61bc3686b) (leaf 0x10e615266))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ba3344e88d)) (leaf 0x17a2b45588d))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x19a2b44e88d) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x12689c)) (leaf 0x2023045c8a1)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x2023846f8d1)) (.fork (leaf 0x1ea1d439865) (leaf 0x128649276))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xc357f23c)) (leaf 0x16a2944a835))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x2402803004003004)) (.fork (leaf 0x13a26c4a81d) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xf7de825a)) (leaf 0x1be3446784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1f637c6d8cb)) (.fork (leaf 0xe21bc3382f) (leaf 0x1378be))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xb255d2b8)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1aa2d44a815) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xe95cb252)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1da394668ad)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13666527e))) (.fork (.fork (leaf 0xb212422809) (leaf 0xd1d9c336)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1035ff260)) (leaf 0x3a03c0700d119c32048050))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 86 [85, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 5 4 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 20 4 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 16 3 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 9 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 23 6 (by decide))⟩,(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b6354698c3)) (.fork (leaf 0xde19c23827) (leaf 0x105603262))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x7a0ec1a833)) (.fork (leaf 0x16e2bc53827) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1de33c5786f)) (.fork (leaf 0x2022043e861) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xd4da2246)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xde19c2782f) (leaf 0x138840))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xb5563234)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x10ea1b)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x148860))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x12a8a4)) (leaf 0x1b633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1be35c63857)) (.fork (leaf 0xf61ac3184b) (leaf 0x110619430))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1722dc4c897)) (leaf 0x1da2f4588ad))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1438d6))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xe05b924c)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1da3a4728e3)) (.fork (leaf 0xf21dc39857) (leaf 0x13c848))) (.fork (.fork (leaf 0xa611421803) (leaf 0x11f88e)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x14620c11803)) (.fork (leaf 0x17a2744a81d) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xd619431843) (leaf 0xfadee25c)) (leaf 0x1de33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(inc h 13 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 21 3 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1b235462895)) (.fork (leaf 0xf21a433849) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0xd219c32863)) (.fork (leaf 0x1762b4558a3) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x15623445883) (leaf 0x13d673282))) (.fork (.fork (leaf 0xda14426845) (leaf 0xdb5af24a)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ba3546685d)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x124e42274))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x11d80a)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x4e01c)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x12c828)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1f23646a859)) (.fork (leaf 0xfa1b43584d) (leaf 0x115623444))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1ba36c668cb)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x13a2644a893) (leaf 0x14585a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xe65c5250)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1e23a4728c9)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xcd593242)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1c629c51883) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xd219422825) (leaf 0xffdf825e)) (leaf 0x1c234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 15 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b635c69893)) (.fork (leaf 0xe21a433865) (leaf 0x1328b4))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0xde19c27847)) (.fork (leaf 0x1722c454889) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x13224444809) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x10114b) (leaf 0x124898)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1e61d439853) (leaf 0x1398c2))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xb956b236)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023fc60881)) (.fork (leaf 0x1b22644a889) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xeedd63aa)) (leaf 0x1a23346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1b235c6a899)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1722dc5a8b3)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16228448889) (leaf 0x144858))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe35bf24e)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1da3a472865)) (.fork (leaf 0xfe1dc33837) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x120890)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1822844e899) (leaf 0x14f86e))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xfcdf23e2)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 17 7 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 14 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 21 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d21a432849) (leaf 0x10de14266))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x2023fc4087f)) (.fork (leaf 0x17a2b4558a5) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x19a2744888d) (leaf 0x14167b284))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xdd5b3364)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x10d1df)) (.fork (leaf 0xfa1d439835) (leaf 0x13b846))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x11e88c)) (leaf 0x1722d44a835))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x2102202402803004)) (.fork (leaf 0x13a26c4a88d) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x12d8aa)) (leaf 0x1de37c688cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1f63746d89b)) (.fork (leaf 0xe21bc3584f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0xb155b2b4)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x129822)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1021f43a83d) (leaf 0x13f84e))) (.fork (.fork (leaf 0xd212423809) (leaf 0xd159b244)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0xee19c1b827)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x152874))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x102dfe260)) (leaf 0x1e234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e6354698c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0x106e06262))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1722d41c835)) (.fork (leaf 0x1d22a453889) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x2023c4778b1)) (.fork (leaf 0x18622c41803) (leaf 0x1408d0))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xd5da4246)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1021c437869) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x11b806)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1722644b889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xeddd4254)) (leaf 0x19a32c6284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x11161b434))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x17a2d4568a5)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1a224447889) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x12789e)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1da39471865)) (.fork (leaf 0xee1cc33857) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xca12422843) (leaf 0xc758730c)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x15222414809)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xfbdf03de)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 10 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 17 5 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 6 5 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 21 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1d21a433829) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xf61cc35863)) (.fork (leaf 0x1762bc5582b) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1f63cc71873)) (.fork (leaf 0x15a2744688b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xdc5b1360)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x126645274))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xc05792f0)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x6a054)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xf4de2258)) (leaf 0x3b06e0d019a3286208c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1101d9)) (.fork (leaf 0xda1942682d) (leaf 0x11762726c))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1be36c6b8d3)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xe75c7250)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1d239464869)) (.fork (leaf 0x1f61ec3983b) (leaf 0x13466127c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xcf597242)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xda19416825)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x1308b0)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 19 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 15 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e636c69893)) (.fork (leaf 0x1d21a433865) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x720d412815) (leaf 0xde1ac2784b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x19226444809) (leaf 0x13be70280))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xd95ab248)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1e61cc31853) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xbc5712e0)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xf0dda256)) (leaf 0x19a3144684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1c23646a859)) (.fork (leaf 0xfa1b435865) (leaf 0x114621440))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1da394668c5)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1f23dc798d7)) (.fork (leaf 0x13625449883) (leaf 0x14968b288))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xe45c124e)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1021e43b875) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xcb58f240)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1c22844e891) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xfedf625e)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 18 4 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 14 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xde1b43582b) (leaf 0x134838))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1de33c5788f)) (leaf 0x1da2b45582d))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x19a2744680d) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xdf5b724c)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x2023846c8a1)) (.fork (leaf 0xf21d432835) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xc3d802fe)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17a2744d81d) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xf8dea25a)) (leaf 0x1a233c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1f636c698cb)) (.fork (leaf 0xde1ac3384f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xb355f2bc)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x10f195) (leaf 0x1478de))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xea5cd252)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1021fc3b83f) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xd214424809) (leaf 0xd2d9e33a)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x153876))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x103e00260)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 13 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(prev h 5 5 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 20 6 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(inc h 16 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ae35469893)) (.fork (leaf 0xee1bc33863) (leaf 0x1318b2))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1622bc1882f)) (.fork (leaf 0x16e2bc538a3) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fe3bc678af)) (.fork (leaf 0x2022043e879) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xd45a1246)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xde1ac2782f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xb4d62234)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x12a824)) (leaf 0x1b633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b235c4b857)) (.fork (leaf 0xde1ac2582b) (leaf 0x110619268))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ea3545a895)) (leaf 0x17a2c45688d))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x19e2bc4888f) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xdfdb836e)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e6394718a3)) (.fork (leaf 0xf21dc39867) (leaf 0x12a64d498))) (.fork (.fork (leaf 0x9611421803) (leaf 0x11f80e)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x12620c09803)) (.fork (leaf 0x13a2544681d) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x12e8ac)) (leaf 0x1be33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 13 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 34 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1d21c434867) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x20238440861)) (.fork (leaf 0x15e2b45582b) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f63dc79873)) (.fork (leaf 0x13623445883) (leaf 0x1418d2))) (.fork (.fork (leaf 0xba14426845) (leaf 0x12589a)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ba3546689d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xbdd742e6)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x87)) (.fork (leaf 0x1b62744d88b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x10815d) (leaf 0xf25dd256)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1f23646a899)) (.fork (leaf 0x1da1b435865) (leaf 0x11562326a))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1a233c668cb)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xe214427849) (leaf 0xe5dc4250)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x121892)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1c629451883) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0xff5f73ec)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(inc h 18 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 15 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(prev h 22 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x10760740c))) (.fork (.fork (leaf 0xea0d419815) (leaf 0xda19426845)) (.fork (leaf 0x1d22a452889) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x18628c41803) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x124818)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1e61d439863) (leaf 0x139842))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xb8d6a236)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x2023fc78881)) (.fork (leaf 0x1722644a889) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xee5d53a8)) (leaf 0x1a23346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1622bc568ab)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1a224446889) (leaf 0x146685508))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xe2dbe37a)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ca38c62865)) (.fork (leaf 0xfe1dc33857) (leaf 0x13d84a))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x120810)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xba1340e80d)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xfcdf225c)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 17 6 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 14 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 21 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf21a432829) (leaf 0x10d613424))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x2023f44087d)) (.fork (leaf 0x17a2c4568ab) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x15a2744888d) (leaf 0x142854))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xdd5b324a)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0xfa1d439865) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x11e80c)) (leaf 0x1722d452835))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x79072)) (.fork (leaf 0x1422744d81d) (leaf 0x14c868))) (.fork (.fork (leaf 0x10aa13) (leaf 0x12d82a)) (leaf 0x1a233c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1f63746d8cb)) (.fork (leaf 0xe21bc35867) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xb0d5a2b2)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xe7dc838e)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1021f43a86d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xa212423809) (leaf 0xd0d9a244)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xde19c17827)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x1025fd3f8)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 20 0 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 15 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b635469853)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x106605262))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0xf61cc1d833)) (.fork (leaf 0x1722a453889) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x2023c4778d1)) (.fork (leaf 0x14622c41803) (leaf 0x140850))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xd55a3344)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x108a0f) (leaf 0x11e635270))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xb6d66234)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1422644b889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xed5d33a4)) (leaf 0x1a23346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ae31c4b857)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x11161b268))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1f636c5d89b)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ea3cc72875)) (.fork (leaf 0x14224447889) (leaf 0x145683504))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xe0dba372)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1d239471865)) (.fork (leaf 0xfe1dc39857) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xc758723e)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1322240c809)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14e86c))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xfbdf025c)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(prev h 10 5 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 17 4 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 13 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 6 5 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 21 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1d21a433849) (leaf 0x10c611266))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0xee1cc33863)) (.fork (leaf 0x1762bc5588b) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1f63cc718b3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13e675282))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xdc5b124a)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x125e44274))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xbfd782ee)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x6704e)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xf45e1258)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0xfa1b43282d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1ea3cc6a8d3)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1aa2744a893) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xe214427811) (leaf 0xe6dc638a)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1f23a4728a9)) (.fork (leaf 0xf61cc3583b) (leaf 0x133e604be))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xced96242)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x7a0d416825)) (.fork (leaf 0x1c62cc51883) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x130830)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 12 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 19 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 15 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e636c698c3)) (.fork (leaf 0xd219c32829) (leaf 0x10960b414))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0xda1ac2684b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1f63d479873)) (.fork (leaf 0x15226444809) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xd8daa248)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1e61ec39833) (leaf 0x12263d272))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xbbd702de)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x2023c460881)) (.fork (leaf 0x1b22e44c889) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xf05d9256)) (leaf 0x1da3346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1c23646a899)) (.fork (leaf 0xe21b43582d) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ba354668c5)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ea3545a875)) (.fork (leaf 0x340580a012223846010) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xe3dc037e)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x106a0b) (leaf 0x13065927a))) (.fork (.fork (leaf 0x107145) (leaf 0xcad8e240)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x13a2540e815)) (.fork (leaf 0x1822844e891) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xfe5f525e)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 18 3 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 14 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(inc h 7 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1be3646b857)) (.fork (leaf 0xde1b43584b) (leaf 0x10e615428))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1da3345688d)) (leaf 0x1da2f4568ab))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x15a2744680d) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xdedb624c)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x2023846c8d1)) (.fork (leaf 0x1ea1d439835) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xc357f2fc)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x640a813024043084)) (.fork (leaf 0x13a26c4681d) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xf85e925a)) (leaf 0x1de3446784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1be36c6589b)) (.fork (leaf 0xfe1bc35867) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xb2d5e2ba)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x14785e))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xe9dcc252)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1da3946686d)) (.fork (leaf 0x1021fc3d83f) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xd212422809) (leaf 0xd259d338)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xda1ac1682b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xee1a433863) (leaf 0x1035ff3fc)) (leaf 0x10e1d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 86 [85, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 13 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 5 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 20 5 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 16 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(prev h 23 6 (by decide))⟩,(bitC h 39 1 0 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x105e04262))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0xea1cc1a833)) (.fork (leaf 0x15229c52889) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x114a27)) (.fork (leaf 0x2022043c861) (leaf 0x13866927e))) (.fork (.fork (leaf 0xd613425843) (leaf 0xd4da2342)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1de1bc3384f) (leaf 0x1388c0))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xb5d64234)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x110a1f)) (.fork (leaf 0x110197) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xecdd2254)) (leaf 0x1b633c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ee37c6b857)) (.fork (leaf 0xd618c2582b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ee35c5b897)) (leaf 0x17a2b45288d))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x19e2bc4780f) (leaf 0x144e82286))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xe05b9370)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1d2394718c5)) (.fork (leaf 0xf21dc39837) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xc658523e)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x18620c21803)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xd619431823) (leaf 0xfb5ef25c)) (leaf 0x1de37c6784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 10 4 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(conC h 7 (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 17 3 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(prev h 13 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 6 3 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 21 4 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ea3646a895)) (.fork (leaf 0xf21a433829) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0xda1ac32863)) (.fork (leaf 0x1762b45588b) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ee3cc71873)) (.fork (leaf 0x19623445883) (leaf 0x13de74282))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xdbdb024a)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x125643274))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x11d88a)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x5602c)) (.fork (leaf 0x1b62744d81b) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x12c8a8)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b23544c859)) (.fork (leaf 0xfa1b43582d) (leaf 0x13683c))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1be36c678cb)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3ec3f87c0f71e43986b076)) (.fork (leaf 0x1aa2644a893) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xc214427811) (leaf 0xe65c5388)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1e23a4728a9)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xcdd94242)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1662ac51883) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xffdf83ee)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 123 [124, 121, 127, 115, 107, 59] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 15 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 22 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e635c698c3)) (.fork (leaf 0xf21a433865) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xee19c2b847)) (.fork (leaf 0x1d22c454889) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ee3d479873)) (.fork (leaf 0x15224444809) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xba13425845) (leaf 0xd7da8248)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1e61dc39853) (leaf 0x12163b272))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xb9d6c236)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x2023f478881)) (.fork (leaf 0x1722844c889) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x12b826)) (leaf 0x1ba3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b235c6a859)) (.fork (leaf 0xe21b435865) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ee3cc5b8b3)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1a228448889) (leaf 0x1448d8))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe35bf37c)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1da39452865)) (.fork (leaf 0xee19c2b837) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x102145) (leaf 0xc9d8c240)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1c22844e899) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x12f82e)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 14 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(inc h 7 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1d21a432829) (leaf 0x10de14426))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1da2b4558a5) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x19a2b44888d) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x12681c)) (leaf 0x17e2dc5783f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x2023846f8d9)) (.fork (leaf 0xea1cc32835) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xc2d7e23c)) (leaf 0x17a2d44a835))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x610a212422843084)) (.fork (leaf 0x17a2744d895) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xf75e725a)) (leaf 0x1be3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1f637c6d8d3)) (.fork (leaf 0xe21bc3582f) (leaf 0x13783e))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xb1d5c2b6)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1aa2744a815) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1298a2)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xa212422809) (leaf 0xd1d9c244)) (leaf 0x17e2f45d89b))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x620bc1682b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1528f4))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x102dfe3fa)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 5 3 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 20 3 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 9 5 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e635469893)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x106e0640a))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1722dc1c837)) (.fork (leaf 0x1622a452889) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x2023c4768d1)) (.fork (leaf 0x14624c41803) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xd5da4346)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1021c436869) (leaf 0x11f637270))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xb7d68236)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x2023fc778df)) (.fork (leaf 0x1b22644b889) (leaf 0x149862))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xeddd43a6)) (leaf 0x1da3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1da394568a5)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x14224446889) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xe25bd24e)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ea394718a5)) (.fork (leaf 0xee1cc33837) (leaf 0x12d653278))) (.fork (.fork (leaf 0xca13422843) (leaf 0xc7d8830e)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x19222424809)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xfc5f125c)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 10 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 17 5 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 14 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 6 6 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 21 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xe21a432849) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x2023c440871)) (.fork (leaf 0x3543a85d0ac1562884502a) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1f63cc69873)) (.fork (leaf 0x19a2744688b) (leaf 0x13f677282))) (.fork (.fork (leaf 0xda17426845) (leaf 0xdcdb224a)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xf21d439865) (leaf 0x126645488))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xc0d7a2f2)) (leaf 0x17a2d459895))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x6d05a)) (.fork (leaf 0x1422744d895) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xf55e3258)) (leaf 0x1be344678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f637c6e8db)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1f63cc6d8d3)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x2023e47b8b9)) (.fork (leaf 0x16a2744c895) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xe75c738c)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1d239454869)) (.fork (leaf 0x1f61ec3583b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x122814)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x15a29416825)) (.fork (leaf 0x15a2a4528a3) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x101dfc260)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 85 [86, 81, 93, 69, 117, 21] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 33 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 4 6 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 19 6 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 15 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xe21a433849) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1a233c2884f)) (.fork (leaf 0x1762bc568ab) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1922a444809) (leaf 0x13be704de))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xd9dac248)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1e61cc31833) (leaf 0x12363f272))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xbcd722e2)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x85)) (.fork (leaf 0x1762744d893) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xf15db256)) (leaf 0x1ba3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f23646a8c9)) (.fork (leaf 0xda1ac3284d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1ea3946a8c5)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1f23dc798b7)) (.fork (leaf 0x13625c49883) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x128820)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1021e43b839) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xae12423843) (leaf 0xcbd9031e)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xbe15c0f817)) (.fork (leaf 0x14227448821) (leaf 0x150870))) (.fork (.fork (leaf 0xda1a432825) (leaf 0xfedf63ea)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 18 5 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(prev h 22 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b235c63897)) (.fork (leaf 0xf61bc35863) (leaf 0x1348b8))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x17a2d44e895)) (leaf 0x17a2c4568a5))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x19a2b44680d) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xdf5b736c)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfa1d432835) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xc4581300)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1422744a81d) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xce19431843) (leaf 0xf95eb25a)) (leaf 0x1de33c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1f636c6589b)) (.fork (leaf 0xde1ac3382f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x11a804)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x16e2644b893) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xeadce252)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1da3345686d)) (.fork (leaf 0x1021fc2f83f) (leaf 0x13766727e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x123816)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1ca2b452825) (leaf 0x1538f6))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x103e003fe)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(prev h 13 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 5 6 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 20 7 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 16 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf665f88c06849330f41248c3e87af1d3c41843c9906626b20e1c9a9038627cc0de43c38be617b21decddf043e37821dbc73701f10ed64af896306790ece6978d408763361410d8d86875338041d443ad856603e2110c2211c150ea61108e0887471dec4d543a1935e16944bf888686f726a424181bc86ef19bc33989be86eb36cc20e8db486e71e8c53187a0844338141108e0686e31dfc40d87490e8d0d6e35686ab03dd0d663ed88f50f490d4635486a703dd0d364d7877b0655070e0e189a8868f1b6c52b86d2868b19845298662867b1f643ed89be866b23e447f830513610cce3ad894711b50cbe2068a17081d0cae4d788131156222a194c81b03dd0c9e1a889aa86471a944d943198442138a18bc2b3051d0c161dd844e86030c1418081e6862b26c41f783f700fe10640fc42f986120be2189c94d12690c2e0f4828e85ff0a3c50541bd837a26a217ec973128a23f44c442fb8fba1f5c10042f9860e079a17bc5790aea269407182f5820604140fc42f3941a1aea178c37906ee079a174c7d1135506be4d6882b035e20ba16fc35706ba07e216dce271c6d098e1318c9e85b3098c64e42d784c6326a16ac26319310b4e1318c96845308a45d842c984522eba163c22917590b161148baa858708a45d44237846e2e8a160c23717410af611b8b9e857308dc5ce42a7846e2e6a125c24b17010a961258b7e853f092c5be429584962dea148c24b16f10a360058b708517096458e428984b22c6a143c25916310a1612c8b16850304bc57b424f849e2b9a13fc24f15c909461288ad884bf094456b42339592097c1198aba84f7097c55b4277935e220c533888684eb25342ba86ba84e30eac07a426f935e204c455888084d726a43358a3d0cd1099e4d5847d05da0d22131cc9300023252015c0f5005603ea12acaef15e209362bb89ac84972dd41038b76846f2e5c5cc815b8c0a056c4d4422f970627bc5c2422b97662ed40c34229974a08645d3422796c22d7c59b89e91671002e0058b4d16b9002e131822b04b22c7c1218b1104aa2bf41278aed049a08a411782370496089c0058e351c6629f2005c00b1515089e1138a988497092c5514237846e2ac2117c22f158108a61148ad0849b093456f422b84b2090c097824f04a22ccc59a8b2116462c745868b0f15fe2be45738ad904ce08cc1158ab915762ad45548131154d099e56480f11585098e12c8243025e2d245a58b37167209845978b1d161e2bdc57789db15e1098659c8b3716422794591425f84be2a941018aa684bf08ac55442599626083458a4243825e095457d412f84b2097c121823304562b2c5668ac515722aec55a8aa9025e2a9a12fc25115b509661278ae884ab0954128824d15b909561278aea84a32b4c0018ad4849f2b841028ae2849b08a41218ace845308bc1148abe845f08dc1178aae846f092c11b8aa08497092c1268e331c6229ea126c00b1511092e1138a96848708a41198abc845308bc1148aac845f08dc1178a9e846f08dc1218e311c5e29e2121c00b150d08de1138a94846708a41158aaa845308bc1148a9c845f08bc1198e2f1c5a29da119c00b150908be1138a92845708a454d822b045e38ac7148a72845f002c540422b844e2a3a114c229045638b47158a748457002c54142299522089e4d08a8c8017267453f4009801228d40054225801228cc0054221801228c4005421f801228bc005421b8012288c0054007801228440054005800a273c0034219800a2734003420d800a272c0034003800a272400340018002271c00142078002271400142058002270c00142038002270400142019346267c4dd41f9934226744dc41ef933e268c4db41e7933a26844da41d78016265400441d5921e002a0e9c8b90015074645b800a838b1ddc00341bb8eea001a0d9c773000d06c63b88006835f1dbc00341ad8e82000a0d2c615000d064e3098006831f182c00341758c12001a0b9c5eb000505c62f4800282df179c001416d8bca000a0b5c5e3000505a62cd800682cf165400341658b26001a0b1c58f000d05862c4800682bf1584001415d8aba000a0acc559000d052e2a980068273153400341358a52000a098c523000504be2908002825b001c28f80048257001c28e80048253001c28d80048203001c28b800481df001c28a800481d3000c289800081a7000c2888000817f000c2878000816b000c28680008167000c28580008163000c2848000815f0024283800a815b13e400440ab89220022054c2ff0009029e17e8004814b0bec00240a385ee0012049c2f10009021e1638000810b05d4002408382e60012040c171000901fe0b7800480fb05b4002407b82d6001203cc169000901de0b3800480eb0594002407382620002038c12d000101be094800080db02d4002406b81660012034c0b10009019e056800480bf02ac002405381520012027c0a500090136043800080830204000403b80fe000201cc077000900d603a8004806301bc002402f80da0012016c06b000900ae03480048053019c0024027805e0002012c02d0001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x32ac15e4495994e0ae2248c2d3092a125c65284911971125e24b8cc8892b125466b426398ea098a14acc7305290a16638828488f331b413f42d38a260b4c24c8c6b08f231ea24cc4991911144e62a85119882143e615850d982e126e602848b97de0b0e5ed82a784562f12148cb6504bd08ae233822b05860a9c5c38b63052108ae1158bb688cf2d3c16dcb251675095655a825485172acc12a400985b600241458e1c8013002471242db85b6119c1458e1a88cf002471143bd877a37742338dd2877b0ef46f342d985b2376c2338dd085b30ef46f242d785ae124c6c142d78762363216ac2d50926360216ac3b11b150b1e16382d50922330216ac49719a10b1e24a8cde858b0b141638491197d0b1e24b8cce858b125466e42bd857a0b142488cbc858b125c66642bd892a336a15cc2b9057a124465d42bd892e332a15cc49519b1098e13182b908f2320a15cc49919210a5616c829508f2320214ac499191d0a1616b828508f231fa142c499191909fe16a827f08f231f213fc499191509ee13d82c704a22e3415e427b84562eea12fc25f058a0ae414a8b8884bf08ac5dc4255850a122c12a827f04be09ec24d450b80962692238cdd50902375a0a9c8c30bea1a7426e4133840e06340a98132851335546ab847105110226102808d0111121e00084868a13081c1e0813d02650f0e10383c28317081c0c5815502650dc6000837087130a641854387936625244608934870b0e1c50b838882ef0e2c4ef83848287086420d814f038e050c0bb40b7841a02da283c6651351141633589a88a07001c39d45018cce26a227fc669135113f60008746843f087c48844fb91ba26c206fc0df134913e62e489a489ef20c44d644f5905a26b2165c001059513ce41789ac89e3000c2ad44e5911626ba271c883135d0fbe1f789b08773081c099421b84360ee2270c2190c35038e07189a481b7036c4d240dd81ba2692070c0e11349137e1018032837f06fc4d443f787ee26c21f9c3f313610fc61f889b087eb0fd44d844dd840e17b215fc007057d136e44089ae86970d2c4d544d591c226c2268c22513110d4e1a989aa86930d244d544cf927626ca265c9331365109649e89b2883f24e44d9429f926a26ca143c41f084a26f2128c29f050e2da41138b6b169a2d4459e8251164203345914287969a0a1a263c9af112e169413b44c5861a0c3c0f344c397d619d45f64333866626c225dc3c703cd12e642d8863137d126e24d8ac6850f0a1c5aa43e187c237ea25ac3e11bf1095612a8af28917122c58144b38cc626a2258c23d13e20902257c75b106512b6685835f1a1912ae61e86e5187d12a66aa88571aad129e61e86eb187d12964d7889d07ca220c3c081ee89471ea429e804b134912861888882893b1a0c0f28201000a07e223ccc79056e31da1a7cc4b187a283c61f428d9a161f7c686428990ba26fa06cc9a501b6278406c428185da1042130c2fb08f208020e0c1c1135109660aa87311351092e4d882d108320fca121c9a501c6274c06f423782920a840d0422f869e26aa114c2030a5504be404880503dd039e07c89df01fd033e685836f1a19002e117849d045208dc1278b9504960a24140800b025e090c12c8b7116e609840738b2316422d845af8aef15e2033c2d789a481cf2bdc587828d16422d7c0738afe851b2c745848b1b16622d145a68b5885030a04595828d044e2d02144c28d044e0a245a28b5b00162dca24ec22b177d08be5ea8bd3093a08bc5e1449d849e2e4416082c9054b08ac5de424f854a12741438b5b049e0a245a3449d96de0a1c5a68b54850f093c5a18b4104c209461198b26849f08cc1408b2c84670a1c24e84a1049e094424d82328943095457a449d89162c1224dcac300c62b1224ccc85000e321a24bccc5000a331a24ac9af19a60c4466a44939afa0ebc6bd446788ce26c46e688fb1b95119e6e584631b990f861f08df708ce37d21f0c3e113650a2e70b82251c31002670f80091c410a261408b310516122c1218b0c85030a2424982550501124e2458b0884ab2bbc12a89a501222bc2248ccb705de32d2247c14f038e07020dec9a9039601540de425d987a097461f448d93660d44194893289172bfc0508b0089132d7c5b085df0bb20802243c2e7061a0b2a23cc7550f55108e6d984231b6905d64d4866502ea05641004477935a11dc535883088ef20a44d641759352102c0ba866488e335546ab8865135911be4d9893314d624ea233c4b908b311644d8446580ba0d2222dc80b135d11664a584bb136507b60f581ed03cd115622c8465137901960a081c7034d018e03280631351114e4d88461078a0fba228c419083607e2061c0c10186079a226c7ed0fee0802225c9ad0eb6224c403894708910c463c38311135501de03b80850819112641589ac888f236c4d84445910e26ba123c24703f110f64308867040110ee4d788891496222a11dc23b13b208fa209c311089d102e33089a8880b26c420d814307e510064d8841b02860fd217fc2b302f60bfa064c09b019203ea1fdc2e508320fe620889f308150fb645488af137d0196032854713550fae172839507050fa63458691137d0ca640e832887cf1dfc0f743e5935e206c3bf888287c726bc2d0881d11050f866fa8df707bf253c4d643dd88fa113a1edc6f1137d)) (q (ReplayFast.packedGroup 6 0x2a40fc45cb89de13ac14f4595830606822a3c219040101c6038840688cf156c25d42a7935a25342f1428b85162f5c4d285cb1672119c4d483d90bea0a9a28bc5950a8d0ec62ca83b088f30a2c28b43018b2611e215ec59305790956145825506023172162c5930589148e2c9852284f70a2c13d425185160942115c255051608aa127c28b049d0ae6145859304aa0ae213fc2550516164c13f44998516095424c42db8516095416d42d384aa0a2c2c982d31a4d190e12a828b08cd152e12a828b0602315a28cc28b04aa0a9a148c28b04aa0a42113c28b04aa089a161c28b04aa0b0c619449380161462238c47109250ef623883bc8a2b11c428a42d988e20b6229ec53d0a95152629e854885ab165416a42d78b2a35bc16b46418a7a364a31fc53d1b2918ee3ae89ac8c6f2694082804301c5055e0ab83b88c6b0ac41c44633834200c40d34625935a07bc312874f089118c60cb819903cd18be22789fe8c570eac07d80f9013601740f34627853a06140d044f589ea296c2794625901a203c0f745e1912e1782311cc3d04b630fa1cbc38f072e26f230dcdbb1b4e36a230cc8970b46138a30bc29d030a0a3a30ac0910891184e3c086119126138a070c9a501ba2764070460f88d205f4227460d828e012423681aa8c1712b467f860999c233a2303c221096a0ea42ff46058ef21df40f742c99362251c3a9844680170a2c164800b17ae073a005c27b001514f66c783d11b210a2e5c181491709095612a85cb134a14f414545938b2626b22ffce15001117ee05e81830bcd17d62618bc28be30bb42f7c47d080d17b601e8461028e06822f5c8ef11da080217fc0bd05fd17a65b0810b16bd05760ae813103dd031606284e28bcf01742f2c03d09bd178e4d6875d0bc315d422445dd8f521eac29e81a108c723ec23189b0868b0d144d4418f831e12ca2edc451065d175e4d4866d0c0214122eac08303f1174e4d4866d0c0209aa2c8c2fb0b21049e09387aa8ba30d940fc445788ae26f22e7c66d040117361ba8db884bf053c20d832e846730f43778c3e844f08cc113825e863f0c7c19081a08b970a2c02582548b9333a467f45c797d61a1c5f645c58e4609d22e1cdb311de36d20e7cbeb039e2fb22e0cd550736355a2bbc0430aed16fe6ce8da88b6f1bcc10045b597d61a0c5f645b3986210f660a8c1c82c3058436d4169987a1bcc61f41639aaa10f46ab416182c60584279416582d2059427945b1828e0fd22d7c3c902ce11222cfc74f09f907fe15482b50b1107f60fe81ff03cd16760f881f303cd166e04a80b68b3311844d8875b11f6052a2cbcbeb0cf62fb22cacd710abe35ca2c9cca10eba328a2c4c4170b11164610082610eaa049e51d87a882432d845af8121024e07e226ec4dd03dd0fe617583f88b1f34f40accd4d1ab904e60ac81390a0916366ae8d688b17367c6d58db88b1310544de42ff853a0bfa2c3cc1d186116163d28a5b0f4d064e223819309a9160e3a781ee8b03180436f86d88aff1d6c0a5c7a302961eaa2bec9ad0eb6256422444c18e3215e222cc4c108b115ce4d685730acd15ee38985798c3e1c3a2bbc1a313da06a219ec2fb0dda0cf22b8c469028e15c40c481a08ae311a40a382cf030206822b7c62b0c5207ba0c0c18103cd0efe1e083bf03cd15b60aa83b88ad326b42b689590acf26b43ad855689771d4427e43d587a20eec1e589b112920a7a126c24d13490f161e284ba87a70f541e981e68acb071c0e581f88ac70a842b0c13b0341065601f819509bd157e45289ac8abb224c4d6455b9182230c0f7433d867a1b9c17d45599abe35246998d388aaf26b4449844885fb105c2648410844b226c112872505f9155622f8303089d135e26b8157080d144e69a8d4a8a2334d46a3450f9a22349a13fc27f19f514366728cfa892b3394680447988f2125224ecc4318ad126e6218c5c89330b0c6164497983230b2248cc1918650a9e1538c06845708ac5f1448b978e2f8a233c22b17b90f865e38bdc85a70ae424c8d12857309fc24b8cfc84ff0f8413f82b905a632a21f0c49119cd09fe1f0827f0a2631ba1f0c3010a223162180c2db0a1e311216dc2c30a1a30ba161c2c30936306a161c2a709163022153c29105862fca148c22b054e2f7a115c29104562f22019c00f001a080c02e830100650b0633d81dd093908ce11982c084bf08cc5a8825f08ce2d9a148c23305220b6c5a943bd877a0f8228ac3bd0a29124e24985148aa736c46df45519b5e36fa2a7cdb11b7915366d78dbc8a97365c6d245499b2e368a2a3cd6d05ad15066a98d628a7f35446b1453b9aa63582297cd511ac114ae6978d428a53341c68e45279a123472292cd091a3d148e1638cf084c7318c131452198ca098a28fcc3b189d147661c8c4e8a3730ec628451998223092005c00b17fd0b260058bfc85832d441484233858208cc59442c1964a2cfa004ce0f00110a967078e12849f093c5f3427b849e2f92005c24f00162fa2128c27b1795093e28c82a505920b04128824f1725146613d8bd08a2f09ec5e640099c220022110ce0304410f866f983e08a2b37c41f044b59bda12d21decdc90779124e6e383bc85b3371416c42d79af20b5a16acd7705a90ec66ba83b1092635fa1d8c3b11b11126667c84978922338a163ccb1058d0b1665682c4857b) (ReplayFast.packedGroup 6 0x174227fc50509fe018c24083488cab150c33885068c83001410044fb885613ea02fc05f063117be2f7847d00f301e42084245811e091226ec0b3017e18742f9860309b90f0e46183c2845f26ac1a989d7045d17de34e869f03dd1136685844d1a1913862fb86df0cda138231fc9ab090a01841a4461b934a0a6430cc9a502060c622c9c39f0ced0a8e63482a318cd093e2c9824f0c262f82127c24f17f1184e5f58bed17b2280c5eb445b9a46348422d89ac89bb156c26e416f82be05bc0f7455d8aba1eaa2b2c1890ac918365e1848b17ea2fdc0e78bd707c1179e4d7812f0d1513f63a7812f09f917661378d591ab612a46a285108b9f201c4d7451f900e147a2d3cc3d04ae30fa2a4c9b10a3f251c29e451b8a3e146c61e8c3f186a283c614453d93660a7c52b8424831704fc0c5403193620fcc0d381a10062114228bc5170a790b5e16b853c857b0b5c2a44285850a0af213dc27b17f1164e1278bfa8a7b18fc29e42c78c7e3682162c2c50b260b1c679459b858a33ba2c6c2c519d9119e4d681630d0219f4144435b94b20d6a221c0d308cd01ce4d9869b070d01c6039844300e1162e150860c8acb02ec2f344f58c2626ba214c619135d065618481948383206c0e044239b6636d42118428898313d44d6448b88f2122a07dc4ef083d025604a80fa81ef03f44f380f68943253420f448f879a0f3c0f344458d360a7a1f4c56f0e1d0f9e29a87a887bf251c4d942d58b4a1cc435284c0853735a416a429385360a4c4de43b18ce214021d6c0c70196079a1c2c0fb13aa03f21bdc5170a910db6148851907b2073c5eb4329912e111207fc0fb13ae03fa18cc9a5011e090a13ccd5904df19046b383b084db224c250423d97d60fa45f6406980c20eb202fc05f00d208f2123c6710b9d0916010801f00320914123426596c204445af423f9b3236746d6855308e208842ff83a9096a186c16c42398b1a0b52105cd0b038e34320e6cd0d1a160da40e5c28d135507266858a1f1a19071e3ef836d135506fe1d5806101f906f640589ac83071e041f34143821617644d2411f856203ea035c17f0306079a033c589023e0494228404f8472019c11f403b985212ac6188c46804b00944d788071359009e2918c5f0a520a541d982c50a5e33b428b8d030a9234642a68d2d08e234f41108d4d0bfe35741d48d69096a0b5416c863f0b1500960138173135211fc1e8855b1362118427789af0c5e0c440e481cb0ab626c40a389a908fe06441e8855b136211844d7862f062213bc0c683af039209b40de81bf004e05cc275820b0286071c02789ab004a00ec04b80fb00d60e14043859c839709e44d4847f03220f442ad89b108c209b413789a504ca06fc27784eb0396051c4d841cb8396082c0e6427989ca224c4d6426f891e26a20e6c3af037a192c0fc418d831a26ba0e4c55b13620f444d481bf03220a5c18b41c7935201841bd81c3809e15920dfc47f08c213bc4d7862f0622013405e89a4809b26bc2d38654807726bc1378a490655009e2ad89b1028e156c1e889a908fe06444d884610c5e139c27784e9135e0ca40f78001004e0acc0de804d134a185c0df83af03ee0a7427581c3038e07340e4820b03f200ec0aa83af012e03ec0878589137a132420741c393520acc23f819107a218bc0e180250b39072e02181cb0355082e1e8855b136200842cd866507be107a0dfc9af0622139444989ac809b26a423f83d10ab626c423089af065213bc3178311031a26a4159847f032206f42ad89b107a211844d7832903de000401384e909de139c275862f009a0a5c18b81f7028e050a0c6c4e51492136a0a1c55b136211841e8866508b2082c20f81430b3607e2013c47f08c218bc0138279018e06340f3404d93520acc1d7804f004a01844d588ab012e03ec034810d00d6043c1c28589009a132425e8318809b26f40e681bf02aa079c0268297062d17864a685e080770bd418b82b3075a03ec012803b03cd063609e818c8b3713641fd424785ea166a122c245048d17e64d885f9088d1a8e61e8c3f094e1bd44df452d83320034184803f0a591a860838109050e0bd222bc45d08ad0d3e626834f185230c234bc9af1126201c30983e503dd18464d788070c2114b60f380c309bd08a62a286210a5a08a234ac3af00551a461198169040110a621489bc8d1b26bc403868b912e138a344c28318a51a1e14e81a283c7077c0f189bc8cf302e405d81e68cef0e744de466b8c7e367a1adc9af07ca138c3c0835a8aab120c2aa466988fe101a207c47f081d199e2d585a903dd19962ad845107e9198e04885568adb03d44f080f6831b06342b644d589aa26c2126c46107dd0246048824c8cbf11a432f44fb8bd6000c0fc44d589f6293c26a466180060e540fc465f8092068232ec155080d0f5e4d6889307ad12ee09f82388383230425d41bf935206fc4ea81c08cb319644d7465b854208e232cc5a50cab227427144bb8efe12ea329c187089d0dae1b589bc805300a40734651808a07e22d6c5a50b5a193c07142bf820e0afa327c5a5020a26921b8c75f06e1013e07c804f01e919364d5828d1a29052e3d5814b03660802325c103012e03ea324c0db00be03720eecbeb17da07740f281f88c8f068403d81a28c8b08e403e823c829b041c08489bc826f04dc0a683b88bc7))) (q (q (ReplayFast.packedGroup 6 0xa9613185228443088415244b7896e14aa2bec4b71a7d152e25b8d3c84f709ec2be424f849e15f214acc610529137e5fb84de804f002c01344ff84d613fa28fc77b0099110e2f589ac85e3147c4d940bb816a110a019c0bb00650aae15589ac83f702e40fd408580da02120b7c6770dcd04d609a816e85bb053417889bc85970b7416543018a960c02219c433086207e221ac4351b651a4e39886930e1d0a16623849a8473353c11c425584aa0a120f7c5a10b4607ba2c7c3d90921121e24b871707b10a2625b858f0535001e24380070511183630684de8ddb345c37647538956311a1ffc3ff0e7d1cd65b0811716bd02fe05f87348ea326bc44788a909c91d360f181f889e3150c278411b8eaa1f5c3d4411996be046408d474b8432199229ac2c71b550fde59b8bc30a6a0f6400283f68c9b1cfc0fc41c98dda0724326474999fe1cf23a3c2b1061511ae4d8814708d612fc1f747458dce092462347439aaa355c3a0c391073226f20d0c0490341048e09180668a8f317c14a4397872e0e0a215cdb3085636d21c9c39b0a8d0e361c9838c8b872fd426f45418b6a1a4229acb37134a2f0c1ec836d0b2e1222201c59d0a690ff620183fd07e5116e6cc8d451a9a15041bd89b11a7215646a4829b1b32116c3358db31b6a170c11f842d0cc209e239fc09707360e0a160c2c117d91cf668a86ec8d0f0124343473b935e224c33382768e730ebc21d4737809601243d14311862226ba39ac9af0b42179a1c6c38d137918d605e86348e6735546ab86fd07320e440f142619146098221ac4351b691cb61ec8c1e8e570f6424b47298dce311c1ec862303b91c966aa8d570b82151a390cceb19fd151e43385468e3f352438ecd150dda34e21b2cd0b06ca343238cc6f1000a1a4238bcbeb17da0774106867a8dcf307c3734711800a1222373cc29007630c4373470b98b60a122f1c3d9183e30c21c5c38b00a6178a383cd4d0a8215641bd829b0a9a19ac6d58db90c0f0b6430345f7936617dc189411b823626f221bc4bf137910d621a843703f1098617d82608cab26a439885d28bd71d6c4a385ae8a1f36cc2f58db4842719544d4420f841e084c1f74385812e0e120cac05b01760652178c2ad01f100fe17881e6806700fc01942b9813e15b213fc27f0572143c370c4ad19c1058637081608e07143428747018d9226c21dcc13f07710e3e04b810f071e02da1f9c3f313611be65eb89a90c861be2155c57505551bf62e081f90df735541ca8d568df30f642fa836c8def16bc17d46619aaa355c2e0866102c519ee33d868304011bc661e8257187d14d609d83b884c3161429a82608da7083410046c9828e17fa0d2c6750355063e0d2818e8d8b06bc0b2820080a3228c3124037806e014225ac27f0a1d121e6aa83911aad0bc61788486875312d41d445ff88b2251c1f743f787ee1b2222dc6d30bfd009e22d86d3004d0db61fb86c506d908fe369823e85171b141fb828a8a1f116c28742558d8a0fdc12a452b88b614aa1d9c45b076508ae362822a84ff1b141fb827e89331b141fb849885b71b141fb82da8c871b14321454b8d8a0fdc2a545198d8a0fdc28c42278d8a089a1ecc3f707b10b0e1fb86c50585124e1fb849280170fdc0058c11184d0886369822087531b4c1d446ed88b634aa2bec3f71819137e1fb8c0a896f116c69642d388b212dc14f42ab914615f2028c05109bd04f609e83b8821b0aac086809485730fdc22d86c50572143c36a82d28c0f1b4c28a86068dd7092461445eb885608342f54007800e26f2373cc49182a125a372c94713591b8e1fb86c50c860f640e746dd84a626f224dc49b050911164d989490889068623681a0810b02a404281f880ff020c03f81a88db71d6c22346d79366201c25046d599ea072467b46d39bfa13646ff425b986e0d3a12bc25b04ae07e21fbcc0103ee300a1f9c3f713e20fca368c66b1b551b363c1878503dd06060c48180893b127418042298b461e1411446c98d8a0774132836c85231b145a685e9052104ce09f81328d7b1af4362cb21019a2c8a33bcc1f186219da360c58d1a0516c64d884610b611af65a682268d770f143174447935a224c1e443d387a60bb432e41498292051c22346b98c76178235bc4510d6b26c4168824b13e20fda2cac03d0b29151e1ca88610a8d1ace1428c4718b50c2e14b830a8a171ea42ee850a8c2b269407080e3113e1852358c09703f100d601a80f68bc317844d642a3935a15d4358428585460a12180c2a306010a5615182948a430a8c29042638546098a15cc2a3057109fe151827e85a70a8c16946b1935a253422445478a8e07e2357c09f023d054e3018152804f0a8c611851b186a098c21e80268d5b0eec334c461089d0e060ad86030cd226a2029c38b00a60e02267c4cd09b2133a189c9b3100e0c4a1bcc0490c4d07ee0fd837901360222355c9b1028a106c1fa45ff9a72353c2a0837b0a9a11c411085ff075212d416c8db91b5619ac14d8d5d0ab21a7e2548d44887b312c1a784ab08791a7603080e68d1f17040b1800308a11a2e4d986a512f6258c20f468185f6098429b858482cf059c4128821029510ae215842d03f1138e44f84e3100e26b21d8c9a90a860ec233ecbeb0d1e2fb233bc249188d13ee21684fa8cdb26bc449877b087519966858d0d019e) (ReplayFast.packedGroup 6 0xebc3dc80610e6e024c4d882ed0776097c1a582f506de1ac40df405989d601641e88381077626c21c0c9af136625fc178432593661a6c4bf831283db079c0f6813280b326bc24180590ca618ec176806107560d5419284cc86e7228c29c8372812726cc4a3875e80b30f0c24183ab00c2024c27586690c760bb413389af098e269402c80610756099c4d782ed13661a944a3838105e2230439d40599362097c17a84cd00b2025c14181be878713ac4d98807135d0e061e188c3099e0e022f9c9b111f217cc46183328cd313ac4d9897f135d0b7e45082de87430ebc1d044a193661a6c25042df92ea250c268405983f20b7c02c8354899b224c266417d82fa19a2266c34906aa1dec3ef812686d30cc419b80e085bb073c2e141c780c2071c1b482dc881f370416c43d3829e103a051c4cd07a5024e04980a306a91cde04980a306951c3e17a82428e03201c4d74433930626ba04ac1030129095e623829482331bbc3208256822f2d845af811704ca10cc08c46dd8b1a1c3a364cd4919d61d92013c47f004d0a464d28b39052119de68c84b68b9f34cc28844ed893a12ac180445b86021264255849c87ef118414b83f6888313ac2e789b2887f1d6c3d144398eb61eb2202c2a10cbd0ffe46687a287fb26ac67a828d0e050fde0a381a6871b05a4122c6230581001e6ab8399000d0786332820d089905be23081470c4d009e27580271366201c4d740ad935633dc2568748804f009c05684eb136625944d7847d145210e44d5889306561e143c1835101f603ae4a38700815b26bc2768981136500c62d1855a804f13ac0138031134a26cc056847d135502b64d78981098d00c62758027136602b44d78981135e224c23e89ab04ee033433683af087e10e44d8844104e609a43258147006102b6275802708fa26ac4d989af1302224c1788277118623043334027935e009c4d2847d135613bc44b82770b46168427589b3087e10e405689b10d92369c1ba8d9b178609445eb8be10d7a0f8426f8c29049e308c61a843d13522d341fb816f052a314c385859b0016146c1628cf51a0614946b28dc1088237a46a2828d0ef6346427284b7075e0e3439e8cff19d61d842ba8297028e0ff41f984c107fe00c2056c9b30ab60bc2013c9af08fa26ac277889304ee0a7467a8d6509ce314c6e08439088210fc05684eb1bd226cc6a28bc304a22f5c5f089a91852093c005828d0ef61af41f084df184630d428d843d0a8e0b1429480eb0d32305460e8c310dba1c2c2cd8d031a3212dc0138b4d135e03346b28de913662f5c4d48c290eb60bc439b8da70ece19dc67f873d0afa34cc22d40279362366c2028da706ea051c2bb802681d713bc23e89ab178609445eb8be10d7a0f8426f828d053a33d46b284e718a6370421c8441087e02b42758de91a8a30a4127876b08fa33d44d5828d178609445eb8be1135e1dec35e83e109be30a41278c23186a10f4005851b18a6151c162852909de224c2f484e5075e2d3413b80cd053a11cc6b284e71b8210e422080ad09d637a44d98d451352251c3ad82f101f6369c26c8767051605bc331870b0c6e166c6818d19096e1cdc6cc876903c212ac14e875b128e198c31b8b3918a62f5c4d482110c2e112c36d82450eb203aa0f0c1e119fe1cf42be8d3308b51da64d5828d19ea189c1bc84a319c21f74674850f19fe1da23b5c9b11b3610141ba85771b4e051c013cd3306f2338401347698e7a0e3239bc8cd028e1cdc3134767935e10a42d0855a8ecb33fc38e4761969a08ca3afc55b0a79088634880030de1002611080088ebb025c07e4759809233822bbc6fd0e6615da08cc11916c11d5e255849a8e9b0a5416243958b5e052c1e4418f831e1b621c8c39507211d2e2cd8d028513346414443eb8e96113217bc321063a0362075c09105ee038c07583ea846730a460a8bd717862cdc35e83e1134a08cc4d4456185f20c842b0423387ee125c11945eb99ee26ac67585eb19fe3384256873c872702e41c94745819a1862296c56b089100ee01d870a8467127411986230a5a2d845af8489022e00143784729844e0f82387cd030e0f34642a546dd8e8a1ca462383d9000a15021c8c39b07221d32323c647135d07ee67085ea807f07ec01f45d98a26176233dc0a905c20e0a2b7c5a90cce15bc0a94647915619b21c9c09b01f90bde32382f6871b15f4383434f982a30742488744848b2f0c128824f17c21af41f084df184617a41b68c1f186e0d3c005851b0a8e0b14294858d1a06346425b8d3309ee152c22d873d19fe33a4385803b188e027c16183eb0b6a07741c9824483c32f0c1288be116721af41f084df134a17a41b68c1f182a12443a2870b054233a4675867719c20c04614861917d62fb40ee809f03c20b941c683828cef26942f48bc316720db460a849704a22f8435e83e109be307c24887450e160a846748ceb19c2186429646079a9e35722f5c4950e7a1bb41468cf70a190c0660a82db093a1bac18044f79126111c52184f68aa730f461f825d0db914b65e1849d060205a4160c2c117d513ee6d984fb1b6914ae5f5867b17d908fe163823f1b560dd46dc85530c0d0f4e009800f07a513f63bf80e909f902fe05880be89bb03a435384dc83170f040f8818a8a430044007852c858b1484162426384c60b12291c5210a45)) (q (ReplayFast.packedGroup 6 0xa601780288a1b1cf437686d50a190c9e451832687630f741ae4213842629441d8466989de0022018c5a10061120e67b89ab07c214a4370858c811316740444349935a11dc279863b01d505ee0bd831685cf26ac1d5806105ce120c18683488a4f26a45eb84c30cb514961d0854682cb06bc0b2824687d311cc23d89bc87cb251c0d089b087c722741f143558df2125a01ac03506a90e2e1c5841085172d344d285e905150f8629285270daa340a1edc89d0b4a25fc1f283e307d10cf635e83e083af1f6c3ec81d707b60cf20e1c469089d06d60da81c28cb72f842e145798e6215e2329c0910895193e240847f1352187c283462d8c5a1ab20c4c1890d59140628386c70a010f264d687fd0791191e61a8c4a8c7f1cd438c44e18c0213822fcc9ab19ea0a343a4442792fe1a32210cbeb17da19fc34289be865319f42fc4081935e201c194407d80fa02040d342cd935633dc33285288343051c0d042cb859a0b2a0abc13f02ad05363508421084e0532182c45f06090f761e883dc8c1f26c416783d88c0b11cc20a8122825f26bc097873a87470c44227847d074626ba298c53100b117e62e386d303b90ae615882b8888b156c22245ed8b5616a42ad856f103611121e9c9b3101a0d5a073c3bb08fe097c1fd83d305ea015602a80e68bbb26b422089af0b4a269413985ed077611fc066825f0bf226b42f683bb08c21c141fd84d90bb917e617a80e70d3a01544d581f90c960ebc33645ed8bda26b44d887050e1a13ac4d98947053e230c4608667135d17b627589ad1366201c4d745eb8f4a29743d4413d83ce0f1409e45e19366201c1ab45dd888213ac4d984ef08de0e141e8845914e203ac05285b08bb726ac1d582ed0c7d1756449843e8ba30eec2ed459f8c0a167a24fc1f7093d158614c859d051d127e24f84ca89af27fc31a4111936613aa05bc111016d0efe3aa87ac87730efc1dc430185da135a0a2c9b10d56284c0a240f580c60ac407a427b84f62fac1278251178628045f640a38602028a28cca1b0ac1142e093850a8587049c2ee423f8a320b0a067c0cf1355075e0eb823e878f26bc4bf8610828b05144d84133878e04ca2b4c5a50e89159636d89ac85bf23f416f41198de6046227ec30f0ac913de05a84fc89a3007400c81dc890b008c00f81dc87eb13dc4d6411d87ea04740d3415185ca054417a402d86a600b41a4440d88be18ba0cec72709a1048e20889f50819047631985d480cf019c091811d08a1066e0ce819b01b50d2e4d5848500c20d2c31f44d588d21a1a203c55b13650d764a3835c873326bc4bf8398820f37a4083407980f2101a267c47308f60532266c89f08ad099e13381f889370bb42f74315936207e4168831488af2694022810501b9052e4d688931362251c47c86db0886052a229c62303b90f4e0fc845107a509be6ad826e874f0e9c10d405b8cf2079c02d80e6886700e40e04399935e201c263439187320e42218c4830606183a216c9ad100e17821fec1030eb905f6241817c87e3118c22743e788fe183a1ecc9b1028e114a1a5ca1906950f0e3bd868085bb11e44d48bd917c20b721d0cc1d186e10f21c2c4eb01f50b0e35e847917c2170c60f82c30ea6028a1b2c807135d0d764d9897f100e0a7a1a7c35d135d001e0038d54864f1f741f3430185b61d5a177c10307090b8e046842e85772d342f48642855b26c41dd84510b6109564d7897f0e7507b61e281ec847f1ba419e41c799c20ff20e0c9ab0696287419341bb935a20242b44113854217b207cc4510b120154156811301f1053e59c89a5169a17a418041079b4e08fa051c6bd08f22f842e183e107b20d3c60a82db04aa1bac24d406982b60bbc203403f80d210cc188803f0c2226cc275405991f210fa01fc9af0b5216ac01f89af08660f2c1dd89b31362201c3528356807f01a44d780a3100e0f0c1d780610b4a26942d585a9019a0c0c449830f062210cc02c8483029e1a9401f82ed06ae0bf40dd85a5134a03341c9809b0c9e040c083810901ea114415d836483771314103813f02aa199c2f8874f09b2134c093841f0bfe11743dc81c6829f0ebc03085ab0b52224c4d885f3128e1d6c47c855b0afe199c26a85f9024e07040dd82010f720bbc106834b06de053c216840c838f071c1a540a380d2016418789af0b4a26944d9803f8906028c01f426788a20b8c208406980c226bc03484eb136610cc308877b0756099a0a2c14508360fc21abc9b3128e0e82034c9af0b4a26940668357075609cc27380690c960414030848307760bb4228825f05fa10441aa82f509a60d8c0a6442f828e196a1b0c55306c20cea1d0c55b053d0dbe1b785d0870310bc218814c86cb115c1f9435d8ffa191a1abc43309d626cc1ab8061135e225c2d2880704ee0e841334357936213ac1b2835707a20e021abc3ab0906018421989a505da0d541ab835d13661a944a389af100e107c26c82b30bde1ac42b6436b876614ba1b3c6230d650d964d8875b090601841d582ed099a26ba19dcc3d187e0974378825306ce0daa16fc71b05bd033e39e85eb06ca033c378849c86730ce419d80d8878726bc1888893087506fe40f8823024d052e3ad8947087e052c298855b0bf10166241863b09d626cc02c8311060626bc4bf880711261964308843b024e269406685ab0b52) (q (ReplayFast.packedGroup 6 0x18604d806084db1cc41c4417d935e04444bf88070bba05f4449827682fb1774088897f100e26c44d5826d02f9190667089ab19ea0a3436e46358c7614b21c5c1f905ca0e2a1e1c893078518ce59c82ba8bfb23d41f642fd85fa12722fccce90bf1171e2e3867d0bf915666a28559013a3532314cd450a7e3534699859a813b0d5c04e83648bbf2d842ef8b5e8c1733d44d5874b0c1502b66758cff015912d614684b4889b30fc3778c3c8047008c01081ca81df03bc080844c825b04ac096844c8c1b006400d81ca8c170a343834605935e26cc4d681bb100e13d42f045fd8c8207722f6ccff0b65163e2c785088bb7143469c442797c2109a2d9c73d06c9167e24c828486db1d2c1b6459b99d215f22c6c72d0b1d045610c81ca81f3114408a80f88afb0c8408f40998e5602622bcc3af03190d2e4d582ed07560d2a2afc17d1355152e0f38181022514b64d884510915125e5eb89a90602190c24b452598521a642d9436d8e0e182c1b6450984921aca282cc15087911162548d451a91038e22289b281bf269412180e301be012c21f4271935611f413844db86220ebc26d44df8d0e30541d042dd99d20b7225cc26d135d12de159869c893f187c32a449599d61252206c23f0e56099416043e1851e27fa1d8c4610c650d061a083fd06dd072e33281ca875b19dc04e835c8653084c2938bc286032f5c1d842fd86521caa08fc70706da027636a8cfe81330a142e44035935a203c296402b85da11f41dd83e10132114401583ab00ae027c01a402b87760bb404c847d07c21144180830d098a02741d582b1075a00aa086c3bb08fa0c0c2064099813211f417683bb05fa0c0430283ab093e0c3427483ad021a047c08789bd09cd127e1dd847d0c5e118224bc72d0bea089a248c3af09c90e961d2835282a718a40a94437897a10da02ac10500a9122e4d883bb07e5084e10985c309be184c19e422d845a08d406d447988020c52232c49d03ba1caa21ec58f0d660b54218c2490771109e2e181ce87c71cac0e743e188fa048a03dc4d500f6197a1edc9ab098a176a138c2ed075609c21e9c5470905091e25c824684e326ac262846503cd01860308270879b1d6c44987aa877330a4395405180a226b20dbc1b70b86137c309872887631b1c5f084df0a4e2f0c39441c9844e1cb45e184c3039106e624981b887130f6c4d7422b8d8e08aa1b6cd1b0a950d9668d857c86bb346c25b43579a3215f2199c59b07c10c862cd8d0485ff16341f042dd8b1a341214acc4905290b56624870a84f709ec61042af84f6308a005c27b0015093e1278c208517093c6114269849e002a131c36d092108fe1b68496844f0db460f42138d7a122a0fec6bd08f106de113848a836b06dc0da40e981d2167a0f6c0130771028e11f80a283d725fc16a41db842626a20bcc3e3135d055e1ae89b282ab07ac0ab413381a60f4a065c17902a900de0658309033200da06ec3d1093d030e06e81ed1352064409983cd079e030c0ed82af0711076e6298bd904f630a40ed82630a8e10f435e82dc83db04cc1e589af02660f4419289ac826703744d481ed135e25fc09989b1086226ac1ab88f9135e03744d4843113561dec0f6897f026626c42fe89ad0376184419985ab0ab507b606e89a903220a2a099c0dd135211fc22f89af01ba2f6413d89a90c5e0c441848307063a0c8427786bd05ba157c1348bd904f61af416e8c231352064434382af03fa04cc14c81ed01860a3c04680db0d621962134c2c50e9a151c629868905fe09a427789a906420c741838309062207b4358808d0cb2036a17fc6e7169a17a43718b390b4a109c4d6428b98a62f6413d8b4d0a12089c13182dd0a8e308c31a86868373146c29240dd85fe0ec405e84ef09d2139c4d781b904d20a2c1888a1b06360c74190860d01ba0d941e885ab0b52156c0a683f286cb18444d6428b83720a2c4d782ff07a20d942d585a90ab626c423f845f0c5d0d961d884ef03721c4c34d857883730a2c0ca82b305fe27fc1e880bd05321584024817b08d20c1c10881ab0372070a15cc3d107cd0a2e1d889ff0d7a11e45eb827b0da62f5c13d84ef05fe0f441d88b4d044e11e4293855f0c1a0a2c350874d08d226bc5a6822708f2149c389869b0c3e13ac4ff84ef0dce1cc434985ed136226b41d1858b06ca224c36b86750e721b3c282806305711b4e629850904c6151c2938c2309ae1a1a306c2d5135d1496292826285ff0bfc4d784eb064a26b217fc6bd030a18d434c8c2918a60ec423c824f0a12098c2a3843d0a4e0bfc4d78981062626b21d8c3b10c1a2d3411343b18762314c5e18251049e157c61182630a8e135c34343b1935e1b6c1d886d28db725fc1ab43b1935611a40c283030d3613ac1d889ac8da701240b789b086af0d5c3bd89ae86af13ac34d80490da626b41b289af0b5616a41ab816f13611b4e30889ac8d8f089c23c46b186ca26b2350cc23183e096a343cc290956191a2afc00b1846146a21ecc23186a10f2284c0bd03b60ac41c441db9852002c28e851b0956305461041d98e6607640ed874289db120423f840a82ab055428442db85b613b206fc55f01bd0476052811c827b060409e40a5814a0fba341c03f13591a06382835a8cf32fac5f684d10a1e1a0c0e4c1cf135102b605681c90e7900be4d5836306a5) (ReplayFast.packedGroup 6 0x1dec19584ee820f041c277851e818f2d3459b81fd182a093c4d283a10c8e031c115844d0e2106de20a84170525069e02389ab1362062c03083da82f726c422f852c82571034359412982d2171a08acd490c1a1c72063c1fd182a093c1d086470dd208aa002cc15169a06dc60e8c31166e031c35982d5000a1bc439a823e820f0a5c0bd40c7836e307459b89a518621acc16a844d0dd9018615980c700c1033e127851481671b4c14d40ad88fa1ab204ec9a9182a07f41278329074230a460e8c3117ae2f0c19e812b19ee1b042438ce919fe0fac04e404789d626cc4d789b1077627fc27789a508c20e8c4d688070cb201343a389a513fe26c41dd89af015a11841d184ef09d626cc02389ad100e1964629818d1a662d346b284e709d2305459b8c2902520ef43b08ceb0afa0c840fe824f06520e8428a82c506660ecc14b89b1028e2f0c1ba8d9b1b82043467081fb1a72041c08a8cf71156069a056c0ad008e00ac4d840ad9b4e2d3461483bd03fa305412783290742145416289a5135e13ac4d989a903d6314c0568333113a35944d883bb008e11f44ff84ef06ea366c6e0810d19c233a419083ad135a201c058814708c20a5c35683a3061e0c340bc804d031a16741f082b71a66166c05989a5135e22744d98d65069a12a406782bc8167351433e8d39019e1f1c3e487b9068a0b0c3018582816326bc05980b10b461292067cce919ee33fc067414399ee1b0208acbd7028626a2067cc15166e269439e80cf025a0d5424482650229103620689ac88cb30542e086fb081a1192243cc15065230745eb89a917860cf437343eb819e121c39e42458cee0eb4256860882871c0c011860d025a1c5c378827f16c22d7c132814307d504a64d48c15169a30a45eb8b3717860cf42888329183a30c44d28285025205a42ef8244881b11342d38660808f011c4d984ea825326a460a8bc317ae0cf42068329183a30c414286230251153e1aa82848a231cac2fa840c815b305459b8329183a30a46188bd7135202b44d243bd982a2cdc1948c1d186207f412783a1134a095c14a83bd06a9121e011812d090d10f63ff843c808f26b44d589a50732011a218c25708620a5221ec76301d10c4e1898d38857b34e435e4233813e03d436786cb0689011e27789ad008e26ac4d289af100e225c13b85a10b46024c2754133832e04ca0d3cd450ab214746a4829b06f611840d381d904f208ca083c5130a7e0a6c15e84a90a7609e408342bd9a8a18a4288837b04de08ce6ce854e820f0dec08340ad8c7e1b9a023c4eb169a26c40c289ad134a26bc44b81fd182a093c1948c5303720e842a386891a660ecc67a89ab183a2f5c4d486551b82359427784e709d202043a380ad182a2cdc1948c1d030a26944d589ad0caa13bc0408747185230c46b28dc1136211841dd8147049613ac5a68d9b03fa093c62981b90742151c3448d3307662f5c4d484c3087a182c02389af134a26b444b89ab09de0d32023cd450a3a0dec27484e71362051c2308297030a0dd46cd8da70a9a11c433483a905b236e4368829b02b217040ec81ab008e0cdc29640ad97860fdc119833d03b21b9c30580ad1a72181c15e8d49069a351232ac4eb169a26c41ba89ad134a26bc44b8d9b166e07f460a824f0652314c0dc83a10a8e1a2467a89ab183a2f5c4d48ce10d8235946e084ef069a02046d386eb06ae30a43738c310c7f190c35983bd8bbe18fa15ec29b1b3614ec13c82bd07790efe17d83bf040102060668081135e299c346403184ee00c417843738eb623e41b9440d966e2694332872a8257095c31186f28253305459b8329183a30c44d2840d025204ac0b48654881b30541948c1d18622f5c19e89a90582103437c46558912195237cc0a30c7e0a12379c257052a05a4160872a8ccb165c11f840d02561222122cc1517ae26a41428245014517361bb826a8a9f1994163854e8b1f1b9c2e6858f0bea055225accf5096a26aa376c489047d0ffe46983fe8b9b142437343bd9b3626c46ce86650b9a0b641d483bd0cd11bae4ff8746887b10f435986430dd31cd437846e7985230c4359838d08790ca60fe8328870f26cc40d83868dc726cc409896501f51b764d989651002107a36dcd330c8119ae1d486688ca32d342f48154862702b4189435799c235144d5831319d20d5c1d685590a3a19aa18cc0e106321942211c0bd062d0496215812508451b4e392815886af0a341ab4479936211b423c46bd8a76181c335c2bd0cd5153e238854e8d63073c32d46a19a9203bc38e422b839e08aa1dec3bd0d3b0dd42fc45c39b3a170a344ccf513560a34294467d8a3a35241bd851b0cd7153414d84710da2153e0048db905b20ea2163c2c70a9d19961638dac8bf319ac2a745c38cd636b229fcd4f1abd14766a6853e8a3735346af426984d21472005c00b0a39124e249851c8a2b09a428d449f8016146a238cde908e1100e6f48514875337a41d4434192fe26ca19fc33f06810f06007840281d3034c07441ed801e07b2131c49f13510556113826282670f040aa40b5816a04ca1b6c36d0c15089e1098226845708ac2e143cb876614ea189cce10bf105f60be83cb13661a6c4d7897f07a20c4c4d64655847e0a12302c69b0e2a09b21c4c9ad100e0aaa0bec4eb13661a6c0be84ef0bba18120bec17d1359))))) (q (q (q (ReplayFast.packedGroup 6 0x1384347426d8b02138426c841d0821085614d817d86f609b2032c06509d626cc34c89ad129a26bc403817d135603220bec4eb13661a644d6894d135e201c1c284d9071613bc1ea84e709d20644032829902fa00c415980bd032a0c5c2b0821507f20534121438b80ca05f4184c9b10532064423f830506120c1c05e859d062d01964d689af112613ac4d9880705321a644a6819102fa11fc27786e30b960e141ea84d9077206ec461855b0d2e060c1018131019a14c427285d505660ebc23183f10ac201543258065010e0e2a1dcc4eb13661a644d6894d135e201c1c284d909de0f5427384e908fe26c41b289ab05da104403383b3817a12da0a5c9ad100e17cc0c1814a875b181c222853e86cb26bc4498807017a0acc1b2427f8b860dd413f439b83de05e4252438d8b361acc109858686cb1dec1aec4e501ce0ebc325433598a61aca189cd33066a26b2136c6d10bf209b217ec59b047e0dec2a6825b00120ea413283130da10b1e011812d063e0bf213fc2c704db0994136866a821f14d42a8825b00120ea4132827f021e16fa1adc29b06af1b44132434b9a9234cc16c433582b2146c23286c8865b09ec24f42af85460aba195c293055d0c862c682d58a120ee416a431f80461834378409982b2146c6aa8d570b82352443382c101321c72189c29b02b2146c23282c2861712542ed424583f61a7c12242d999ea0c4a0e1c30303850b0e24a85db1a910af614685b2831b0a340c642b984ae0e3421842ab982a00a20bfc01702fe0f02151c1fd0d620ca2149c3010d8e109a13fcdbb081d09b66dc840284cb36e4207425f99d60c8212dcdc108e1091e33b851c848b0d7428e423f87661472115c6770a5d089e1ae852e842319dc29d41fb86ba14ea0f5c22704b50726396825a836f14341b241a78a1a34ea0c6c73d1a75001600281270a161574231856282cb09fc25a40298052163a065c029019504a61f18354805300a40e4411f83721a22088cdb509f6231c2d7402589d6009205bc7c70815022e4d9894d0d321b72040c71708b5011e3378673048d00a61158328804b26b44d28025135e225c4d98807000a04444d58399023e26c4014845f07761ae44a682a30d3213bc4ff80810b960e1413b81ad03de04a4301816b02e2081c4d78807005225344d288970aea13cc34c80050d721c8c2e282f30dbe1b140b286bf000614cc135817b09f2011c04b808b073602da094c747004e18bc4d88297028e0c7a08fc9a5135a04444d5803109dd04464d689af000a2694176847d060604344d884ef13fe0bc401883dd065a08ba064c30308d206141ee85ca804b26cc00289a5135200941a583991359009601289a9000a0d2c06489a5135a13bc018c9af112e26cc4038030804b0094277404d99d217b2012c9a9136600144d289af06961dec0bc89ad009a00943084061936625fc1c34005800a07d44d289ad114626cc0308005042e08444d78807022226cc4d28061135a26bc40382aa822326c423083bb054e0fba012c5a30049018603089b303ea0012030c0c9135a251c3ad89af134a227400281f5006a018427740cb8a0a073a01dc9b30222132a002c03b09d626cc4d289af12fe169406581291362001438a869b04da1a4c188877b023e26aa094c9a5007626bc27585a5113a26cc4d6844b078e04a42b588c3030504a64d9880706b6055a065c9a9007605f406484eb136600ec4d7897f0196269208fc47d0c59045e3308158822329c420f4107935a251c257403b89d626cc01d84ef135e03244d280cb935a112c2b580619366201c0588092807713ac4d7803b1366259434c84ef0dae26b201dc03b09dd01364d989ad009a201c214403b807626bc03089ab09d626cc0c282b1134a26b4403851f0615018601d802b022101364d989ad085a1d3c2fb403b89de37044d284eb136604444d7804d169a314c6708c29166e07f42558269054a26ac1468cf50a5211844d6842d071218ec6cd8d6500c20ca414586870a8e1b04094803b092e099439a852c80c3201c083404d935a314c6708c29166e07f42558269054a044423e81850d5a0184194828b0d0e151c17f8b4d135e11841dd841309d626cc4d284ef02f213a42738d6505da0dd46d38dc10d32351440386d70852024c02684d91b36104420a8117092e00ec6748321048a18a41bd854d08e219a41d482d91b721b4414d829707c20aa43a181591a66047a030c061019613120c5c227186104a66d3837506ad04464d284eb136626c41c489ae821f0dd46cc40f98dde16da067c623025103260148110818f11b435a404785f20ae2014c9a5034e00a41cc89ac805326b40d38047000a26940c8847f1362117c1dd89af100e1dec0c582b3089e13bc04084e909ce0be418d868d0af207cc064848b07c203e408781b6800b04444d68005034e0e644d24005822226944d688a303fa30540678ce118a60a9402382b31362062c1ba81a71b360eec23f81911aca07ac6a284ef09d613a42738da704be0204699814708c20a5c3a38c29018e151c17f83b3005200144d7877b100e06346b2853903f6190428e837b0a9a056414d86d11b72100c33483a91b820b62002c52f17860dec002854d0b36056414d86d11b72100c33483a91b820b62014c1d90dfa00a40d541fb832211fc03084c50f720cd42c241eb935e) (ReplayFast.packedGroup 6 0x2562e48d450129054615482be822b192c04b82a9072d038e390808b86161b8438e406593560a346708cf50a46095c2948641047e05e2030c9b111820b2201ec03d091d002e0058115135e01840a889ac80c3002c23489ab135a038c1bc80610016038c024816e80c326c427580bd011604541cc89af100e01944d4800b00920a7434d897f00c215bc13b889f0462036a071c11501161a6c4d7897f135a201c03289a90e6215ec2d585a901c613ac4d6808b00ca26ac0058115135e25fc34d880702c2227c14e839913521cc42bd85a90b56187c4a684a10d16257c3368225075e22a41bb826b02b6180c33386250002024417b818a81c726c407184ea83170614182827d04e6120428080630a4215b404d813c82c301944d78115011626ac4d6818b017a1a6c4bf880707aa0e640058049053a19240b0418b93521a6c398897f0af616a42d5880701c613aa0bcc1590536030a04fc09f0d65058622b822d08f102562138101012905566998707135a091438e83b902fa12a411c41538c0e0852045c00b011604544d789ad02a3201c4a686990191022e4d6808b022a26bc403894d0d3225941c2408b89ae022a061cda707b5022e6a289ab00ca2f5c5a6832b0bd204544d68d3318a6002c0618d6518521a1c25585470d12022c5e1829d009211a40c281a309d605446d384ef09d2139c01881d916720dac1f186b30c16056414d82d7021e09e46a482d908b619e40be816f1b310546005808b08d2012431381471361022e4d589ad09d6022c0a8803109dd054662984eb01160a644d680651352045400580c317ae2d3419586870a8e1a2434c84ab1852351405e85e9135e201c4a68d331672186c1f186b30c1608fc27789ff09d2139c2e5804908d205440a981d9035608c40a086370df9054e34c89af070e26b46d384dd100e25346b28159053605f46cc88cd119613842b989ab135e26b4403856711261dec30882fb02ba10e20a8c42b099a0442045c4eb00ca26a400581150186314c5eb8b4d06561a1c2a386890d3212ac61489ab135e26b4403894d1aca26c46cd8da702962ce42168723030a162c3bd85390e9e1e6c27785cb0cea022c0b581710cad052e1ba8d450bd234cc62983e30d66182c11f817d053605640c2858b09d2048e27381d8822b26cc27540f58d6617a40aa409f9852178a04acd451a6626b40ac851b022a1c92045c9af045207bc2f340738a6e10e2005c9af02f201944d4800b136226b440381bb029613bc0a986970cce01cc275400b801600ac005814b050605e44d689af100e224c27789ab0cda09dc1d786ff0e12027c15880950d5e1a5407a84eb0942022c36784ec811711441dd85d102a2048a005c18b077611f400583110c5e1182005c9ad135e05e440380651352052c39888930d3625340c584eb077613bc04584a109b217c40ad81610502106c20c812105da0eac23e8d45064a2f5c2558c29001634cc6708d650c0a0f1c21d844516721c245a68329055e100c05b84df04ae33dc29182ff0d8206f420d8da7071609b41b581e105120f6a0decbc3037a167c227418b80ca2f5c2558c29001626a40a5873102f226b44d78807112634cc2778ce11aca26ac67a828d069e0abc1cc866d04ee35145a68687167222bc2d585a90e1217a429184031b4e14a412b83750c821b0411f84eb01c60f6c6cd829b077a056414285c10df6077424c8bc3044a174c0c1c9a90b8219840b184670036150c135864f02b617420bcc9b309d502de3e480b68297135c0bc89ad09d613bc4d789b30d32369c36b895f12c6201c4a6853d19c2314c0328bd7095630a400582a5082e224c6998d65135226c46cc814b0376041c2258389070e230c5e186970306057459c8b4d0522139421f8329055e17a40c581d1118a23dc26f86b31b6a10842a3859b05ba116c17f8495016702cc07783b882f3085c4d589ad135e13ac4d9880709de253429e83d10d321b5c26c841705da17bc14084190242105423e8ce118a601945eb84ab1852002c15288931a6635940c284610d5a0e8c27484e7061e0c3425c80c5092211145a683010656137c2a382ff089e1acc1f18b390ac202c40bc857500a20aa426082070e8209c404d8382842f26bc27784eb13661a644d68807129a14f43bd889304ee11146708c5300ca2f5c2558c2900160a9415786870a8e0bfc2f480bd0dae13641e884171a663594230844f0d660f8c59c8147054e02c40bc857500a216f4245846b07de05ac1798217046a09d430b86df0d8a07fc001838f08a111c615b83b70c96119602b8266889f061414e8d9b06ea369c6a28ce100ca26a42cd82dd047e0ef41ed82ed05020a6c27484e70bde05641c58576888b26cc4d6889308960e1c461815d07fd109e699859b0b92107669989ad02b2146c3508162882f13bc4d6808b09d5052e0a589b0823b26c42308147023a16c2207c3f519ed100e1948bd71352190c0c543f5935e22ac3bd88930ffa13921f5c05707250f8e5a6830117ae26a415d818a87b726c46cd837502f9062e0c585f50bc50f062f48354877b33844d58cf5051a17241dc428188fa0a020a5c1bb02950b0623e82ed045d02ce1228d45077205f430680b282cb05940d341bd8a560b043aa873f00a606f41fa43b99a8a16cc123817d0536146c699871e83b718f40ed438b883a)) (q (ReplayFast.packedGroup 6 0x33840fe8c15049e145402f85270742148c05b89a909862ce45eb82bb0b1a095c17f828d05ba08ac2f48b4d09ba0f346b284eb1b4e0ebc3dc87af0f6a33d405d82330b92095461485b318a60d5424e81c7019e13ba06dc4e512e60ddc0c581d70e5e140c31c85d3042d019e0228ce103fa00940058c15049e145402f85270742148c4d489af100e1dec44980bd051a00fc6b284eb1b4e258c4af896509b226c46cd837509de13a427384e50ea2019c4d78807008a1dec44984ef09ca017c4d484c303fa149c5eb8025001630544af80bf18a6135c1908c290576161c59c86b30a7211340b484a706b2098447e83ec80cf019c67a8529077a1b042a38c5304c61cc410a82170c061d3c12a4067875e0eec4d4802505da11f42f8828109361f1c3e4815b082a019c1a2811508ca0eda05fc0250bd22d344d484c303fa149c5eb89af0ef6201c0058c1512c6257c4bf83990e621d4459c821505761b3c361858d017d02de22681690b21017e4d78807004a01143bd8893017a13ac52b84d9056613bc13b835d136217cc02c80b502ba112a022c04500be02dc0c889af100e009414c84eb09b202f418b819509d213bc273859d03ba00c41fc814d0ca6090a05bc0b709dd031615e80b280e723e43ee8072816f009402289af053213ac01880b7019a031408286530485031602284eb00622ce44d489af14ae02dc5a68025001630542f4805f09ae30a41aa8c5317ae09ec19481b90742151c26182bb06420ccc066861b100e077401f8d6512ca369c26c842b01ce040407780db073a0e7c0628c3d187e0974378825307d20b9427480e8818b34cc6298d45093a097c062870707721c74123841d1b32352414d82d7021e06142c5827909d2076206dc045004a13ac01880b7019a0a640a2809101b601220a2c045089626ba074c2870821039e27589af100e35944b28d451b4e295c38c8725093a097c06282bd044e02cc0ac8d990536043416b810f069609e2067cd45031a35241d6829b05ae043c2e7826e818b1c8467a80c8816f26bc403889304ed017e4d7880712fe01142758a5702ae230c460873a808b011426c8965135e201c4d8897f073202dc4d4861f0e62130c5eb80250016305459c81fd049e031401280bd08be0eec14c83290546064423f83fb00be2f6431789f1009217740d584db036903161d08515021a33d46b284eb1a8a369c5a682bb0bd2163406782c50d1203144d4845f00160a6460a81850092051c0d5867504d61b3c36180be818b1d2c146822504560f6c14d81591a661c1a05fcc29187e153a05bc025017a09cc30d80e6808b0094184832909de314c012800b182a26bc403830917ae09ec4d8810d0742047c2a389a908be366c01f8d65053213ac4b28d451b4e295c14f88930ef609dc05e84d71852161c69980450016135c6148c53182a2f5c13d89b1021a0e8408f854708be366c00d801f0b4e14b40a5863b167216e42ab4045816e000c00e8045020a02fc4498299187e113411086c50eaa16e430a40bf82962ce405f80b10b7616e42de80510aae05c40b5879b0cae051c0c281a4816f26c422f810d07761bf41b583db0536056430586b30c461adc378403f804a002c60a89af100e00fc4a380c506122f5c13d89b108be244c0ee8459028a02dc6298943122a359414c84eb12ca35146d381fd11261dec29382770ea213941d084d70a8e047c61485871a66060c4b1895f13520ddc0a28c3f089a188c0b486a30d861afc0eb8315120223d413584b30006087c30e87c10d220efc0d880e9038a057423b41838d66182c11f83db0536056437e8185009216c40a381ab082a077c27484e70e85031605b803f18a6251c4d883751b36244c6b280250016305427589651b4e13640fe8365049e0ca41d084d70a8e047c6148587025502de4a389b1135e201c48981dd004a136423e849b0be20a040ad841911261dec1b280c5092213944d487c70f920bd42388344807f26bc403891303ba13640c1803f0be226a40ad87310c3e02dc33641839a66060a067cc1504ae033c218405f804a02f4005829904e609f402f80e6830700941cc89471362060c22f89af100e244c0ee8459028a02f414c889304ee15a418a8457066203aa0c1c399167207f4012800b182a093c28a8947136226bc40389131286359427589651a8a258c4af84d911261dec1b282770ea22d345eb832904c61c2437f823d042a17a432183a103061b0c2c68c3f00c908964d4896304c6187c16f8182842f1bdc093421593520b7c30f85cc82f30dec0bc41dd89d60f441dd854883a30eec26c8c3f0c461c6437886c308a2150c17284ed08210726134851509563054127419f88d201240cf409f93620dd46cd8da719c20bfc1b5837b0a9a096c00483a904ca1b4414d81590c82166c015809e8257338467a8d451a66190411f837b0a9a096c00483a904ca1b4414d8159025602520dec1fd04260a2c19e81c90a2a151c162833306d60dec16d825f0e0e05640bc829b08fa043c0e1827919c20b0a0ddc61902f5068e2a382fc83170ed447c855c82f3182c0ac829b021e1b4413c85511a92096c16c800905b60ea433c826480d3102c0ad85f100d103d65e180f482c30adc39883e080d30ba4034840a825b0a84024857081030dd4132402398521c742ed8023025a0202004c4ef0011) (ReplayFast.packedGroup 6 0xfe01f8c5280a7013c08e403f936625fc4d680050d4a201c20f402d935a00b40208c52805b009400581f113620a6409f89ad1366201c62980531352187c00b800f0026081c4bf8197026607b40ad8259000a1a9436c841f08b200fc11d8091005a26b4403877f07ae04340df8139036603e2016c667097211f44d4861f07560bb401684ff0ce20462029c68318a501064d986a5000a201c4bf803a807f167425d81e6807b0d841b1833a800b00f44d5847d007e061435689b1135e001427589ad05e213ba01fc4ef004a002c14c8053008226c418889af000a259401e89ab05da295c26c847d06060c3c186802b0776126c2f8828102b6106402e81e70c62016403789a9135a201c25c889305a6033401f84910476058417a82670006015c1d881c101ee0dbc0508127068e1d5407c405d807a26ac26c896507760a0420c849b004a002c14c82ed07560bd4046809b072612c41c180570109014e0f981f1007a13144d54041800a26bc27582f1135900fe05e83ab00160a64047805307fa025c043805d0706167403684b0800b01041e88965007a26ac176802509b211f424d8281075602f42748067004a13644b2803d008226bc4d583d109362454492891f05da00144d684b907560bd405885a10b72014426082070e7e13141f581f8800b13ac48f84d912ca00f402089af062226ac1818925135a12e46d3802505da24541e8849b0242002c17a83b313522f5c1d580bd0d5e30a460a8b4d0d8e00fc670806900ca366c1ba88931a660a64187830d0b3a058412785150a46359418085870be2056c6a28b3906aa0aec14a848300f2314c38485a90b5601f4103806f00e2199c31281ad0122111c02f80050962028409c81b301f20d1a03ec30d017a18ac139407985560bf2034c9ad112634cc5a686c7182a093c28a85231aca26ac1d58d451362366446188c10aca0e6c333873f1672314c166811105760aac0d1406786a600b405581f9022a139a032c9ad1186230405a815d0895017e07e844700ae1932020c3d1007a26ac26c828100be259401e89ab05da009426c84190152029c4d888c3118211f41d5822f02ee070433d830f061a03c40798041135e079c03885610cce0f1c4d6405f87a200f44d582ed09b20c4423e8281014e08ba01fc24f0742191c229865a807b009414c84eb12ca351426c89af007e2f0c0c2805f0036007c24285a700f61dec4d68d3300d20194012800b0532061403d828d19c22f0c1288c15049e145410983a10a4633d429489af135a224c4038d330ef605042d382191aca07cc0f48c290b0e095c32086c1048e019c175803d08fe009c4d48bd70c760cf404c829b0186112c083844302ce0bec23184a30c4d019e0f981f1135a224c40382990a9616744d885950896041c231816680cb01944d68893100e002c0a082190532194c22581070482059c231807c80cb26c415683f7097e019c012800b182a09441278213074214546b2847f08f62f5c19e858d03b20192033c0750ba100f60128079007a019a034c80709b2126c0ee84ee80cf01fc0d480750811017e012800b182a00fc5e18251049e019c10983a1135e1dec02f89a90a2a359427589651a8a13644d68d33100e224c05d897f0e62196421d83c703ba2ce42d587090b52194404989b102de010c37e81d100ca11f43dc87c70f9201a205dc9af135a201c699806719c200fc5e18251004a002c60a824f0a2a084c1d0852300be2f5c19e877b1aca13ac4b28d451b4e136462984d70a8e30a417f858709de077405d837502de012c02180b51b3604ac17e847d06ce099a05dc9ad135e201c6b2803f00be26a4033828d17862f5c19e802500163054128824f04260e8426b8c2909de077467085150a46314c2a382ff1a6602f42f48b4d030a0a6427589651a8a369c4d88d990ca600c431b8b390dfa00a417e8679037902d644983ff05e1019e012805f169a17a40338c53004a002c60a803f1786094412783010742151c5eb8729135213a44b2818509aa139c0ec84ef053206846cc89b11aca26bc2758d451b4e295c4d68d33100e0f9401880c91672047c014836b02f1019e01284ef007e061414c81a1136226bc2758067004a13bc01f8185053206844d88203016a26b2033c067000226b440382f111861cea033c025007e061414c81a11362101409d8049135e13ac52b81e7040a02344d685e100621e1403340b5935e13ac52b82f1016a230c09740678b56138c06c405f89de009401f805f03e6061414c8067017614641f340bb804a002c60a803f17860944127896509d626bc02f821307421dec0f48c290a2a35946a28da709b2338429189ad1a66201c44980bd0c220d945a684e50bba26c46cc85e9075e314c018844305de151c59c829109f60bfc06582fc80cf13ac4d783d1077626c417889ac80bf06140128299017a13bc18b85dd135a26bc403889304ed00fe01f89ac80b311fc1e7865c808b11340b4871905f614dc33884f0807f00940058045135e224c3bd806711f215fc05b83731672017c4d484c303fa149c5eb8c150576163401f80bf066900fe022802500be26bc449877b00ce23e44d483730532201c05e865301be042c1e687d900b21d6c01f896312be036c4b28d45008a019c47c89af0ef6224c2bf802500160a641b98807017a194c06f81050e4a))) (q (q (ReplayFast.packedGroup 6 0x8a05cc02501721c3a011c0c7000a0472009c025077611844d6804100fa04bc0928005023a1164200806900be04844d5802117ae26a40aa84b906062d342d28ce1167204646998023002600a42624023982a09ec14983a119ee26ac6b2854701c6032c2cd80fd009a043c015802282ab0eec23089ab08fa18ba01dc03b0099015602a8024804317740978005024a26b403e80410266224c05689b107a209dc188855e803b008400e89b105a205ea019c025033200ca0a9c5b3023502fe27580be806313ac018404189d60102036c4eb00d9004e275801280a713ac029400589d6001204fc4eb013d04ae275812a80c313ac03089b2818713ac061415189d605520a6c4eb02f902ce27580b2829713ac1dc40ef89d603ba01dc4eb007502c627580b1136500d6275803480a313ac02840db89d6036a067c4eb019d032627580c8828b13ac2f040c789d6031a0a0c4eb06e226ca062c4eb0189024e2758092817713ac05d40b589d602d207dc4eb01f504fe275853c827713ac17840ad89d602b2055c4eb015502a627580a8827313ac20340dd89d60372099c4eb08dd029e27580a6814b13ac05240a189d6028204ec4eb0139026e275809a813313ac04c408789d6021a042c4eb010904be275832280ff13ac03f407d89d601f203cc4eb00f104a627583de824b13ac1a0411d89d6107a01ec9ab007a0e942a9411b848a26b208cc63313490456383810680c700440c0802d0312179433a80630c9d044616089aa821f0eb44d6408198522f5c4d484df0c8e150432d40099b3626c42e1869d01020022083cd450dfa0562080cd45083903f611f869f079503e660a82b881ef227c44b80d8812b1164171404b99ea1d2c6b289ab19c20a341fa804a8113351467a860b012a08fc04440c182b2013614d85171b3626c46d383750181012e026804a80ab0acc02a40f58372038c146852881e706140d0404b99ea3384025809501130dec04440c18a9a0302044c54d011103061ab800881130d6c0044015818200540444009801213ac12d40f186322692077c9af073626ca075c12500490376002848c80bb01744d740cb8196037203dc29900f5004e00989aa81d30a640a8408b81160b62073c00b182a07f412740e3874206e41e940bf88da02fa06ecbd71352190c155400981ba0022005c00b004903761d484ea80a7014c4d94005800a26ca01ac0351365014602889b281b70d244d940cf8ca626ca064c0dd1365031e35289b2818b0b7c4d940bf81d626ca05dc5ff136502d622189b2815b18444d940ab8d2e26ca054c6251365029e1a689b2814b0d444d940a1918226ca04ec91d1365026e4a089b28133250c4d94087925626ca042c6a7136501fe35489b280fb201c4d94079918626ca016c1810b1500a6012800b136207cc1714023982a00a42e48c29004600b45e14071830e187c0d0406f935218040c7406b804a0a8408e406980160092033c01f003626c4167817a80bf26c42308147014a16c202ac0bd00a9013e15b87310ac1012e4d5828d19ea33846a286c10db6091a00bc4ef002e009201fc0c7136100c6005805f084a1164217401789d626bc4d68441009e005c4d581cf1352130c0c2800b0b2e16d4268804b135e26b422089b3002e26ac4a380310f061e140294031935a00fc018404b9362044c230877b00960f441e282e308b214f201fc9af0082135a018c9ad0cf2002c60a861304f6073c4d484c31786005c4d58213074235944d78cf50b6a1344614871905e20104018858718a62ce46d382570d66047c5a6874b07821274390806702de233401f40679b320fd4062404b935e061414b89b102de0684025889302360804106811d08b216bc31d852c809f005c4d581cf135226b45f68beb0cfe1a140fa89b3000a07dc22080fb135e250c4a083ed00b9005e0c289ad002e07d40f881f3136613143808065015a26c200bc4eb00d6073c4d484c3030a002c14b89af009e073c4d489ad00d201ac4d789b3030a165c4a3842507a211f40e188930eb6005c23088cd08260e5200bc4d1039e26a426189ad00d201ac4d7800b136606144a3842507a211f40e185b50b2e058c3098c1504f619e401d8da7090a0784670832d11261a0462982a51b32005c1f8875b1182019c3c0805280cf224c1ca404f9362051c089806f08b20b8c027806680df26b40e789a90986061414b89b10342224c2cb848503c233846998d9b1aca26cc03486130016305413d832d0b6a058c5e184d1083e1094340817318a60a9403789b30efe1e04029406f8c22057c5a685e909ae0a4c61483a10a4a1c642a386b305fe0e341e5837b00de12741aa8b39016216e4028406f9aca0c2c303829b00da09e46a485131a8a103c381406d9b3609fc4d840179366224c3408c530eb6338446188c11aca002c60a8bc3062212e4272839b02be2d341488b390ab617a426b81eb002e04c4614854706660b743d4871902521ee424e8cf7013a12543818211034e054a035c9ad088101a600289b309d5019e1e2811c80cb07d44d981f7000a00ea02fc9b303ee0014237405d91261dec2724053800a014a02cc2990845014e1a8841e805b3054016403f809601242ea402d8e3a0b1c0714017982a121c12480f4802726cc009800f002e00b4035802500160a740f8813b091e00fc22c86e500a5) (ReplayFast.packedGroup 6 0x4640c2846100620f441d184e5015a20ec2dc80da802335140ac80111a6603f2008cd650099000e4d7801318a633840058c15001e2f5c19682a504f60ca426f854705fe0b7400185c1002200546b2804d001633844d7801318a630540078bd704f60ca426f8547003234cc2cd4019804a000c04b8103003226c44d789ad1126338400680bd020e043c05389ab19ee0eac07f85c907fa34cc15482b50e3a342c68681cd04160cfc1a1843708c200a435d4015842207ec36a85c880233384699859a8007000c0c24009987a30fc2268169094e1bd41e188fd0bf9000e4d7801318a6002c60a800f17ae09ec19484df0a8e26c40048015136226bc0098c53001630540078bd704f626b419484df0a8e0024008800311261dec01180b7004a003c4d480bd053207dc0b08085135a0fd46a2802d135e224c13b877b0026314c670800b182a2f5c19682a504f60ca426f85471aca005c015802d00ba26bc6708d9b1362004c629800b182a2f5c19682a505fe1ee46d38375009500ae093874f014a04d407785450bae04643308d33013d008e4d7802d00ba1dec670801318a6002c60a8bd704f60ca426f85471b3626c419682a505fe001408e813308b20f4403580230f72369c1ba804a8047001409983d1005a047422c8893024e18ec011401593560eac02b802513560a640218461028e06ac176843280230094021816e80131bf40e58d9b135e004c6298ce1001630540078bd7065a0a944d68d6505fe0b7400a844d02d21c6400483f51a8a08ac1bd8011005633d42e485b302020a6c03682791a9234cc38e4009802a338416e89af0026314c0058c15001e2f5c19682a505fe07e437e84e9039626b44498d65005a26ac67b83ab0b9200244d582e113620c4401783bb08fa0e8c22e803c801313942d98d330e3a043c14d8d9b02a60dec4d88893001209e423082ad1a9214b422c8d450c7620ec1e4402b935e224c3bd8599005a01745eb801318a6002c00b87c7005626bc3bd8635064d00ae0a78bc303b60f0a00acce105ba26bc0098c53001630540078bd7065a0a9417f89b1086a072c6cd8d65002a1dec67b85c91b4e054200ac02519c20b744d7801318a6002c60a800f17ae0cb415282ff0396366c4d68d65001a17a46148b4d002a26b44d78ce105ba004c629800b182a003c5eb832d054a0bfc37e81cb1aca0fd46a2822b009a34cc08a4015935633dc2e481530b660dec00a8b3906aa127438181a7021e0a6c69985d900110056056802d135e224c27289b1086a07e40e58d9b1aca369c22883bb0502052c01285b9005a0df441d837f002a010410383d703dd00464d683f50dfa072c6b28ce1092a0af4083829b00da351413c8d491a661c72007c025135e004c4d68893017a00b40028191056613bc02c803b019207dc1c28459001e1dec01582ef00aa07e402f400f804a00340c889af002602f415982e70ac1003601280bd005a00140cc803305ea003415989af002613bc02c803b019207dc1c2845900bd0036008800f001a09c4012800b182a2f5c196803305ea00dc67089af0026314c152819904f626a4081810b020a080c4d68c2909de014c19489b11b36161c26f8113086a151c02282ff0d6613f46d3804a806f00940cc852101da00dc00989ae806f009405e829909d20f8401d84ef09ce26c41c0845f05a200fa019c025033226b402380631362044c02d8195006600dc6998d450dfa002c60a8bd704f626bc0098c5319ea07f429380f506d6137c2a38c290b0e359400e86fd0026314c37886b306da030202dc025001606644d6804700c626c408984fd135607f402d852719ea0a3467089af0026314c61481c9054a14a460a824f1aca366c4d88da706ea019a02dc0250022003c00682b300b5019e0058c151852161c26f85470255018e10184ef00a704a4016809301a6014a023c025008e0c3c2fd4047935a26ac1fa84ee805f26ac23a802e80830f140f384c5059500fe016800500ca03241f9403b804a00b414c828f09de0192016c9af00fa26b2015c3af09c9008e4d881470499004e00989b1008226b2010c9b111f226b40948893032601cc05a8200802704bc4d6807d024a004c44982770b5216ac33688af0ef61d44263802107ea0eec034814708c226a40a2802b004a0a8409289ad00fa004c263889304ee03342d585a9028a008c18d831d08ae06ea011c021028e008c4d480710e6200ec0128021024a26b403e8013112609dc1dd82a1004626a403880cd00c600b401289ad018a01f40928013112609dc01182a1004226a403885ab0b52051433688af040e079c033860f007e11641698091098206bc0b6804704d500b63338001005a079c33a826b02b605fa01dc1a1025a067c0c083d90376079400082d304d605b4333402b99c200ac5e1861f018a0014398811d013602ec1bb863b024e1ed43db8506805700945eb8c1504f62ce415183a102322d344d4865101f200ac22c8005023900ae0128bd7182a0cb413d8b3905460e8429182ff1b3617a46a283750776369c2308d65135210046998731000a047404c809b0842028c044859b0f8e1f2401580fd00de045c01d403f804a01241dd8125135a01f400982a101ee09dc2d6856908a207e4020803e804704944d6807d0026131c0208025011a0eec0a382a108c2092c05c86ab08b2)) (q (ReplayFast.packedGroup 6 0xa6c007813101860ffc003400f80a6030a006c025135a02b421485b900a10026008802d08b200140fb811d09dd001e6cc8da7053610ac0a64003800626ac003810d1361001e4d6800313560032001c185004a26b400884590002007c00d802d0532001400b8009004a26b400980010006001c03d801b003e10ac1e8800f00a613ba004c4e7004a000405e89ad000e004c01d82a9000626a403d84e9002a009405e801300760aa427489ad00221164016800508e6133c2c9804909de03ec070800900a5005627780530452009400083d1002a02f414c80190212115431782f9011a0bda00bc17b0c7613bc07d808500fe1b342ab8337066202b433185b901b1003e0128011001634cc25e8d99000202bc6148c150b4e124c5eb827b0c8e004c6298547058a26a44d68da7002e08a459c83290b0e1acc1998d65001e182c07e814d0536007424e82bb0e550076087800f05b100660128299019e090a00ac1f1032e04da008c011004a0004016800b0532033c322806509dd0046000801f00360ab2007c02506060bb423e849b0c5e01dc26484d308aa03a40418075065d0026042807f0d9a00b42778428800f13bc09d4003804a02f40c882b30075000600189ad0012003c0008011004a26bc4d8800b019e04a46cc80130f2a1e2c3cc8797182a2f5c13d80bd005a0a6400b8c2903fa1f743eb865b0d2202042c38257002a26c409489af1352001c1148019006a04e200cc02d0041001e0128c290016305400b8bd703fa196c2c3827b01021a4412b89af1362033c6cc80bd005a0a6459c833901be0bdc082850f000e008200ac18508d20124274865f007608dc0a482a900c201e427784e701de2ce430d80df05ee03ac003401193560d7c1818110801b0c0c0c2846909de0f7409d4007804a26bc0098c53001630545eb827b002e07f432d81b91852161c3598333051a35942f483d10c5e369c23e8b4d19ea0d543a5849d0e420542000c025135e004c629800b182a00245eb827b135a13bc19484df0a8e30a42c3802d0006003c3c5879709ca139c4ff84e9005635943cc89a9001a02f414c810d135633d408f828d0fba1f6c3eb83f5115e1ed43db86911a8a1acc3a58007004a26bc00589ad001213bc0078003021a26ac016878b0f2e13943db87b50f5e02b44ff802b0f2a26a400680bd0c42014c008800109ee16740278023068a16e40ad8449012a04f2008c9ad09de000c015800913521884029861d135e003c3c5802d01ba03bc0114007802a0c1c1828d3308e6182c1238011001630a418981590232001c04c819c80230a6c00880b500ca05840ba4015804a00ac4d480bd009e141c33a858a8023369c27583da801f26b40028011003200444d789ad001e04ec277400f804a0054004800f000626a405e8299077600444d7801317ae26b400e82f5004e0094005801d135e004c05e829903ee0f8415a802b18a6305413d801703fa196c26f8547037230a42c38d650452029421e81411a8a0884359810d1a660ccc30580fd009a05640c2858b0245009e0148242803304cc2774011804a000c00a802b135e003c3bd89ad112600244d48019010a01fc0438011013a02ac01182290b7202a200cc9ad0006005400c83d1135e004c0138029004a009c0478091135a000c007801500320f4422f89af0ef6224c016800501ae0344273801d03f206142c580db09d2077c01c84ef01f6139422c83af0b620e4410d858880470f4400189af002600a4011402b804a0a640794029804a117c05e8299003a0bd41b480f107e60e741cf81ff041e0f82013c9ad002a006401289ad07a2000c05e802d05320014024801d05ea03ec0728331017d008e0128003017a0a64121801d05e90066016800502520e1200ac9af001e1dec4d68003005a00144d88129002a00441c24015935e26c44d6813b09dd004601280a100f20f444d780cf112602f4016829900fe021c05280ab01de04c417b8339087218bc47c802706f20614198819b09a9003e00189ab135a003c08689b0801f0c0c0168129030a11a427783dd027d00260128003017a00b414c800503220acc4d7801309de0f8401d80c91362002401282b3017a0a6400189af00260f840fb8191007626c422f84ef135a00b402e8055075e192c01680050192047422c8314801315544d5400389de00944d7801318a633840058c15001e2f5c19682a504f626b44498d650bd200b400b8c290652137c2a382ff0006014c09d8781016213d46d384e50a622ce40988b4d1786121c22d85eb07fe175416e849503aa074c6cc88f7118a06dc08d8db5029a012c059829b0f7222b40878cf70d460592001c0251852002c60a89ad001e0ca42c38bd7135e004c6298893001a02f40168299002e26c400182d50d6630f4311825d00120244046821d0412088c1e283e1056a046406a80d101ae0614230805f0356139c06d81f900720e441d381e2801326c44d7801318a630a40058c15135a003c194858700061acc2068ce117ae0cb4152827b09be151c17f8011004a26bc0098c531852002c60a89ad001e0ca42c380030d66005c16a89b117ae09ec26f8547005a00145a68729030a11840188bc307a20c7c4d7889319c200b41d18d3309ca1c1c004814280230044012800b182a005c61483290b0e26bc0098c5305aa2f5c449802d000a) (q (ReplayFast.packedGroup 2 0x135a000c9af1aca004422c802d000a00043c0877f014a0e12000c025000626b44498d3319c230a40058c150002169c249801318a60a9405e800901ce191c2a382ff05320f84159801108b2007c00d85e9005a001427780fb027e02b4194808500fe2d342c386b30b3603f40068b3906aa127424a808b021e) (ReplayFast.packedGroup 0 0x26bc00080250026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x44000002000008000004000000008000880049000000820200080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x44000002000008000004000000008000880049000000820200080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x44000002000008000004000000008000880049000000820200080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 45, 53, 59, 84, 87, 90, 103, 107, 123, 158, 183, 205, 230, 234] 0x44000002000008000004000000008000880049000000820200080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j12.mp hpred)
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j10.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j6.mp hpred)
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
