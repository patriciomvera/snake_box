import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fa2f45689d)) (.fork (leaf 0xce19431843) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1e23bc678af)) (.fork (leaf 0x1b22844c889) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xfa1d42a835) (leaf 0x106e0640a))) (.fork (.fork (leaf 0xc214426811) (leaf 0xda1ac2684b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x19a32c6288d)) (.fork (leaf 0xda1ac2582b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1c22844f891) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ba36c6685d)) (.fork (leaf 0x13e2444788b) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x11b806)) (leaf 0x1722dc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ca334648c5)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12781e))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1b235c4c859)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1622b454831) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1c2344678cd)) (.fork (leaf 0x1de1bc3382f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xda14426845) (leaf 0x19222424809)) (.fork (leaf 0x1622a453889) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1da39471865)) (.fork (leaf 0x16a2744a893) (leaf 0x13c848))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xc758730c)) (leaf 0x1822e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1ca1d432863) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be3646b857)) (.fork (leaf 0xfe1dc2b837) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x2023f44087d)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1de3446784f)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x72064)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1be36c6789f)) (.fork (leaf 0x1a224446889) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xc05792f0)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1a232462889)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1be36c6585b)) (.fork (leaf 0x11e23445883) (leaf 0x11762726c))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x1ee3cc6b8d3)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ae35469853)) (.fork (leaf 0xf21d439865) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xde1ac1782b)) (.fork (leaf 0x1762bc558a3) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x1e23a472869)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xcf597242)) (leaf 0x1f62ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(prev h 4 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 8 7 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xe61ac33863) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1762744d893) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1ea35462895)) (.fork (leaf 0xf21dc33837) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xb615429843) (leaf 0xee1cc2b853)) (.fork (leaf 0x1de2bc5382f) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xf15db256))) (.fork (.fork (leaf 0xb212422809) (leaf 0x85)) (.fork (leaf 0x1c629451883) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1fa3746a89d)) (.fork (leaf 0x15e27c4780f) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xbc5712e0)) (leaf 0x16e29c4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1ae33c648c7)) (.fork (leaf 0xde1a433827) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1b23544c859)) (.fork (leaf 0x18628c41803) (leaf 0x114621440))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x1ba354668c5)) (.fork (leaf 0x16e2d459893) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1c2344668c9)) (.fork (leaf 0x1e61dc39863) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xba16c0e81b)) (.fork (leaf 0x1d22e454889) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xcb58f240)) (leaf 0x17e2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1c631c61883)) (.fork (leaf 0x1ca1a432845) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1e638c698b3)) (.fork (leaf 0x17a2744d81d) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ee35c4b857)) (.fork (leaf 0x102a03) (leaf 0x134838))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x17a2d44e895)) (.fork (leaf 0x1822c4578a9) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1de33c4784f)) (.fork (leaf 0xde1ac3382f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x2023846c8a1)) (.fork (leaf 0x1a625449883) (leaf 0x128649276))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xc3d802fe)) (leaf 0x1822e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1b633c668cb)) (.fork (leaf 0x1d21c434867) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x103145) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x14227c4e891) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x19a2744688b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xb355f2bc)) (leaf 0x1762cc49833)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b635c69893)) (.fork (leaf 0x1ea1d439865) (leaf 0x131832))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1722dc1c837)) (.fork (leaf 0x17a2c4568a5) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x13225c4a889) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xd2d9e33a)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [93, 73, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1822fc5b8af)) (.fork (leaf 0xd619431823) (leaf 0x124898))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x2023c4748b1)) (.fork (leaf 0x13e2744d88b) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1ea1d42a835) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xb215c2a853)) (.fork (leaf 0x1de2c45782f) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x12b826))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1422744c821) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1c23746689d)) (.fork (leaf 0x15e27c4788b) (leaf 0x139842))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xb956b236)) (leaf 0x16e2cc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1aa33462845)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1f23d4798d5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1f23646a8c9)) (.fork (leaf 0x14622c41803) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1622b448831) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1c2344678c9)) (.fork (leaf 0x1021c436869) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x13a2540e815)) (.fork (leaf 0x1722a452889) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1da39452865)) (.fork (leaf 0x1aa2744c895) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x120890)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 58 [42, 26, 122] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 2 5 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xda1a432825) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13e6754e8)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b235c4b857)) (.fork (leaf 0x106a0b) (leaf 0x10de14266))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1da3345688d)) (.fork (leaf 0x1822c4578ad) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1de37c678cb)) (.fork (leaf 0xe21bc3582f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x610a212422843084)) (.fork (leaf 0x16a2b4548a5) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x340580a012223846010) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x11e88c)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1d234464889)) (.fork (leaf 0xf21a433865) (leaf 0x129822))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1b634c4d85b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xb155b2b4)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e6354698c3)) (.fork (leaf 0xfa1d439855) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x7a0ec1a833)) (.fork (leaf 0x10d1ab) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1d239464869)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1be17c2d857) (leaf 0xd159b244)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 103 [101, 111, 119] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(bitC h 20 1 0 (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 111] (by decide)),(inc h 9 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x17e2dc5789f)) (.fork (leaf 0xe619c31843) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xee1cc33837) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xde1ac33863)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1a233c6388f)) (.fork (leaf 0xfa1b435865) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xd216424809) (leaf 0x5702e)) (.fork (leaf 0x1c62ac51883) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1c237c6b89f)) (.fork (leaf 0x16224447889) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x11d80a)) (leaf 0x3d85f0b816e2984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610f) (leaf 0x19231c62889)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x14227c4b88f) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f63746d89b)) (.fork (leaf 0x19224444809) (leaf 0x115623444))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x1a233c668cb)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x7e0dc17827)) (.fork (leaf 0x15e2b45588b) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16e2644b893) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xcd593242)) (leaf 0x1f62fc5d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 2 (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 8 3 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1aa334628c3)) (.fork (leaf 0xda19422825) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1422744a81d) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x110619430))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1be35c4f897)) (.fork (leaf 0x1e22c457891) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xde1ac2782f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x18620c21803)) (.fork (leaf 0x16e2bc548a7) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1e639471863)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x11f88e)) (leaf 0x1f22e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1b63346588b)) (.fork (leaf 0xe21a432849) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1822844f899) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x19a2b44888d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xb5563234)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1e636c698c3)) (.fork (leaf 0xf21d432835) (leaf 0x105e04406))) (.fork (.fork (leaf 0xe214427811) (leaf 0xbe15c27847)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1da3946686d)) (.fork (leaf 0x1422644a889) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xd4da2246)) (leaf 0x1822f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 1 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1822fc5d8af)) (.fork (leaf 0xe61ac32863) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1de33c5786f)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1aa34c62855)) (.fork (leaf 0x1ea1d432855) (leaf 0x10760740c))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0xde1ac2784b)) (.fork (leaf 0x1de2c4578a7) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1a23346284d)) (.fork (leaf 0xd618c2582b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x10ea1b)) (.fork (leaf 0x1822844f821) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1c23746a8cd)) (.fork (leaf 0x19e27c4888f) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xb8569236)) (leaf 0x1722dc53837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1ca354648c5)) (.fork (leaf 0x390360680ca18822024) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1c23646a899)) (.fork (leaf 0x20220438861) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1822c456831) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1a233c66891)) (.fork (leaf 0x108a0f) (leaf 0x12f82e))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x7a0d40e815)) (.fork (leaf 0x1d22a453889) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ca38c62865)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12be50278))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xc8589310)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 2 3 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x2023045c8a1)) (.fork (leaf 0xea1b434865) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ee3cc59873)) (.fork (leaf 0x17627c4d81b) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b235c63857)) (.fork (leaf 0x1ee1dc33857) (leaf 0x10d613266))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1de33c658c7)) (.fork (leaf 0xe21bc35867) (leaf 0x12d82a))) (.fork (.fork (leaf 0xb613425843) (leaf 0x79072)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1a228448889) (leaf 0x126645274))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xc157b2f4)) (leaf 0x1822e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d232462889)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f23dc798b7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1be36c4d85b)) (.fork (leaf 0x13623c45883) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0x1ea3cc728e3)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xf21d439835) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x17e2bc1f82f)) (.fork (leaf 0x1762bc5582b) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ae27c4b893) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x122894)) (leaf 0x1f62ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 103 [101, 99, 119] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 4 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [23, 31, 87, 95] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17e2ec5789f)) (.fork (leaf 0xd619c31823) (leaf 0x12581a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f63d4798b3)) (.fork (leaf 0x1762744d88b) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1dc39867) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xb615429813) (leaf 0xd219c32863)) (.fork (leaf 0x1de2fc5782f) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1a233c6584f)) (.fork (leaf 0xe21b435865) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xb214424809) (leaf 0x87)) (.fork (leaf 0x16629c51883) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1ba3344e85d)) (.fork (leaf 0x12223c46889) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xbd5732e4)) (leaf 0x1ee2dc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0xee19c31827) (leaf 0x1288a0))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x14227c4d88f) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ba36c6985b)) (.fork (leaf 0x13224444809) (leaf 0x114e22442))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1762d4598a3) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1a233464851)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1422741081d)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x10e195) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x121812)) (leaf 0x17e2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x19a324628c3)) (.fork (leaf 0xea1b432845) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1e638c59873)) (.fork (leaf 0x17a2844e895) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021f43685d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1ea3545a895)) (.fork (leaf 0x1622bc54831) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfe1bc3584f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x12620c09803)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1e6394718c3)) (.fork (leaf 0x16626c49883) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xc4d82302)) (leaf 0x1f22e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x19e3346584b)) (.fork (leaf 0x1d21a433849) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xae12423843) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1c22844f89d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1c23746d8cd)) (.fork (leaf 0x15a2744888d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xb4561234)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1e635c69893)) (.fork (leaf 0x1ea1d439835) (leaf 0x105603262))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xda19426845)) (.fork (leaf 0x1da2c45688d) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1722644b889) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x123896)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 1 2 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1822fc5789f)) (.fork (leaf 0xe619431843) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1b23544a855)) (.fork (leaf 0xf21dc39857) (leaf 0x10960b414))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xea1cc2a853)) (.fork (leaf 0x1de2bc5388f) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023fc60881)) (.fork (leaf 0x14e29451883) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ba3546689d)) (.fork (leaf 0x19e2bc4788b) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xba56d236)) (leaf 0x16e2cc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x19e324638c3)) (.fork (leaf 0xd219c31847) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1f23646a899)) (.fork (leaf 0x14624c41803) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1c234467891)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xda17426845) (leaf 0xee15c1b817)) (.fork (leaf 0x1722c454889) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ca31452865)) (.fork (leaf 0x1aa2d44e895) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xca58d240)) (leaf 0x17a2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 2 7 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1c631461883)) (.fork (leaf 0x1ca1d434865) (leaf 0x12689c))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f63cc698b3)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13ee764ea)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ee35c63897)) (.fork (leaf 0x1021e42c839) (leaf 0x10e615266))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1e22c4578ad) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1de33c6588f)) (.fork (leaf 0xfe1bc35867) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x640a813024043084)) (.fork (leaf 0x15a2a452825) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1be33c4f85f)) (.fork (leaf 0x13625449883) (leaf 0x13b846))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xc357f23c)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xd219c32829) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ee3cc5b877)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1b632c4d85b)) (.fork (leaf 0x19a2444688b) (leaf 0x13783e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xb255d2b8)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1b635c698c3)) (.fork (leaf 0xea1cc32855) (leaf 0x103e00260))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x7e0ec1b833)) (.fork (leaf 0x17a2b4558a5) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1e23b4728cd)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xd1d9c336)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 123 [121, 91, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xe61ac31843) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1f63dc79873)) (.fork (leaf 0x1b627c4d893) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xee1cc2b837) (leaf 0x1338b6))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x2023c440871)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1de37c688cf)) (.fork (leaf 0x1da1b435865) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x6704e)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x14224446889) (leaf 0x125643274))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xbf57723a)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b232463889)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x19226444809) (leaf 0x1368bc))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1e62d4598a3) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xee19c1b827)) (.fork (leaf 0x1762b4558a3) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x1e23a4728c9)) (.fork (leaf 0x16e27c4c897) (leaf 0x13e84c))) (.fork (.fork (leaf 0x10215d) (leaf 0xce595242)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 4 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(inc h 8 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ca1b432825) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x10813f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1422744681d) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021fc3783f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x14227c4e89b)) (.fork (leaf 0x1822c4568a9) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfe1bc3382f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1322240c809)) (.fork (leaf 0x16e2bc53827) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1d2394718a5)) (.fork (leaf 0x16a2644a893) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xc6d8623e)) (leaf 0x1f22e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b633c6588b)) (.fork (leaf 0x1d21e434865) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x14227c4c821) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x19a2744680d) (leaf 0x1388c0))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xb6565234)) (leaf 0x1722dc59837)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e636c69853)) (.fork (leaf 0xfa1d432855) (leaf 0x106605408))) (.fork (.fork (leaf 0xc214426849) (leaf 0xee19c2b847)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1b22644a889) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xd55a3246)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 1 6 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17a2b44e83d)) (.fork (leaf 0xce19431823) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1b22e44c889) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ba35469855)) (.fork (leaf 0xea1942a835) (leaf 0x107607262))) (.fork (.fork (leaf 0xe214426811) (leaf 0xbe16c2784b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1a23346288d)) (.fork (leaf 0xde1ac2582b) (leaf 0xeddd43a6))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x14227c48821) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fa3746d89d)) (.fork (leaf 0x15e27c4888f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xb7d68236)) (leaf 0x1ee2e45b8a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x19a32462845)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x13a2544681d) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1c23646a8c9)) (.fork (leaf 0x2022043f861) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1da394568a5)) (.fork (leaf 0x1822c456891) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1e2344678cd)) (.fork (leaf 0xfe1bc2782f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xba1340e80d)) (.fork (leaf 0x1722a453889) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1aa2744a893) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xc7d8830e)) (leaf 0x1f22e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(prev h 17 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 2 2 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1ca19431825) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xee19c2b837) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x2023fc4087f)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1a233c4784f)) (.fork (leaf 0x10216d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x7506a)) (.fork (leaf 0x16a2b4528a3) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x16228448889) (leaf 0x125e44486))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xc0d7a2f2)) (leaf 0x3d85f0b816e2c853096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b232462889)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1f637c6d85b)) (.fork (leaf 0x13623445883) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x1f63cc6d8d3)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1b6354698c3)) (.fork (leaf 0xf21d439855) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1622bc1882f)) (.fork (leaf 0x1762bc5588b) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1f23a4728c9)) (.fork (leaf 0x16e27c4b893) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x122814)) (leaf 0x1762ac4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(prev h 4 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xd619c31843) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee3d479873)) (.fork (leaf 0x1b62744d893) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1aa3144a855)) (.fork (leaf 0xf21dc2b837) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x20238440861)) (.fork (leaf 0x17e2bc4782f) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xd212422809) (leaf 0x7)) (.fork (leaf 0x15629c51883) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1fa3746689d)) (.fork (leaf 0x19e27c4780f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xbcd722e2)) (leaf 0x1ee2dc53837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1ae33c638c3)) (.fork (leaf 0xd219c23827) (leaf 0x128820))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x14227c4d897) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1be3746d85b)) (.fork (leaf 0x10ea1b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x1da394668c5)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e2344668c9)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xcbd9031e)) (leaf 0x1f62fc5d8ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(conC h 6 (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ca1a432825) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1e638c69873)) (.fork (leaf 0x1422744a88d) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x104a07) (leaf 0x1348b8))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x1ba3544e895)) (.fork (leaf 0x1e22c4578a9) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1de1bc35867) (leaf 0x12e82c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x11620c05803)) (.fork (leaf 0x1ca2b452825) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1a625c49883) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xc4581300)) (leaf 0x1822e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x19e3346588b)) (.fork (leaf 0x1d21e434867) (leaf 0xeadce252))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1161f7)) (.fork (leaf 0x1822844f89d) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1c23746d8d5)) (.fork (leaf 0x19a2b44688b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x11a804)) (leaf 0x17a2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e635c698c3)) (.fork (leaf 0xea1cc2a835) (leaf 0x1318b2))) (.fork (.fork (leaf 0xe214427849) (leaf 0x20230440841)) (.fork (leaf 0x1622b45288d) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1422644b889) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x10aa13) (leaf 0x123816)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1c61ac32863) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x17627c4e89b) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1b235462895)) (.fork (leaf 0xf21dc39867) (leaf 0x10960b264))) (.fork (.fork (leaf 0xae15429843) (leaf 0xba16c2a853)) (.fork (leaf 0x17e2bc5582f) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xb212423809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14227448821) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19e27c4788b) (leaf 0x1398c2))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xb9d6c236)) (leaf 0x16e2cc53837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ca33462845)) (.fork (leaf 0xee1a433863) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1b235464859)) (.fork (leaf 0x18622c41803) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1e22c456831) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1a233c64851)) (.fork (leaf 0x1021c436831) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xea1541a815)) (.fork (leaf 0x1d22a452889) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea39462865)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12d653278))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xc9d8c240)) (leaf 0x1f62f45d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 2 6 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x18e31461883)) (.fork (leaf 0x1ca1b434865) (leaf 0x12681c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f63cc71873)) (.fork (leaf 0x1422744d895) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ae34c63857)) (.fork (leaf 0x1021e43b839) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1622bc56891) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1be33c6584f)) (.fork (leaf 0xe21bc3382f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2402803004003004)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1fe37c6789f)) (.fork (leaf 0x12e25449883) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xc2d7e23c)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1d236464889)) (.fork (leaf 0xd219c32849) (leaf 0x1298a2))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1f636c6585b)) (.fork (leaf 0x15a2444688b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xb1d5c2b6)) (leaf 0x1e62dc59833)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1e635469893)) (.fork (leaf 0xfa1d439835) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xea1cc1a833)) (.fork (leaf 0x17a2c4568ab) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1d239454869)) (.fork (leaf 0x16e27c4b817) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xd1d9c244)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [91, 121, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17e2dc5783f)) (.fork (leaf 0xe619c31823) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1f63dc798d3)) (.fork (leaf 0x17627c4d893) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ee1dc39867) (leaf 0x133836))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xee1cc33863)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a233c6384f)) (.fork (leaf 0xda1ac3284d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x5b036)) (.fork (leaf 0x1c62cc51883) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1c237c6789f)) (.fork (leaf 0x1a224447889) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x11d88a)) (leaf 0x3d85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1a232463889)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1be2844f897) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1f63746d85b)) (.fork (leaf 0x15226444809) (leaf 0x13683c))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1ba36c668cb)) (.fork (leaf 0x1762d459833) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ae354698c3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x130830))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xde19c17827)) (.fork (leaf 0x15e2b45582b) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ae2644b893) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xcdd94242)) (leaf 0x1762cc5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(inc h 8 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ca1b432845) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x10613f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021fc3b83f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1622bc48831) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfe1bc3384f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x12222408809)) (.fork (leaf 0x16e2bc538a3) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1da3a4728e3)) (.fork (leaf 0x13a2644a893) (leaf 0x129e4c496))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xc658523e)) (leaf 0x1722dc4c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1b633c658c3)) (.fork (leaf 0x1d21c434865) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1c22844f899) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x19a2b44e88d) (leaf 0x138840))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xb5d64234)) (leaf 0x1722dc598a7)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1e636c69893)) (.fork (leaf 0xf21d42a835) (leaf 0x106605262))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xde19c27847)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1da3945686d)) (.fork (leaf 0x1722644a889) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xd4da2342)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 34 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 1 5 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 10 4 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1822fc5d89f)) (.fork (leaf 0xd619431843) (leaf 0x124818))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x2023c4778e9)) (.fork (leaf 0x13e2744d893) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ba3646a895)) (.fork (leaf 0x1ea1d432835) (leaf 0x1328b4))) (.fork (.fork (leaf 0x102151) (leaf 0x1a233c2884f)) (.fork (leaf 0x1622bc5382f) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1c22844f821) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1c23746a89d)) (.fork (leaf 0x19e2bc4888f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xb8d6a236)) (leaf 0x1ee2e45b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1ca354668c5)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1c23646a859)) (.fork (leaf 0x12622c41803) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1622bc568ab)) (.fork (leaf 0x1e22c456891) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1a233c66851)) (.fork (leaf 0x1021c43786d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xba1540e815)) (.fork (leaf 0x1622a452889) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ca38c52865)) (.fork (leaf 0x16a2744c895) (leaf 0x12c651278))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x120810)) (leaf 0x1f22e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 2 4 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x202304588a1)) (.fork (leaf 0xda1a432845) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ee3646b857)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x10d613424))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1622bc568a9) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x19e32c6388f)) (.fork (leaf 0xe21bc3584f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xd613425843) (leaf 0x2102202402803004)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1be35c6789f)) (.fork (leaf 0x1a22c448889) (leaf 0x126645488))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x11e80c)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b234464889)) (.fork (leaf 0xe21a433865) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1b634c6585b)) (.fork (leaf 0x15626c45883) (leaf 0x117e2844e))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xb0d5a2b2)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b635469893)) (.fork (leaf 0xfa1d439865) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x720dc1a833)) (.fork (leaf 0x3543a85d0ae1562884502a) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1f23a472869)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x133e604be))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xd0d9a244)) (leaf 0x1f62ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 33 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 85 [87, 81, 93, 69, 117, 21] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 9 3 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1c61ac33863) (leaf 0x12589a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1b62744d88b) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xee1cc33857) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xda1ac32863)) (.fork (leaf 0x1de2bc4782f) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1de344678c7)) (.fork (leaf 0xe21b43584d) (leaf 0x12c828))) (.fork (.fork (leaf 0xd214424809) (leaf 0x4e01c)) (.fork (leaf 0x1c629c51883) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1c237c6d89f)) (.fork (leaf 0x14224447889) (leaf 0x13a844))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xbdd742e6)) (leaf 0x3d85f0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1151c7)) (.fork (leaf 0xce18c23827) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ea3cc72875)) (.fork (leaf 0x17e2844f89b) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ba36c6585b)) (.fork (leaf 0x15224444809) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x1be35c678c7)) (.fork (leaf 0x1762d459893) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1a233448851)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1005f925e))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xea1941a825)) (.fork (leaf 0x1762bc568ab) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x13e2644b893) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x121892)) (leaf 0x17e2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(prev h 3 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 79 [80, 77, 95] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ca324628c3)) (.fork (leaf 0x1ca1d436865) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1e634c59873)) (.fork (leaf 0x1ba2844e895) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021f43683d) (leaf 0x110619268))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1822c457891) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfe1bc3582f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x14620c11803)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1e6394718a3)) (.fork (leaf 0x1a626c49883) (leaf 0x12964b494))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x11f80e)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b6334658c3)) (.fork (leaf 0x1d21a433829) (leaf 0x12a824))) (.fork (.fork (leaf 0xce12423843) (leaf 0x2023e47b8b9)) (.fork (leaf 0x14227c4e821) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x19a2744888d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xb4d62234)) (leaf 0x17a2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1e635c69853)) (.fork (leaf 0xf21d432855) (leaf 0x105e04262))) (.fork (.fork (leaf 0xc214427811) (leaf 0xea1942a845)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1da394668ad)) (.fork (leaf 0x1b22644b889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xd45a1246)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 34 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 1 3 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xe619431823) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x13e2744d81b) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ba3544a855)) (.fork (leaf 0xf21dc33857) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xae15429813) (leaf 0xbe16c2b853)) (.fork (leaf 0x15e29c4782f) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xa212422809) (leaf 0x5)) (.fork (leaf 0x16629451883) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1ba3546685d)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xbbd702de)) (leaf 0x1ee2dc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ae324638c3)) (.fork (leaf 0xd219c31827) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f23646a859)) (.fork (leaf 0x18624c41803) (leaf 0x11462126a))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x16e2d4598a3) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1a233c48851)) (.fork (leaf 0x1e61dc3a873) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1d22c454889) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1aa2744a815) (leaf 0x13d84a))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xcad8e240)) (leaf 0x1f62f45d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x19631c61883)) (.fork (leaf 0xd219422825) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1f63cc59873)) (.fork (leaf 0x17a2744d895) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ae31c4b857)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1de33c5788f)) (.fork (leaf 0x1622bc56831) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x19e32c4784f)) (.fork (leaf 0xde1ac3384f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x116a2b)) (.fork (leaf 0x16625449883) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xc357f2fc)) (leaf 0x1822e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x19e334658c3)) (.fork (leaf 0x1d21a433865) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x14227c4e899) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1f636c4d85b)) (.fork (leaf 0x15a2744688b) (leaf 0x1378be))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xb2d5e2ba)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xea1cc32835) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xee1cc1b833)) (.fork (leaf 0x15a2ac5288d) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x105139) (leaf 0x1e23b4728ad)) (.fork (leaf 0x10d197) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xd259d338)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 27 0 2 (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xe61ac31823) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x17627c4d88b) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfe1dc33857) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x2023e440879)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1de3446788f)) (.fork (leaf 0xfa1b43584d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x6a054)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1be36c6b89f)) (.fork (leaf 0x16224446889) (leaf 0x125643484))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xbfd782ee)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1d232463889)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1be27c4d897) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1be36c6985b)) (.fork (leaf 0x1922a444809) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x1ea3cc6a8d3)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ae35469893)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1762b45588b) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1ae27c4c897) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xced96242)) (leaf 0x1f62ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 4 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 8 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1aa334648c5)) (.fork (leaf 0x1ca19422825) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ba2f45089d) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1b235c64859)) (.fork (leaf 0x1021fc2f83f) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1a233c668c9)) (.fork (leaf 0xde19c2782f) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x15222414809)) (.fork (leaf 0x15229c52889) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1da394718c5)) (.fork (leaf 0x1aa2644a893) (leaf 0x12a64d498))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xc758723e)) (leaf 0x1822e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1b633c6584b)) (.fork (leaf 0xda1ac3182b) (leaf 0xed5d33a4))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1822844f891) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ba36c6689d)) (.fork (leaf 0x19a2b44680d) (leaf 0x11de34270))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xb6d66234)) (leaf 0x1ee2fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e634c49853)) (.fork (leaf 0xfa1d432835) (leaf 0x106e06262))) (.fork (.fork (leaf 0xe214426849) (leaf 0xba16c2684b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1da3345686d)) (.fork (leaf 0x1722844c889) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xd55a3344)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 34 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 17 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 1 7 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 105 [121, 73, 41] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 10 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb863238b3d0c890b7e16e86a30d5206bc0da8877106a222216ec6f9168e1bda16dca6314ce2ac216cca9d116a2d6445942c1952e1fcc16042d58dee222c0a5829e85a7211c52989d085a32d0c35281af10de20ec44442cf91f61da430985b8859b117c57e8460859727dc55042c991f206ba163c76515490b160ec852e81f703ec3598aa0858721bc41c888885832a5c4bf86190c8d0ae654e81b5053e214445d404d95421104224804d08d606c215aca99021612c40a442b1896212cc38c42af953629ac3cb42ad837a1d74351869c85572a5c10e807501950a9e1bf837b03610a9653d8a5113fa2a1a151caa514822d8c51e42a1952e020410e80ca853f231445f81b4853b15e4462888c85330ffc26f42978c962a5a14ac41105271464269428f926e0a3a148c325064e06b2147c93b03690a363278a968517146428d879c851322e454e4281862a0c440d6427f9e9a3d720f7c1ef1b2909ee0f78d9284f307bc6c8427783de363a13ac1ef1b1907760ee8ca284e70774650426f83ba327a135c1dd193909860ee8c9a821f043c64a425f821e324a12ec10f1921096e0878c8e84b3043c64641e383c631d212bc1e318e509560f18c7084a7078c637425183c631b2127c00b18c909361018c108497080c607424984063032123c203181509160558bea83ef07dc5ed424383ee2f620fcc1f9179908560fc8bca83cf2ef410a81e7175d090610a8baa847f2a5442a423b951e09ba088ca930221014e549805280872a3c021423595321c8c5978720845f188c54187e884530c740d641fd8e4e1aa437f41f38cfe1a0455841ef9b1200046c5414982922a620f5cbe317ca0212049c5eb01262a6a0f1cc69037a31aa087cc891916043608686bd021e2a6a086c10d153107866528ca703bf04cc36d8a9883bb325c0e18c98815b31546298c2b15aa30b2005c00b18823142005c229015a080c60981ed180a07f45f881f717c207840ef81e303d607bc0ee800b1eb63d645b8400b80162dfa0eec1dd171907be0f78b9683d707ac5d241e383c62ed20efc1df178907860f98bd2815b080c0f680ab03ee07e46138c29182e30446008c0317ea2fb45ed8bcd045e079c0f08bad175e2ea45ce80ad173508be5de865d177108a610181ed015630f461f8c2b185a08846118c1118062fac5f18ac917c908866168c2b182a2b4c60b4215842a2e640db8b9a842b07845ce4203980e06fc60441ed815607f45f740ab840608540f681e703c22efc5e08bb9175a2ebc5d48b9d01562e6a10ac1f9179d080e0fb8bdc83fb07f40fc81f317a107f60fb8bde83f32f1c0018bc883ef2f540dc8bd683e7077c0f68bc283bf078c0ef8bb283c707ac0f18ba283d707bc0f58b9483df07bc0f98f591eae2dba0f9c00b16f907be0ee8b8a83db077c0f38bb083bf078c0ef8ba083c707ac0f18b9283d707ac0f68f571eaa2db20f6c00b16f507ae0ee8b8883cf077c0f08b9e83bf078c0ef8b9083c7078c0f38f551ea62daa0f3c00b16f1078e0ee8b8683c3077c5c781e103c63d447a78b6683c7002c5ba41e183ba2e0a0efc1df03c23d4c7a88b6883c3002c5bb41df970a07765498b8080172a3c5b9400980122c8c00541db80122c8400541d980122c7c00541d580122c7400541c780122c4c005400780122bcc0054005800a2b0400341c3800a2afc00341bf800a2af40034003800a2aec003400180022ae400141bd80022adc00141b980022ad400141b780022acc00141b5952a2a4455641b195262a3c55541af95222a5455441ad951e2a4c553419b80162a3400441979512002a0caca750015064e504800a831f219c003418d90ca001a0c5c863000d06264308006830f216c003418590b2001a0aec83100050566417800282ab20ac00141538da2001a0a8c6cf000d052e3668006828f1b2c00341458d92001a0a0c6c7000d04fe3628006827b1b0c003412f8d82001a093c6bf000d0496349800282471a3400141218c02001a08fc5ff000d04762fc8006823717dc00341198bea001a08bc5f3000d044e2f8800681ff16dc00140f18b6a000a077c5b3000503b62d8800281d7169c00340e98b46001a073c59f000d037e2ce8006819f166400340cd8b2e001a064c595000d03162b380028187159400140ad8ac6000a055c561000502a6003855f0009029e003855d00090296003855b0009028e00385590009028600385570009027e00385550009027600185510001026e001854f00010266001854d0001025e001854b0001025600185490001022e00185470001022629f8008810f14dc00440838a5a002203dc4cb001101ce1fa800880db0a64002406b85260012034c2910009019e146800480cb0a2c002406385120012030c2530001017e123800880bb0914004405b8486002202cc125000901560918004809b0484002404b823e0012024c11d0009010608d8004807b0464002403b822e001201cc0ab000900de0548004806b029c0024033814a0012018c0a1000900be04e8004805b026c002402b81320012014c06d0001009e0308004804b0174002402380660002010c02d0001007e0028025000d00760028023000d006e0028021000d0066002801f000d005e002801d000d0056002801b000d004e00080170005004600080150005003e000801300050036000800d0005) (ReplayFast.packedGroup 6 0xeca17dc00105f508e61108238852b0a54552429385262a8a1b8c37115fa0dca01bc02d006e0dba2a2ca970c922ccc1464543841a2b7c10842ff85fe2a722a0c71d153114fe3918a9889b7136c55244d389a62a9229ec4dd154914ee3cf8a9a8a731e6c54d45378f3a2a6a29ac799153514be00088328a5b274c550452b800a21b2294c8b31539149e0ed85388197032c54b451b8c8e2a5a289c645152d14463248a968a1b06fc3024111821a0442284c0030b5113de0e389b289eb22f454e44f191762a72275c8b5153913a645b8a9c89cf06f407944e583861b4a271c1b900dd031e0638a96829b053454c429b800a0a6a221c4431541111e2238aa08253070c094448f891e2a8a270c1bd0d3907160e28a9a8393072454d44d993aa2a8226bc9d7154113564ec8aa089a3076c54344cf947a2a92266ca411549132e51c8aa48993273c55044c794862a92261ca3f154912ee51d8aa4897313545524255837216e2004c0090a81092655089f707e20f120fcc2550492317462f80ad03f2092462e8c530cee31520fcca971882311461881f90173305405c8c1684933104124410f8a46042c087432b952e15ec19544b599b61cbc66e434986120a9c1a442d385a62a82253ca9d134221c445d44a5881206b224fc0090a8112760db88730b1a15a224bc48f154511e623c8bba84930924624430186023c8a249c3011e4107ae0f58be6889f113c5fb4491817605b4224448d834a2b5c0d4444983720c54224448b9a621eb469944899cba24f472f44879a621ecc699447f9ade08846b6447d9a7e35046988d331a4a2bc468e447b9c0e231c704442d812602441fac79715350cbe14f842d0369053e0a78a98855f0c241d84293891e2c02127c939126a2ac2125c2931549091629181c084632a6c2f482ae844308c440f8a9a8407060c0c081ac83db17a433041e3865e2a920eec0fb0345043e25f83f4818306dc2b440ab86fa0de4557400b88f611f40ee810f03ee321c0f1824b048a002c05581ed040631946338221049e305c60a8c5518a62f8c5f280c10c562a5a127cbeb1806093c60b8c550ca62fd2127cc1117fa303c6128c3918823132122c245183e093c0568c348497093c056824b1872313c0058c6688fb0784658447b9966330a12bc1e1195d07de12b847b0492313c0fb824b187511ee631824918823122124c1f7186e30d411081f983ce306a0fbc1e7048a30820f3c24908f611f40fb81f908f2079a23ec1eb17d111ee2278bf888f311e45db8593177111e654e8479177216445db447995322ee40288bb6800f35ec0038d7c88e737040028dc288e311c415b8dd088e32a7443a8dd088af3a441998e9288ab11545508ef713f23bd222acef507763bda180c3011e3e0fc478e430195420c02229cf3d03b63cfa126cf4500123d1a125c245184a093422781ed18010916125845303d60912229c44f17f911466d782871b5907060e08a9a889f2fcc0498bf48897314c62a868b0d1206d2224c07900dd11165528a41148623e417744418af610d64bf82fc886325fc2bd8877111110be2ba8700885b20fc44844239316261455844218f521e9c14f44199192106220dc5c70ef1106646681b4881f26bc42b440d8c0e18240d7440b95361774331811f0f39048654c871d025e03ac0da411b82360484331412f95320ee4097871c88032a6440c86bb07710c665528a3916be2902114c3190451072e0e58a9a87f70fc455043f989b22a921fbc623102a19821fac28508b10fc652b84f515490fbe33283d107db19c40da43eb82ca059c0d643e98c9a2a5a1f1c10903810f860b3806e87bb07440b280f503510f6e235846d036102ce05780b303590f6620f841d03590aee551887f05762a721e8c665022e19821e4c4ed080a137a1e2c9d115410f060e981b08347068c56281a68777127455143b98e322a621dbc27d08d60ed62318adb08b90ece2e18646875f1d1c3a18ab0875b1d143a58ab0859323ec16443ab90ee06ba1d3c29f036a20d4447439d928224fc0da439b912e055444643958f722ac21c9c29f11150e466708cf6871f34c40eb8d32871b26844b8438b8bba1e72178cb2d0cd50b3e53282f0824b16ec1674123824a048a0a2ca9b024e05143cf43898dba0e1e352869c86bb23441ae43858226047433341d59e120754785438395da08321afce5d0702397a1aec67513650d6e5328a6905c50d667178e44869b3a740e38e9e866b3ca419a433b8822134a19ccb0d09b50cde3d08a9a85cf101426a42d5911622fc17382d483b30764799433583b23cc2199c9ad07e22a72198c60d0c910cbe26e8aeb09a50cb61078ae904150cae54b87f30c161922136c26d10962a82194c6fb02821be20a2c14b028a1bda193c9ad0b1e0bd2192c6070b710c8e0a881470ded0c5e27984d886230d0c57b8344860f06d414f886f106a2232182c7290e5a2ac2181ced708de3b62180cf1d0a0a3c7a17fc8bd165e22ea17ec88916b2221a0eccf2d03b23cba17dc87711f220d44194127824e04bc37b42f98b1e0bca17bc76f0eda06ba175c8f505d50bd63308b3d0cc50bce40a860b0cc10bc65348ab085df1da43b381ae85c30b8454b42ed8c26191a091c1230df10bae47981ae85d32a6c3d08b4d0f310b9e08f814503690b9638c8b470e350b8e46088c31561)) (q (ReplayFast.packedGroup 6 0x1a46420888c81cf1be407386fe8d1f27dc14e468d96821bea345c5b91d621a0475f8ecf1dbd1a260988a988d03159422b81d90ace090419a825e88cf119c557467f8f5206d232fc233155d197636a86d9035d196e6878d248cb3222c5a8888c8caf1ea429b46558ae606ba255c467095611822f0c7a90bc214da329c9a70bd2163c33044d5816e0f0c1d84147878a051c26a415382a604fc29d464f8cd62ce4332464d8aee19c41f4464b8cde177c333464989e612e2323c57b13ee2222322ca97131a15ec54b85cd0ffa146a283c7f30c690fee28383fa816b2a5c33785c7052d02c605880b50359190e3f786010fd118fe07486f682ff06bc31580c082fb05fc0be85e68c77024c33046378fde18d636b87e88c670654558452984d20dec1a344af896612bc2944631826e04e411445d3853e1ed42e9462f82ea05cc2f3462d8ae20302315c6e30dc206ba304c0930cc1181e41b884d0a5d181654c8a010e5a1502301c22d042d048629484e9030e0482300c6df0dba06ba2ffc573018117f608384e687c30c7405883e08983042c291810f09e213a414384c108b117ee08c811f0ccd17e655084d509ae210435781b4831b135c0c683c48bef20ec29743f187e213b426145f5843a02dc0b182168be7105c1fe84111542295425d45f182da05ac2f341cb9536072456681ca894b101c25245ef90222a6a2f6caa50a3a134c0bf817d03591416040833e87c3024403a83e087e30fc42828aa08bd7186c12a45e7857a0afc0d645d9964e2a5c2bf8981018e02022eac9b5136e06ba2e9c2e30f5e0a7a2e8c9b510a614ba2b1ce6b06bd0a96234850f08c5076e4be81db0ffe0a922b0c523021211622afca9701ae01f4065455d9d723b322adceb91d9109de7568e8904ed15667318e74800f001c72945579c72394a2aace391c99154e7068e228aa337846fb44719bc237f213ac27508e1153e69b8d4a8a6734dc6a8453184c23482262cd0b1a41128e6858d2684b3096467b41e183c2334223fccb719a111ce0f08cca88ab32dc665445184b6158c73b425b848615847324243800e157c7274007800e157471d4007800e156c7124007800e11fc7074007800e11cc6fc400788a2090c12d80071b3d11462288de28487114c12185591ac5114e1f985571a990fce1c485551a710e2613085531a45098613085511a19098612c854f19f10966128826119c509460f082591999078612881e119710d764c481c706b901be0dc80af00ee05e4037432591ea17040dc875f0bca0c92092c1b90bb20492180c1bd136e1db41c4404787e6011a022c4c50089039629980e484e714c425141e783ce09ca10ac1e7188a085422a8c5a84a3079c1288453188d07560ea83008ad307542b445658aca15a22e7ced51dc9170e7698ee48b7f3b5477145b99da63b8a2dbceb31d8916d67598ec28b673a0413d45b19cb639c22d7ce591ce116b672d8e6e8b57396473745a99c5e391a2d3ce031c3116967028e188b47380c70d45a19c0a386a2cfc26f1bd907be6ab81ee8b3b35640f7459b9a5e350a2cccd2d1a85165e6978d448b2b340c68b400b801633ba139cc4504a1079e13981e7183909ce60c8c32849b3cdc126425f9e6a093212bcf371e75090679a8f3a83ef07dc66a400b83ee002c66c41f9848232ea0fbc59504ae09cc12f81f903ee32122cac241198115b61208cbc849b3ce412641d99e560762180cf1b060115a678c830089273c5c24945679e2a124a0eacef303a9159677881d488f33bbc23c44579dda11e2227ceeb089d09ee747827a84f33a3413c434d9d160d3422b8e96869b0d3475145639cc21586725855f9c6e1576710855b9c1611fe6fa847388a2377a137cda904dd09ae6d2826a84bb368412e44719b3a096a228c00708e211cc6cd84511b6111ce2398dc488e311c46e941ef9ad607ba129cd6904a5091e6b2824684eb358412140078ab209d40038d5f08fe35c2003c0071afd15666a485579a6a155668f85539a12154667a854f99be0986664825983c232d2128cc590429078622a81e104c2096463d8c5704a107860f08ca888ab310c229cc19185d07ae5d481ea84ff2e9c0f5424d84fe09342298f42849b09347a5427f84fe11542298f4088ab09347a441d583aa3c1c22a8efc83ab0754788447988f23c1422a8efa88f30754787444f889e3c0c22a8ef8889f0754786427b84f6115c74d427b869a3a9a13cc27908ae3a6213cc34d1d4909de13b84571d2909de1a68ea084df09bc13b84511b7909de2398dcc84df11c46ed426b84d609bc2288db884df11cc6e5426b88e2376212ec25d04d611446da426b88e6372212ec4711bad096e12d825d08a236ca12ec4731b8d096e2388dd483df07bc12d847f1af1096e0038d8684a709ec129847f1aed094e0038d84848f09e4123847f1ae9091e0038d82848709dc121847f1ae5090e0038d808483090413781f919020972120c1e11959085610a826b04b6094c63e421583c232aa0f5c247089e07ac1218215048211e22a6ceff09663c0216ac9b70d4e1d742704105823e0b52079c1bd025a0414079454b837201d403745498666254c1d8442f8e5610ba26ecaa5061a13b426e4387837a0e1a2a3c1b9012201ba1f0c1b907c10ece0dc8077061e01ba095c1bd0256041c079439b82b20e6a1b9ca970c22) (q (ReplayFast.packedGroup 6 0xd320b0c9e11db100e666d83ad19b900d666d816119b900ce0198039034900c6018803503490fa654b8297164a0fa2386c72b0e191d863b18761035d05460a881b49043007400d869f0ef62a5a34ace550d2a09e240fce07160e38222acc55904ed0eae43c83aa89b72a9425c8b1109b5206e54e89a11027163c274480d9342198215bc537168a14e206dc2b710ea2a7206ac46701aa036c1ed48099536346c2458d251a751dae2bd876a900b12c422f8afd0fb11ffe05d85e68357140c04081aa878307441e047f986261fb627984de80cf116403384608f7b02dc3bf44879a6234cc24387bd156111f66a0847d1a3634921e4c30d0a3a0f223efca970ffa1f7a2b7c58d0db215bc06047eb8dda1b2c0da449d8db212723efca9712fe15ec28843e39536148c1f147dd8f5e3afa3edc4b108b11f6625884608bfb04b42fe47d781f613223e9c347158e0d023e8c26903611f2640883f48f8b1cd400181b08f8726d443b85f68e632a840d785d50e610b0654b857b05810bee42682fa8deb2a6440686f487db19bc1f647bf8cca2cdc33447838342012c0d24637821a117207ec58f0cc903d607a80fd09cd164e40a863685cf2a9427682e680a301442c98a9c8ee33104056473d8c3e1b7c35fc58b0bfd173e2e7833c8d0302043c185030b9f2c2419f454d8a9a3b442e787710d0116c62a686bf0e7a385c7158e110b611b0e2a686c28f73153434045b38d7e16ca13bc73d0d7e09da227c54d089d0d3635f834c8adb1cec2b642758d8209d212ec6c104b90fce39d81eb07e63542135c6c104d5167e360859e83f31cec0fc41e183d61cec0f041f78e7607da298c73b03d614c21c4c73b03d60e22121c1eb0d821cec121447383d61cec23944538e7607ac22947b583d61cec1f98d4a84b31cec0f5825884a31cec0f58250815b1cec0f580ac84c31cec0f582611a4d16560058594800f1cec36081eb000d15962a6856483ab15340ea45698a9a15a223cc54d08f1115e2a684568b6f1cf42db45b58e7a16d213cc6bf04f109ee35f8e8304f51ece39e8eae8f5f1cf475847a58c2218540d747a1932613423cfc10909cd1e760d6822905060daa1e3ca97078e1b6a3cdc137027206b23ccc38f1a7d1e5e051858307dd1e2e21785750e561e2a3c8c8e911d606ba3c7c4b1020e05223c6c06903611e2e5a186fa8f130c2415383108f0b34c40f48d328f070204281833c8f032a943b28a6b09950abe1e182ae8eff08742a1477d87860c423bdcc550cee314a05ccc15182e02e43078a968dd338d41af86e88eef03ec35881a88ee704c411682128ee33b847638eca8ed71ff437c47519dae1cd476c474f83d61cec128839104b212d46634581933a25c22b5c5810ad603023a5ca99045a1d16085814e83cf20443b181e68e7f21bc43981ae8e6f02dc10e854280171cec659873700151cf65518ea9082e3aaa39dcc7701f631e22a6c54d15451afe7438e850d7e1ce64ca8a968e6f07e40fb402d8c3a178c12a402b805a00ac06540ff8c4216242ff40ef81fe03bc330473593d627a40da4733812617a41b7473190760f122f0c61d0c4206ba1e7c5e11535033e06780e90cc5038654b83cf01c2032a396c667019a1982394ca6b0a4a0dd2326ca970ce215dc3268b310a21195e54d85dd0cad1c963398675156119363268a968e4719bc2ee866a8e4306d42c283ee8e3f19bc2ee86668cf72a5c3fe857b05c10eee4fc82e4872f27dc35882dc85cb0eec55041899116062444441158bd20bd2020caa30e3e010408a813707c2179a08ac0b7043a0832088c2e51531010626a8aa30cf604c405b871f026e179c24182b305520afc1cb821d153a2a642c78040811b26ac0f9899b075e1422038c3db0599011e046807080830ccc2a5807501260d941b0827f0cc60bd423184590556031c020811101ba010c02381148cf702dc38f821d041919e633d867915611c7e55182bd057e1b1a38eca990e4e1ae429f4691853e1a440da471b88b2118413e805903611c6654c87270d7208d2359c29f0d6516c67138e431caa16c238ac29f036a210444846ad8d5a22420fec7270d5207f4594870081bf08b406f47138232047c331470d8e4e06d237ac7290a811bce1818ede8de30474089866282bf336c0af8cdc8ddf040423682cc8ddb34c43db8d328dd712d466384548dd338f41c5ce511ccd085654d829f08420e2a0f3c5e307e902b60f380ad042909fe2bf857b018d07ae13f857f03d51b9e6f28dfa806f336c3a08cdc804f032c0638037004e06c2372ced713d63b6236dc0cb004e031a03ec07d06fe0c42369cebb1d951b463dd81b48d9f341c68746cd89de137a365cd310f7634ca09ec537027a0fd2364c5dd0cc514be41c852e82ef05dc0bc81ac8d8f05ac0b681ac85132a742748b5705111b162c284e88d873b1c18185b91d9e3b7c34046c19b2e09b46cc46bf9d0a0f5c743446788d2119a35ec84713b5086e111821b155d1a2e53585e9046204f429b45b18b62158c2d98e7d0b6a09e434546998f4a1a62359c1b5065e20fc356cb29111d1a7e62a8c5301af035c06e81b08d3b13840d744bd846612f4004428f836a0a3c34dc85112651a663d58ab08d2f3954735407180e2138a34ace6b1cf91a4e55182b281bf04c410540c981be032433144f5953a0a7c0da885109e9) (ReplayFast.packedGroup 6 0x34444804939800a112a480cd1b1012349448049379ca2208a49acd4f048d24ce1c88d111a4924c66158a9718821dec298445388a609d2495c577111524a654c880f0e31241e76b89071db1249e39386ab0df9227644e8a98924b38fc728835f1ccd248e43581af0b160302490c5e50b890f2e1e585268aa715442a94843954a2964421491f934e17a433345458aea19c42a244e18d76138248ec3ed0a89246e199872092331634060490b931a211c44448e782c61dca390c71f0e41227e0518720910b2054485466b814e02941f6866b165a1c7a3cccd3103d234ca3cbc3ed0f2e160c59c866a8d870c6c0f140cd819a03a42a04649954a0c4c32441bf837e06d2094c1030251100654c858f0801159e2b383348a9b139c40141eb91ce11442a686c3113d02e64428799017207aa137c88501721e6413745b1910a239c2d8474f8f3202e43a747b991ce1b0a3d7c8e70f71154e442855287e702e43cc83f28b5322142d44359910a0d620f0c0b903c114c605c87990a610e2605c87990711090e442879901721ebc1214473817211ca229c0b90f32114a3dac0b90f321ed212cc0b90f320962128c0b904a102b605c80ac87231e641c842618f3202e413045958f321652005c7990016340c68c4007910a1e6405c87af000d076647381d8866b239c19a4917910a389a48ac79919fd24463cc8cfa921f2214715490d85e2199a33fc7a70cfd242e30589a70c961c82484c38f1a35241e45481bf0e69240669e8d07098922ae04088aa91ff2a64028878e91fb148c44a48f78b1e0f4409045338a66091a479caa514aa210a478c0f7115923b64d080fc88772a6c08581ca886f10dc21d833e903f37c440f8df291cf3c942928f2688fb34ac23e4297853e2a74159428d852e2c9c14641e983d207940d8459b82de166a3ccccf102e233ca366ca9b1a3a34a43cc42e7954a0c4c17345218a42002228ec51d0d99238e3ee8ece91c3153c13a406f81220c3c03746178c2e21f42b748db8aaa156246ccc5518a61a1c3428ab091af03dc07948d5817231043bd82508ee302e43b848a19a22349445048d38f6637fa3e8c1ad01220daa366c40506361b3239dc4050b3503fe43c80fe8c0704c430146e98b1a1ba2134caa1036209a402646e98c2e18b214dc7d1054e06c41ed829a8d83091c69d8d4e86170c2c0d6436d80aa06c21a6c36b16120db212dc6e90ec507ae3d7834d0e761b040f5825b1cf5091e3d7824684df1ebc13742758f5e09d2129c7af04a516763d7859c83df1ebc0f74725948e1c92132c1b1054e09941a248cf8c1a25fc4b848cd87f6131a464c0b7152d22f6116820a917702dc54b860f0ca50b5635d82d488cb042c23248b9877615ec0c448b7954a296446e84ce916b1cfc32c48b38c161fc43f44447954203e423684469163122472446cf9a7e11f424586ce915f13bc28b831b02de137a456c503034122ae1fd8a55034122a623a84770361105e20b8aa2914f162430a48a599b61d2466e412f9532163c40a812e9147381c4678e0891430e3c69d489f9d6a3aea3e2c4770f89054607381510dfd194e40c86528e031c0459486fe8a7f088429f489d8b0e1cac2a0489b800a06d22c9ca830eb2164a3e2c4750f8916d62da8454913317943304897844e088410946d5812a026436a86a50d76220244ac10b0fb51d763ae875f035d224e54c822d02620ad23d7cd5d044e356a0fbc7af03ee221c66741f783ee33a2443ccdb19ba331c5718cc4910b387c18f8e1c8c2b185431648818baa1a7243fc3fb14a60d0a43dc67d0d0606d243bc165082a1e7a2ecc88d0bb222422f7c221042e0cb40b185ee90eb17a4396486d80c601941a2475b80da01ac1a2452d8e9a1d643ad8a9b154a1464189833a89af2a842968b5309ad21ae30d861f035d0e0e0988216841f0e0c10748698d8e0832301c1630c05219e408860b0ccd219630587e890c70874059820c90c31c9c35586fe90bf087405b820c8c8f20ec32341a9882610544014115934e04520d3c1a7159606a242ecd3103ca34ca42dc34515960d1a2cdcaa509de136a2cbc59b0b2e34c46998d291a3a2bc468d43c5954229541e2485992ee23944b846338a22047428d4197832e18ca42bcaa509762d3426345b781ee04aa2dacc41017202b2046c585011916ce2d985b684f709ec2db425d84f616d2123c24704b91ebe0fb8cea8b6f1ebc2db44518f5e3b0213bc34d1cc639ea137c2770d8207ac39d845084d709ac360826f1bdd20be1358dea8f6709ac6f4434d869a1eca13cce7f04f1200e05d882e844f089c4018a968be308742f881a08db3087405b81310c051416281850481ff1b6407f479781421e5a3c7c12d0f1d1a2e3458a9a8eaf182c40386730cc9174647985d08b8b1d5c2e285ea90ab2a8c154484f952e0f0c15047c391f21f0a24ec573093917f620a85fc82f305e405d831d0a8d079e0f38a9a88ff15b423f484b94b2130a424ca6b0985211620984150359210e3ac84ba907b15dc44748398c3220de40787650a0d0ee673e8278843f163c1dc4219843e086455748358af62222419ca99101e0482418c221041520ae35d882a905f02f40d6482d91ba2a92415c6a709c120a610e81a4904f02ec2714825908e191a2c8c5b30b6901460288591153108ee136823a9047399c3b1c7b31cf2)))) (q (q (ReplayFast.packedGroup 6 0x2c9c44649a5843a2692505c26d068928260a780250291281e03f837f068527fe4ff8aa48f171fcc36b878a940b1b5c430418d95421ac452a818c93ff21245b2878093f7175455249dd8eb2295426743d394a6277201fc3d3007e09924fcc3fb09e61332172c9fb05c9206e54e887110350d266628a99196612d41a449ef82de13cc3c147698a4a29ac269402d8ed200b238dca9712fe1932133c2b5029e009438d404d954206c4133804c93d739a43b149e58db60a9a1e2c6b10789278e1da845d15320434315472f90e22162367cd0f0d9a34ac36741578e5e055c54c45ff835e17842ff49e18666267c1d8480d903218343cbc58f10190dde2918376825306c41e081288d6f025435b405b80a2163c02d42618ee215b4667894d1a2209843cb824693bf105420980b085070a0c20988fc93bb2a9454188e50975276636b81fc93af15ec4fb870287ef024c1fb49d59536204434549af87c2179a487cdf1105e26ba41ec8c5107918561c4861484eb347413a4373952e26341b94909954616742f347b18f62174a39ccaa307fa12c424745539bba154a2edc5db04a90f361e687388fb710443ed48a380f2138a0afccdb19ba12d454c815f11450e460b6877e848f1dc42b68ccf129a11541c8890f1a0e0e2412389090a65274e42e895a8fd3188c3f449d193ee261a289ca97131a15ec289444381f211b422149cf954a294c4e742459536042c12245078e7a06ba1e5c8150a0d089624c82250795273e2ea84ba834703dc0d1405b80b605223f4c8110fd1271e408876510c9270e31d83b28feb0d642d541358fea04d24e0c037114a06d232fc22b0cbd13963a084e4937f1cac37e47b582e61ed2412c98d1049247654b860b0fe60ca448e49bd8436085a02dc05b0299247654b87f31239235e0b288d6937719a459f8662937326342bd82fc90af2a94529885690cb1fcc43249b3954227dc35289b705a52126552876510911f6608587d8919704b40d6804f0569228e0ab81b080d701ac4514135931604d2451c06308b5212e5528759109504d653e8a4f09a104b609a812c849f32cc12746eb9dd2115a0b0c1611dad010e2bf80428ad71aac1f644f78ad606ba0eec3fb03b90ebe11387f3018d093e23f894d0dd624420f6c81103d9054655080a501521aac0a884c8825b04b40d640eb8e8e0ebc07480eb049e13da2d1cdf1153a169c2d18e071c12228c6ff88cb0f661fac4d8cd3b04a507a63db889b03d125ae3d9896a935f37fc2d846b78d6e1a8444049ad81421abc12f4511952e15dc33885108b6339242d849918ee226424d5c5e90a6d0f7e4088720877b0ef41ef83b09353089c28849a58d8e0e0a259c4b31545268e70a85a8933330ac54b8c4112621dec4cbc8e109161f124c9c7c50a62122c47045b1953a377423d8de51c2a16a42d8499188fe25324c3c8471111154e54e8df108f6154a4c0c98d0ae20bf22c3c9f30b0d25ee2c7880c90af175442b44ff8f9a0f421e5c4ff079509362ee833683b30764126497995060e323d7c25d1ca216e43d7495f8bc619823fcc1690ff11856299895f048d16362c6861487e702841f9438d8c460e3213cce6704f12496492827892e720bc6ff469d9cd209e22c3c9ed059d0a2654e829f09ea161c144462b8c561a7212fc74d0cfe1de2120c24104bd033606681b49013202449a464998aa21ec62943178c922c6c18b44b9963612e24b8c0ad08a925ae6ff89179c2a245218dc31b122d0c5e1898316866b3af47658ee108ae0754120833504bd07ae6ff8e150b5216ac0f5495789e602040d247af8f5e399c4ab8ede92a31d3445949178a2e134a227c58f103204520f5cdfb122a252472a81ea866b0cd42278edb1dba0c0c75a855a88e33774238490f9a0e343c25189508aa3395c73544f7884613da238c4711292245c23d8df30aa11f16683838911c2242413a46d59dae1f1476c45b7813a1d9c36a459d880605ac2db426b8b3a09aa0f7c1ef04d5167e2ce859e84af07bc2cf41d983b2095a120c1d9048116a648785a892cb243c7214915921e39020fbc1f71229094e6aa82529223339c4884175878605d22a2c545152d1ba643c86e88a3b05a428e48af87fe22ba453c6e3114d22e624d88b88b27188c2c9496185662a8a36cc1630db10a361468a968e7b21cc39e478f8f1e2a62029c05100a51e5e3cb890092b73154629895b0d3d1f2654d85e90f911ed627784b884eb1ed413a47e98e9a1fa2017c1c1005e0722450cd3b0a651e5e4b088a087e7028c3cb424787e6091a4b1c39109450e2e1c58278922f384c48b47b98fba1ee24b0c95f1a7508fe143823e90370a7c40d432790320c9a4a3cc5518a6251c34f45c58bc617124afc48b1a39153e2a7827492b7001443d495988a23b3a2a7c66b0a9d1efe2c287be92af3b3c13c87dc92a737ec4a4495192020e3c69d45b1953a37c423d85b08b37166c55246c3954a145c36140d981b203520f5ce6b1c7a0ee4728827b104607aa4a7cd5304a522a676b88a91db10bc639083ed05e1253667289108fa308a43e8494b811e07324a4ce11122d251e0e1887a869311541c8417581020d220b9c17302ea06b24a2c3911a21250e620877b04c1250640a821e8cd70e4426244938bba19aa19ac493066924f670889171c7924ee3cc80050fd516c66fd85b09203) (ReplayFast.packedGroup 6 0x172e0d7873f07ed14d65a9888a89c31974270451382061182211c8fb11f21802133c3fd092d04b65a486f6811f2a6408584b10506023c0968266876f0ccc4d083b08677269c0f642998a2e0a6219bc5170675046629d811907e9046e2c7811a855b0cdc3928534813f027c55141b7878609fa0c9c107059904fe363885e813f0aa447489f7108e065c159809f153a1d742b982fd1205027e15e809f016e04fc3cd8193036e08744344197952e19143fe85cd167a144a0c9c791037a179a09fc31f05662a7404f80b7108e27dc47488eb027e26042c5857310e60bf432c898f076e0e4454c865d0326249c54c41938326206436482aa83270f8454d413f94aa027c05b879111d617544d983fd108e27dc35889db08de23a410e83911532197441582ad1536043410784830599027e18f87b105662a740c988eb11d218043ac86b114aa02dc15489f7108e04d439e82d313b61e4444083fd08de043409f82cd100a12cc54c88151056163c302889d15361bd429189e3050e0b644cd83b7032e036c04f8714832723ac2ea82b30e7a2a7204fc6b10fde29543ac85cb0ef21f043e389f7108e276c0c986b113ee0b4c3f78a550b96029c04f825f15361474551419386322a04551813505662a74171884713ee23a4475860101b61ab437f81930845235e2bd8396837f00dc0df815e9197163c4d388190bd2198a39bc16f0e6d149e10184de8447088c293436f84fa0dec1b7410186da04040d848c9934221c4467478987861e22455c3bb0966123a1f4c3e9154922462ea88f28bef214c2fb43398a4a29ac19c488f810227ba364c8bf052e21ec364486d954a23744e743e98baa29541f4484f879e13d2394c3fb09da21221f8c3f104fa1ca21fccaa504060fe21e2c9f70789204e4098aa49087222c418cb53111d12de25484b7155d204e20882bd057e080c18d47d193ca0d0a362ca9d118a1b12038c3fd00e11eee54b821d01951d8e464884e8a5f1cfc2974115841622f408a44c78612281a08ac221022a2a6a1e2c3c5154112e63b1835f1ccd068604081a1115613cc26340e38036005c0e1887b01c50fe655284b907f11ee6086810b07e9166e55284050b351ed630086f88f632a5c30586448f2f26843974745954a104436147438b820a3235aca9909621d12328ca0d1121175e1648aa480130f9c00445bd954a1e4442142558b7a175c12a43498ee20d22316c8730c5917261c786cb1535162630585c9131a19bc2bd87f30ca105fe0d7858902fd18561598a9c85af0ccc16b82d88bff089c3f8820c8bdb07dc65981f88bb7149453844a187761282075c74301d5163605b89a48a930eac2ff453f8c2a091a130c8cb1531061e208818684b3096413044d385662a8a266c7b5154902a605489ac88931fcc473419b83361ec2221c44315410f2e30583ca87ef1b8c2c64317862e2a9218dc31b15490fae408895086732a9419c84d287d32a942668b6109750ade15b8a9a805b23ec016413593fa04d21eec40911ad07a63dd81e887b3237c49043b7879a15221bbc8131539005600c801502bd0dae00f801b02bd04ee09d8aa284232a8475b87b882fb15fc063413b82762a641d482bd057e0dac15f82bd074a0ea40be82bf057a0fac108417d954a17b40be83d90122138c04283e105810dae0bb80de852b148c1db4211842206f406d813b15320acc54e8a8313420a5416488cf0db22a5a14ac73d153908461d485e70122112209dc3a901b62a8c15982bd057e2a740bb82950276163c4d083f7042204ec40a862315460acc54e88ed052a036c1cf8399074a0ea403785e7043a2a744d081bd02f22a0c31188590b1e0fdc2af859301021b6c1ee81b1054e21b41bb4211952e05e40de84490bcd05e654188a7140904ee2918aa307520afc15e817701be0acc54e858f1342285c09d8a1715460acc54e89a10b1e148c15f82bd02ee0e7c1d283a902f20a1c42987d106d604dc418860882f30a5455182b3153a26842c782bf057a05dc06d84af0f862a8450a85e70122124209dc6b5142e2a8c1598a9d0b1e148c1d482bf057a05dc06f839f074a0a1c2ed8483090a04dc09d879b08b21f440bc810d10a202141f08a9712fe15ec1f482e10cde0844386853e8bb70a1c4d0858f02ee082c11085db0f2d1ad625388bf118a1ad43cd809109211ad6105820f044218243cb83d1036a1ad40dc85e30bce1054084879f0322071235ac9a10b1e03fc32e81af0d6a08841e88234942b0ff409b8a14942f2a8c1598a9d057e0af41cf860d152e286c50b82871431286e551860d152e17840de83e10bcd286642981770a461f4409b885e942f2a8c1598a9d1342163c14a82bf057a05dc06d84af0f862a841fe83e10bce1e6c50ac1090f3e125c214c42905990a5655182bf057a05dc1d28294940b0b2446745db8c1224bc1b545bb8b76176a290c521015527d63f98a0489a327d452684d08e4b05c42928a2509a51a8633783e88cd3293439242358e1a08d21b6c14f14120db2268c80109a1044e33781130cd1084611387f3042118ae35a86a10c55117e2318add08bd239e11388e69427231428447f98e921bea0c3c5190ff103663ac8a55099903561598a9c81a7035406c80d307b50226044805d01a906160c2818711192846351876a8eb71d6c436845e941f0f0c03b833e941b)) (q (ReplayFast.packedGroup 6 0x2fe15480bf0f3e27444578aa089df1e444758693153a1cfc06080bf018a15cc474821d02de248c10642998f2223ac3498a9d0e7e030430f8736818315cc3498a9d11d623a424e8a9901822a8c154816f063e209455084ef0531030654b80c10c021cda060c58b0181084675b85ad0b221a5410843d7952e0f5c0654275932e09d23cfc3cd12ba0ec23c7c29f10620f8a3b5c29f0d590f963118a830f2d0f061f282ae835703e41e081aa85132a7443882888c672a5c2bd863288eb3b5c76c89e908ea02823b4c5250a2e133a133c4b104cd1c7e04088ac89e7189c30c820a89bf13cc20884de8e2b238437ec015114a24ea376c6e111651b2e54d88190d7608c2336caa511ea27fa2a3c61d0bc625ea058c2bd0bce02c403b85468c6b27dc348412d825a1bf22bec4110c6910d62be84348207040c236845c8cd31db440a88648c6b05bc26c408b812e022c4fb85730f6918ae3db81d71535136618684d88bef2a9446e884a8bd71b1c2a545838b06142220ec58f0839174e53589aa8b4b2a6466284b5066d1686367894e8ad7250454c454191f6095229ac2f70795138e659802886930d2426244dd9a36114a26dca970dfe15ac19544af8b42169440f8dfe88ab1dc422a441f8bd210764d3866c872b042c26d419b918623040cd83950ba50fbe4bf88710dda1b2c1f1c29f12561c52034c83d118a15dc29a406380c601a41ba4337999e2532198c86b12be06ba190c095013202743b6862a863702040d2895711990b8e4078634856301dc2714293896612c454c86d70a81092e54b83ed066108264388978840f076c171420185d624bc42985eb035d0556552851707fe13720a3cd291a7d023e54e8df108f6254a011caa300462a94047841f083a200a047c2070636008e011808f15461c5c54e814702a905662578aa082ab02dc54b87ff037a172a0a3c0b7152e008c5518717153a0be404982070402178c1f187fe811f02dc54b8201040e008c000880306420f2c0008803049605540ac81eb154226d40118815016e2a5c05d8209040e080431287e515022a8c0d48717153a163c426808f0cca0fbc35c82b1091e0a4c1dd81470ca2230c3344321952e1d941f1809305f2035455141bf8c02271a050c8a5037d00a6683838f08a5008e54c824b050e081c55180a1154a0cdc28b87db00520c84083802281431da4125828715322a8c31281a911fa2a6c05b8a9710221c7c05085f68ed31a4c54e45f7835223f454d88110eca12c405b8a9703d62a8410487f30526123c06d87ff077615ec083869108b214940a2424b849606a455145338fee29f43d040a18142227a27ac3ed0bed136628b87ec8497081c18d824a895f03ec3eb8b6509b1092e38b8a9d1546092c54c80db09ea163c25744f58e2e092c54c80db05fe02dc54b8a9d154607ac5508209040e0804312848f07760fdc46188bf01761ffc17c81bd011e1f2440a83df0bc60b6433285d5035e280c334883b028d092e349824b016e2a5a125c7f30c4a092c408871f15462a741048207040212c406d87ff091e041c09587c9077615ec07d84f10dee0b7414b8741029d092e05d8aa3153a081c10087ff011f2a6c29183e30f92024c179808e829314cc3b58693153a269c05b8a971546052454d824b0412081c10086250962036c3ff848f0f3e1f241dd876901f61fcc35a86ff0af61f5437b83d10e922a7415c84f500a22cbc449476b816e2a5c54c824b0c4a1da640a83f30e2e2a7444289a70b1e029c15c80da8bef1fc421444db8bee2a620a4c625040e14cc26d83390e2e2a74100820911760cec0288a99102217a43dc814909622a8a38bcaa305651c0e07d86f889b714cc1038765154a13cc26d4291953620442f4813c84972a8c3818a9d04962a6c29982070402189405e88bb067601442c582910ec200043c7880285232a6c2f4881113aa04f455287690f920a42381caa3056517de25f81488497092c05b8a9684971c0c0f58aa104961c5c05d89a705f2179455180db0bce229c0de81af0baa0bac2fb47178a660824103820115322a8c35a84b10e82123c1dd80bb0bce1e7c07d87f3074715ec37b424b8a66081c12583a28e072a8c54e82b28b631aac4eb453383522a8a204c05109661c5c0a444078d621c0a1b6c531071e14ca0e5c36d0395008e01181ac83d707ac55184070812200a10fc21f153110a62e3828c849f27dc358876a83d71f1c05b8c2b0ee215b40fb800b152e1dec7748aa306063b1c06d8209040e0e8c1d482a90ffe0acc6208e731bba2a746f8847b049e34542cb84290692344423e859f0b4e03dc3cf8a9b1a36240412987b3115e3c4c0f58cc5153202dc774848b196620ac25a883e83d7331454c8cb3096a091c1af8ddd1bca2a7423d8df11bfe3b1c72481eb0b6238d44128eb6907f24c4299482b816e2a5c3f88303040e235c75b87c11e26243a214caa302561ce4258810708511f1e5518209040e080431280b70ffe0acc54b8a9d134e20ac3e381ec90571b2454d47c980a2163c3c747c7889e23fa3e0c4ed05311ec641080371272057a3aeca9b0eca1f22294c3090a511c9636e8a108dff15ec37c46f587ca246c54e4373952e1fcc2bd8373131a26e4161883f0c022472364c0f70f3d04be3f78396819b04bc06645cd8126052e40a862312f505060a0814b0ef1) (q (ReplayFast.packedGroup 6 0x11ac23244d99bba2a746f8847b12d513264a2801501021e2223bcde5011d10de76b8ed90dca11dc4ad42b580a2163c15a43bf954227dc36e86df0e610a762bd87f110760efc0f8829d010a02a21f8caa10d6229543f889f701161c9439843bf932a0efc437864687d300dc452889a814b2a5c30580a509e90ed67248563076a39521e4ce490b560d7a1dac77107921e7a1d6ce491c7a158c3d740599be22a744b98058870b204419841938806064a1a2cd330c5634c212ac30904a90b4e3d682e884ab0dec1f8852881db0f0c040877d01d906664fb86bd05a611bc1fe87d8805b2a8c098802c829b04c4551402d95460acc5518051005a2a742c7822d0569041e39c83fd08561f62076c08114160f12050caa511ea0fa2038c07d00e1016623d8916805b00b455182b2805b13645528a9d15462cb42c7858b0b0a1fbc6598a9b152e014401682a900b20c7c04f83c3010207c421b85d501da036c054821d016e09fa02ccc2d06da1b2468d8a9b0916166423f86ed04ea2a5c5528a9d154612c41548ddd0b3e37c423d85a713ee39cc7748cc70d6229543ac8f131d8e03641e18309010231040f88eb50332105c4da89b70baa21ac0dc82550bce1d44083875b029a201402c87350d3e13242b688411a4a06d405089b113aa14c41da41999d6a31045528a97010229547638c2d06da1b2424585991bba167c6f88a9d08f6169c4fb845508fe1ac43f788111e2615cc53583c5031a09b412f85cf068a06641bf837b02be251c4a285311a4a22844d8890f0ea2241c1d68384886f027c04083c313ee1ac43f78a55078a0634136883b04be173c07681990f6a02dc13f43b59142243a1d6c6250db507c621b873881b32a8c52a87590b8a211c2ea83c50ed20ff439c842b100a0ed40868287060214bc0d7402d954a2a8c258858f0b161ac43f78a550eb2014454180d90fd2299453486dd016e0b242f9889101b60e6424b81b9005a0e341dd85e7010a25d44be81070f9205340f883ad04fe04b2317caa50eb219b41f444d995461364317489b9136057a494c5530aa9213e148884e849b1ea412646078c0e06d2490c36b12b51366551841109b124762fe85e68bf31cd42fc481f996600dc40f491b823e1de2387c051021a1c3c0a644f5814e13d248ac9f10df524463ac8aa4916b347445a8a9a920332cc2b6441b8cfe106a47fc9450fd9106e20d81b491e725243cf47a18fe229f452887a091172624460888a89df186454184ee889700dc22547b39bca1eca3d8c9450f6215b245ac9451169239e4a289628f671d543d940a98d6229544fb80a90d22029c12f48df858628443d248d786520e4a29ec6b10dc1145e5528517082214f206ccaa501b2130c466c8fb0ba922ee4bf82c904111bfe43785d089df23bc27740fd902a03f218cccc515321f0423986fe817f0c6405f8a448a9f2a6c68e838f0a9d22d669287d3871e1b02134c44704d1146e1a387d306822a5c04289950fe2146a448c89115491d0e3f88742916709d468386ce82e72a940b98316915b1c340da8579025920d6188877d079a20d454b48a78dae24a2451c7ef13b1227e1dd873889eb13d454b43938c660e4a277c97f09dd0c3e110881104150c2e187830a913b204443a4465896211922e8c83b0ba103362c780cd01f9221e76b89e71db122064d183c90b5121ce09883cb153121a625a881f92e219aa3d9c9170f660f2640f8dfa8123024418788a282f705ec1e446ff896a2512012ca9902621d2c01288928dc327dc37f42d58dc20b52432caa30bcd11fe23f894d1222221c22a419d83320674063484b818e03443058677121906de04081b68ff315e43fc483f92c61b0439d883d871e20aa282c3c30a0920e665980ac8d9b32cc26246bd93ee1af228cc1b90c01137e37686cc82d314640b484de90631ff446b482f88aa19aa16bc58f05ad0a2654e899d051120ae68d866a87eb2a6c40783f48fef15ec4bf888a8fdb2a6c68e838f0fb734944d847d78a4a14642b947c79392273417e40ad815a2534488888712e11f0622985a48f6f32cc25a89908b2b32cc2b641ef8b2a07ba0f0c45303c11ece70b89148f3f385c4b245a99c2e16a23b8ce1512c912be41784ae8eab20bc700474f8f6612ba129cd3d04a51cee69e89348bdb17b468947378bda3452005c5ed001507de0fb8d128ddb07dc68a46c983ee002a251c74f094513163a784c48adb1d3c688447f8ee211fa1b6c7710ad902b6056847e81630c24058425984b20db2080c10115311ade3aa86ec8cd31b74334452f813a14ba0bfc86b02fd14fe12c853e8d2b1d9c35b461d950620e2133c2671545150630e854087a70f4c55240d981b22a922d0c1650d910c3618687c08b031cec55243c5878a2a822b9c9dd15490c864db832085af12cc16b43f790e60fda066c3d10199101e36b870d080d13be438858088b30b2446441ef8b2e16840f74453815a15b214cca9b1a3a0e3c0a342759536346c2458146817f02fc45789b281830d8422c40bf8f2223ac3498a9d0e7e23a406082750f2223ac3498a9d0e7e03045518299017e13ba13ac40d152d03161c482748187114c2a940bf826e030c0628573063e02fc1998695026e2a6415485730d262a745118a3711d6206438c88af0e6e0a7c4d7840a8e6f2a844d989f711691a5654d83e10bcd) (ReplayFast.packedGroup 6 0x16820c9c47f0ad9048e1fe80b711fa0d8c15740eb87b2269c46e87590fde2a6c4ea8a6b102217a410a875d0cae14dc3d5828f0b0a15e4075850903e627c432c81230e7d060e0168aa1154612c40c1810b00e1060e004802d1542060c3ac8aa309622a6c53588110bd21ee4038c3c3061201c20c1c02d15462a841fe86c283032a94551802d15420b9c0c1818110c905ce10e81b682ab0bac4244047808e06b20a8c8110c16028a0a6c6c5109d00b60168aa2828307844a6411d90a60552073c5e9137502a66ee8476805b00b4073811d154a105c0a080a8823b104401640e7805a1044552841713be0ff420a83c504da20ec4fb86b10fde0f0c15f85e7050206e450783f10f6a15fc0ce408b953a269c16c402d815200b400483d90fde1ac40458173154a17540a0402d805a0c2404083c3029a07c2016c0a902e614b406d82b3154a002454e85d1134e039c30083250bca186c01687d50cc1039e0048a9d134e295435887ef0a7a00b407385df1376047448d40e78fde27dc35886f901ce002454e89a714aa0ae40a88883098105ce189816882ab2a744d384f08283002446e86b114c21f5c0cc410784fe0e5a06ccaa514d617da054c2b3153a041c54d8009015218bc2c5861f067502a62088009153a269c54d88110bd21d343f786b101b60afc15482bd13ee02a4305802d0cc603a410180d881531fbc00489a710220cec44e891f005a18f431c820301520c5a083c2b301b62a741548a9b102200242f489a70e9a041c30588670c9618f4320878f13aa1e9c552828b08220c4c0f14107953a2a6c40880090bd2269c3a6802d06761f843e5861f020e29ac4ea85d10cae0cc415c86a7019e1c02083c2bf057a05ca047cde5011e38f2076c97f07c503a62bc863e81b30ce432b82910571028e2c28671083d023654d8d1b09161f6a004caa300120234028c0b707fa2a842088aa5082a105c1e2884701b20ff45508411154a105c1e2883b1082295435884d70eb2104c20a82a30b26028c0ca82211022205c40385db153629cc0378893081e0984028823f153a081c25340d9855e0c24076834f0922179a046c08d15362a5c0048aa307fa2a8435887ef08222a9452a84b1082e04c41e289f7014a15ec26b8841080e1d2c1d183230e9206d2046c0091546204454b860b07fa2a8435887ef08222a943ac8a55082e0f144fb88411076023415981a906122a7439e80d9152e182c2e087430ce2097a06cc6010e621a5420d86f50c9a0f341d840a38fde10445528759150608bc21185f2811b2a5c3ac8a8305821704321405f8f0e219a004caa305522a8c07480090db22a6a004c0090fde1ac407480b713ee0f0c040805f0fc61be410e827e80bf0024046802d01b203a404083c30fde1ac404580b713ee295402f81070012017c06c80e907860204046802d15460acc54e87ef0d62022c4fb8a55014602dc10e827e81471be43ea83bf0dba026c0514107855e0ccc40886610cca178c1df87310baa1eec04e8695031a21ea051c9a10661023655182b3153a00244fb80d914aa1d6435887ef00be15ec3d0860b07e20e8c2e081410ef2036c3d584210152028c3a3808c81d300244fb80d914aa1d6435887ef00be2a5c2bd83f107461c5c30885c10e8603a454e80db02821de408f8690811b02341ef40d99546204a04fc3bb091d017e551809f045a017c09885f4813f2a6c02f8107154607ac1e08a9d07860c240aa80090262020439e81f1013e0362083c15500be002455181310102041c1e183e5061207c2083caa3153a0aca079c4950952123a03ec193086604aa02fc00900be2a8c0988523020d017e55182b3153a204c06d82a900122a6c54b87f102620c2429e882513ee0a7430081b912110026551800900fa04c411685f4801300243058a9680132a8c15f8aa3154201f4111828300be148c3ec8469021612ac2588009045a07ac0bb838304360ef411480f701e5017e5518aa103d601f42588523021612ac3ec88fd050608b40988a970c8a15ec18482bf02ee0e0c1338499084a109c28d834b0a420d4c02f81cc844701f409d4211893213f41ea822282bf26c424587ec80fb2a8c550807d153613d40f5881102be2a6c55082bb154601f415482b3153a11ec6f88ddd057a39cc1af8e350916346c7248a9718561dec1b68ee90d920afc659859908fe1bb413a859f0b4e0d6462089011a4a26c426c82d30421057e1528aa080fb188c55184b10262125c1c684f515062a6c3f787e90dba1b7c68d848b0eb20b8c6638aa1154612c43778ec705763adc24d8cb303f2310441c86ed04ea002c2cc8ddd0b3e25c441c82c91dd22a0c181835f1c6a392418483c305660af4264807d153a34941cf82bf117626c42d18255185a13641ac815f0d3e39542d585311142379404782d307590e3627a8a8315361fbc3f486dd0dbe0b2454b896111922a72186c51f093d0b4e78982c584060c3215dca9b09ea2a840f58aa305760e3440882a5857e0af40988267092a12642588a9b0b3a24242c686c7045208cc115854b077a11ac23380930a1e0a9427c880506a6043416982c4871b2a8c1598a9d154204c454b82a90c8a15ec4c6889f0fc6237a15dcaa309ea239454182bb12ee0acc1c68a9c89eb2a842cd8aa288d7197c4de4237852e0bfa004c237001111961fe852304fa))))) (q (q (q (ReplayFast.packedGroup 6 0xd641ff838f153a3ba47398a99096a0c0c6a38d071d8e0b9c1f88d1c87ff3ba41818ec7153639cc71a80a91c7a37746f28a991be2234c54e844f1c920f241da835f1ca205ea173c66b05cd0fc61818e7315320d7c2d68551054a208c728844f1c910b9e71a88e10aa6155c145835f0b5a05ee41182a482572a8c550817b02e20b9c55182a902f60fc43b68a9d15322a5c1fb88bb15320fc40bd8aa1115e39cc71a8d07077e343c1b681f70d9e1d943f684d904aa09ac06c83591a3a349454d838f169e331465984b508aa19ac77488a1015238f409543f195460aa41f88aa282573adc5508ec7060604aa1fcc0a91c7a039a1f8c3f1115e2a821f8ce351a0e0efc6878cc5196611546a38a99096a20fc1b681f70d9e253c0f780d906b22a5c2018a99152e0fc47398ee91c6a341c1df8d0f198a32cc22a8d47096a20fc0548e3d1bba0db40fb86cf129e37c446984d903de03641ac817b1536346c33583f907a90fc677483f087f32a7454c861705de21c471a899d10a60bfc45f88c50fd623842a9855705163adc1ff43f1998a32cc22a8a99096a341c71a83bf1a1e351c41f80a91c7a0db40fb86cf129e13640f780d906b20fc2073cde51d6e39241e483b506be39442c883b910463adc0738aa082272a5c08986a081cf3aec14e86f308ae088c073824082f72a8c0bd82a8824b04940d7417b95422a8c2cd8e35198a32cc22a8d07077e343c54c84b512c60fe41c78a97153a11ec6f88ddd06da07dc12a86cf0b3e169c1ac8aa31362101471a84d9153205ec71a84d9153a061c2778ee91d8e39cc5508303153212d41c78eb71c6a2a7468383c11c7a02a4450866b089e34720bdce4906be16ac34b88151dd22a840bd86d70fe60c0c75b8ec7045e39cc16c44059c6a331465984551a0e0efc6878a99096a258c1fc838f1a8e1b04551836d03ee1b3c4d88a9d08f637c46ee82550b3e169c1ac8a97080738d40548e3d1a8e37746f888d309b22a6425a8a9d1a0e100c6ee8a99089e3ba41ea44038a9e154c71a855705163adc774818707ff0d7c1e2c5ad07890fe654d8a9907f22a7454b8d07077e343c68d8d25154638d423d8df11bba0db40fb82550d9e167c2d383591d6e331465984b50c3a11543358e7304a613641ff8a9715322a6c2278a9c87ff39241af82830d2e16441dc8ee90afa0e521fccaa31bba37c41b68d0703ee0efc3678d47129e38d454e847b04aa167c2d383591a1e331454c8cb3096a115441f83f915322a5c54d844f15390fe66ee8df111a602a471a8e3d1dd20f521f8cec715420c0c75b835f0afa048a1ecc2bd0f350f566f28eb71c920f241da835f0afa39441e2c25d04f20e521e0c35f02450efe1b685a4854b0ee413d82a512b2093476f82c18582090214dc29b03610e965528a6b07490eb65528a6b116d0e9646e84c2872f310441c43959d8e2a8475b830305a50e3604086da86a708fc23c834b8446090214dc27d05350d1e38486fa867309e412e82d2866b20644bd431386662684157430d9342183439042c58b860cd2101c99f10e907561b38e48830732cc23f41819016207455841558c421afa0a6c5e109ed03a623d877080e711ec4d1407186063ad2016c02d09a62a72016c07100e600b41f28aa4805b00b4550807300e22a8c1f28405057a0afc1d284cc80e3053408580e900e608b42c9802d15422a8c09884b1141201c20a6c073001203a447783c30eb22a0c0168aa1153629ac39488110bd2053455181310f7212c424b83a502aa109c402415581020cfa0a6c41707fe1e02095c35f0b5a154412e8180824716b42a882d881d732cc05640e9954a00b4550831309da145c55140e783aa0c0c14840d99be22a7423d85a680e701cc55182b280e72a8c0168aa10012039c03980eb154600b455080091536036415e82bf058901ce0168aa11546002403980e787fa23f405b8363055d01ce551852d00122a6c2f4812314d620443dc85370cae00b455089d5153a269c07587ef07fa1cf407383c3005a2a8455183fd09da0c4c15e82bf026207ac108852709aa080c39c80f30a2a142c235807306220d1c03b84390256179a073c155026207ac44f80f301b605340c189a70b0a03a40734183857210240fd8233042204c41fe8309100a0ef4234846a82ab1a8c3ba8154811f377404741818b720ee412688e303b23b7c1604123954600b45508aa509da0c4c15e82bf07f103ae54e8aa3005a2a840048181150229f40c18123001221540754183805a2a8455180090246060a171c4d90b561a5c16cc59107720b4e2dc88e3049a3b7c12082c188ae088a0c1c009153a060c001802d15422a8c1fe81810a5a0f0c54d89d5102229ac2f482150cae1ee40da88510102140c40283090d0211bc1a1826d070214aa0c1ca9d005a2a845518855030229f454080090306048c07540b9848639a405c42779cce09da15dc55b1db90a9622885be853b114476842918fba16fa145ce571cd90a0e72a85ae84c33954736425f8d92166212ac6c90b2d002e0058596849b3c4c2b2423f9e2615a2111cf130acd086e5418aa4819b033454c42078bf22a820d5c017035507ce256830c83e302b43d841e3849a2a6a0f0c3951531073640a86b6813b026404e84e0833b026c2974167914e2a62048c1670121064e0c984a283331d7c2a041958806) (ReplayFast.packedGroup 6 0x341c1758ddd1a8e095c0fb8cb308fe1b3c4a7874f06b22a8454b82db0b3a1dec09882bd1882200c128832d046608ac055433986722a8a1a0c3090a0601e4248835705c10ce616d8aa101b604c444f850312120c5403c849106ae0b8619c834081cf2a5c2bd898d0b3a0af4489880305c2089c2a1816d121102ae09884b115420ff46ee8de50eaa0c244578e351dd22584484848f01e602a403c84991c7a02ac0738311073239ca053c2511042341c659847f1a1e20fc20480a707d1103e0e1829a8813341c6158cb308fe343c54b8251089620fa201c60b0805101e33883fe880b19c43df44039022124a1ffc58514250fde39e8a83117602640df42bb9bca02a415d43f18f8a154a1eaca970af6235a0abca9d12c104a600f815702510e260c38a9a83a7148c0b1822d0216074c4a542519a0e32cc23f8d0f03260944360878507110f163c283e88713341c41f86c106a717241f443498612140c503852903610ce6136883480ff140c03f837f06120d02195c7eb0d8103a654d8d1d071e03a445043178ce21cac2c142eb83ee095216dc00715460aca168ca970af60cac4d4821282df38d40b742bb9c9238f41da82ba858b0c1448a8ab0830f1d9c36540e9998a0b1454c40b992761372003c0070e8a2a8a039c9b1107a094a003ca97017203a44c6800700e62a743f981670c1615142c486b301b503a655182a880e72a8c0398a9b030d01ce54c8007102a2a5c3058a9d0b1e02e41fb831711ba193c4d386730cea0be42f2807314a60b444e785d514fa133c16d892d1402022a039c2eb15320c5c7638a97153a001c05c848907ca39cc6f88d0718560efc687836d03ee1b3c3f68a9b071e3474692877b18820d244508973015203a412a826b01b201cc7748cc515423adc18181231c7e154c25a84e2862f37c468383bf1a1e0db40fb86cf0fda2a6c1c78d1d1a4a2a5c1a488a112e60bac0548ddd1bca0ed412a826b01b22a7403983c90172001c1f28e73077209ec774828b07290bae55182a885a31db43b786ff0b950b1665984b5105d0aee7288338853b3af414e83c904f60fc20f9c3e703e502fe2ea80be854b04dc0ca40c59d6e0f12003caa3055202e454e8a9705163adc615836d1a0e07dc1df86cf1a8e253c6f88ddd11a607bc06c8a9d08f6268c54b857d06be331454c8c410ef63ba465984b50a7e0314054855301d238fc2d6855104ba001c54c844f07a9001e54d8d1d071e001c13c83948517211c4fb89b881732a8c3a280b9154505ee3058815051504ae4d0887102f102e61548a99153a04ac05c8a9702f618644bf8871152e1fcc36b857b13ee18cc1c981890e1a16c2145c5df0cde10720bdc2a9051639241af8e731c6a37c454e8d0718560efc687836d03ee1b3c12a8cc515322a5c6ee847b0b3e169c1ac85ab02f62a6c68e87ed071e349426c869718821dec23982a5114202a471e8e51104639cc0c38ee91d8e01c2152c4b50cd50a8e75e829d07e105ee05c8a99101e0d7c1458e491c6a30ac1b68d0703ee0efc36782551bba167c6f88a9d08f6169c1ac85ab02563ba47398d0f198a2a5c659878b096a11544b18c410b1e1dec30583890a7e1c8c763825300b202a43a886971c7a39440bd428b85522a5c54c8a9d025602e41fb86ff05ee1e2c3f986d70af627dc37089f50d4a1e942e582eb0b761a4406d416f9c7a0f0205cc0b9154a05bc18b4071877209ec1528071058105ee2be817a84873ba41608aa2812304dc3cd8803012102e655180b9055105a654c88f7153902e605c8aa2824b3b1c2e140b9952e2a740b4860d0ef631040928163071e21c44bf82a31d6a11ec71a8c2b06da341c0fb83bf0d9e351c4a784d91bba07bc06c8359025637c46628a9919660aec25a89f70af6191c089853f044e031407680a90aa6249c71e855703be19741458ee9042608842a3897b1a3a17941218e4907921a7405c825d05833aec14e82c085772a5c30b857b13ee21c44bf82dd0d560b443098392824b2a740b4812b152e2a6454d880d1032178c438897f153227dc323865d15321ba4438897f00d215ec38c81250d2105a66628c2b18822a5c3bd8473058a0e3c73982a31d6a2a7423d8e3506da341c0fb83bf0d9e351c4a784d91bba07bc06c83591be2343c54c8cb3096a031441f85531bce11c471e855705160ee41ff8e351532113c72483c91d8e0d7c18485550b2205a447185c31046156475d855d05763b841a943ff9a3a090c4f58ebb053a0d7c2d685590b2215747708ec7030e170c15d835285833b1c2be85c31d96093477082c0858b346c54d8e7305463ad41b68d0703ee0efc3678d47129e37c46ee88d3153a38d40f780d906b2343c6628a99152e32cc25a8455107e02a46f28e3d089e266472483c9076a154c763835f1ca216441dc855511c6208c2ac8ee905890fc676382c485470a8c55142e78cde0a32151c12b153a2a6454b89f70af60b9c30b897f10e211043fb86470f8e27144e582dd044e1fec40083f1124e077c32e82a302de084c11085470a3a2a6a151c1b9153a0a8c54d81df032a179a1f8ca9d025627dc54b82e710e225fc54c811301d90a8e177835b0545044e54b858f0c1a268408941258b6e0492173c57d1c6a341c1df8d0f1a8e33146598455153212d441f80a91c7a2a5c1b681f70d9e253c26c81ef01b2)) (q (ReplayFast.packedGroup 6 0xd7c1ac85ab0b22136434b83b9072901a61b686ed08fa06044a2405795460aca029ca99004a2a8c02b80df0176014a02bcd4718560db40c186ed18822a5c3bd859508fa253c0128961032e38d426c8a9d08f6377412a82571be2169c46989a31dd200dc75b8e7305ba202405483031c7a3b1c1e0405392122a6201bca971062009454b8a99026600dc45e80bb1546099c21e891c806f00dc54d8a99152e04cc16e8aa50ea617a453580251546099c15e83fd096210ac03e8379100900de54b803708f6014c4188a9715460acc6f88995131a1dec6208e35004a351c6ee8c2b06da2a64663813301d61bb42ca825508fa095c4a785a709b20d64196805701be02f455180bb094a099c08582bd087a153202bce4906be38d46a3836d188203ac376859508fa253c26c86971ce60ee413d8ee91536346c40480a904b60a8c2ac85551966154c4c9801506d60d22029ca97106200dc54b8a990266014c11688bd0426183c113864d05ce2a8c2bd86b113ee0bf41d18841036a1d0435a40539a8e3774615836d03061bb412a8257152e1dec620859508fa253c3a780371536346c4048de50eaa22041e4896101520ed473983b904f625847748a97198e39246a3841d196615ec4fb828b05fa38d412d884106be0a8c4e08559133224a201bca9d12c1009654b8aa110622a5c029897f05ba2a8454c8133006e1c5c54e887100d22a8c2bd89f70312015c012877280af27dc358857b0ffa2a940998a5515361d4c535841b028a08841d4820a804b2a8c54c88bd0146009201bca99006e08b454b8aa102660b74029897f09e6084c1138087044e148c54c810b152e2a844bf8aa514aa0a1425f871b016a27dc55180571129021e54e88710af61ac44fb83930dee1d0435a8aa280af116c20b8206806f2a5c16e8aa51542014c1af8e490e2e2a7423d8d471bba0db466381830dda095412b8275129e1d3c6f888d3134616ac438897f00d22a6c7638ee90ea6295475a8cb30ffa15ec35889f7051611540c48e3508361b9401b894510120aea029ca97154220c454b8aa1013e023454c822d026622f41098025817a2a64349822d1546224c25886b5092e0094043807b00a612841398056813f2a5c55088311a8e377454d848b18560db468d825f04ae0b745528753011a39cc75a8aa1152e2a640c186ed04ea253c3a781330d262a746f8847b11a6268c0928a6b0dfe04544db8aa31dd23b1c06d84b11882027c3bd8325134e10342ca85d5051a101440485710ea202a4485877102dd045616e8aa5153604945358aa1152e1a4c54e847b1a8e37742458c2b06da346c12f82571532060c3768275129e1d3c6f888d3134604cc3a98e731d6a0eb471a8ee909b231043bd89a70b2a20240548e3d022a183c14684050ea23b1c1e041258d26351c615836d03061bb413a894f152e0b747398ee918821dec2ca88091d8e37746f28df111a602a41da83b91d6a2a7423d8a9b09160db468d825f04ae1d3c4d183c90b2239244718125049a090411184571dc23b2c75d819704b504ce099824e814706a406f408d952e028c16e8aa51542295454b808d0d5e105c54c8aa3035204c42ff857b07d9028e4188aa0811b2a8c0d48a971542023455180df10622a62046caa3082e023420981a9014502365508a9710622a5c3bd8d471bba346c615836d1536122c12f825708262a7423d8df10b4e39247748aa3082e39cc75a8cc703063104376859504ea023440488d31bca02a44d183b5079209741dc818d131a096c160418d9ce637746a38c2b06da060c54b877b188216544048de51be21bb413a808d11a602a41da83b9153a11ec68d8a9b0916097c12b85a713460f2475a825d1c920b74774841d18822a5c3bd8d1b15362a845528c2b1966065c4fb818d138224c44cb8e3504b6154c1af840881470b7454d8aa50ea60eb471a8a9b15420b745528a97022a20640514115952e1dec6a38ddd1a3630ac1b68a9b0916097c12b8a9d08f637c42d3835905ba2a945358aa10ea63ba45518e731d6a2a6409883971882045418786ed0b2a16141e78275011a20243a884d901520cb471e8ec706720b6220eca970b8e19ea209caa305650b9e1738a96851b2a5c2e3866f079e225c146440991b60a8a203ca9b0f4e1a2c2f488190a722a641e2812687db2a8426b89f706450b9e2e382e6878b04c444f41878c0218b40d740a3953a163c54d875314d60c944d386ff079e061c39f840d01460ae21c5ca97117e0a7c1f68428870715dc203437d9c920d7c1c5437990060c3c3dc4373952e1ff432688b90c6606d2176ca970b820bb21abc3031d690d563f588d1090d0d4e2ab84b886730d7c2a8432d86be16b218ac62b0da10bc639386ab0dae275a172c78506a50b8612383c51141060661588d5152d058676b8ed9110e058437289e903020bc216ec57d15450b6e6838cb31a36131454d87150f89094654180ff0a69086612586ab05b907ae6158c410d99055e055885481cf03dc0b584e6814f30ac05340ab82ae02ac0738aa105b60dcc55182e507fa12c4098849681e7174c54d40e785b62a84055807995460ff428181eb121204c406d816d062a01e4248873901e6227c1708499069e0de41be8355097a197c10c838281572a8416d815701562a8c54b8131113e039c4dc40ab95460ce471a8c2b06da) (q (ReplayFast.packedGroup 6 0x3ba454e847b1be23774615836d077e1bb412a8c41152e1dec18c847d0b3e169c54c844f1c92331465984b5032e250c71a8ec702be0d7c1ac830305c5015e3058811154a1d64004813114d60cec2f4832502a2162c3f8857b113e1c940d783070f4e049c3d14053952e009400380ab05ba014c77488151a3a2a6c052860b0ef631041598df11ce63774615836d1966228c3db84b5032e235437684df11fe38d412a859f0e9e234c1ac80db00d22a742c783f300ad01a60048cc504b20fe202bc9a70571014e54d8a99152e0acc54e80070156009455080a501b615ec00489a70fe2014c0038aa105ba009454b80ab0fca015a029c22d02620ad4029405795362a943ac8a99045a21cc54c8a9b096201a2029ca99113e1ad419487f9057100de52689f30a65001e0128037152e1fcc17889f70af60acc54e800708061e2c34880da800f00dc1598e73152e0b74552802500a6392454e828b06be38d46f8847b1bba30ac1b68c41096a1dec0a086ed04aa137c2cf85a706b216ac68e8a9b1dd215ec659812f11aa07c4683800711fe258c366838f09b2228434b80a90772096c13d82c100f23ad2029c6d70fe60bc454e858f02f622144d38053053e214427583010d4a1c144eb40538c16163c37f89a705e617940c34037952e0acc54e828b06be00dc7248e3518560db454c81830dda31043bd859508fa014c68d8d25004a002468381eb04a6136434b8ddd04aa167c6f8847b0b4e0d642d58e73077209ec54d84031dd22a5c54e828b0ef6331c54c8025185632cc03c8eb50582096c17080a880a72a5c1598a9d1532009401b800903a60e3c683828b06be38d46ee8c2b06da331c0c186ed04aa31043bd859508fa167c6f8847b0b4e0d6472485ab1ce632cc0c989b109b21a5c1dc827b00f23ad4121825b0152091c45083e903d6100c68e4037952e0acc54e80250e7a182c2bd82dd154a269c37f82f7006e0acc54e802506122a64098822d134e052454b860b13ee1fcc258810b056a148c0f681c1005e072c1b38609000a0ec43ea899509b500de54d89d5113a100c31a80da804b2a8c54b802502ae00dc03e897f13ee15ec02982b3153a001c438811301da015c4938a9b0cba1c2c2a34057952e00dc4bf802502ae27dc2bd844901b6062410c4053998e015c6a38c2b06da009468381f7196611fc367894f18822a5c46a80a71bba37943aa82eb04ae1d3c44083c90ef6392401b815713ee014c54d8d1b05b611c41da835f05662a746f8855308f621c4145844107de38fc49287f71c6a09b4728827b118e155413b8ee9053a0b041378eb5002a0dac03f829a80a72a642588131004a2a5c01b860d12fe055c4fb857b045a037c224874b05a218cc288808700a62a62043ca9d10e203b408286ab0646049c272405780ae2a8a03ec9f7107610c202bc057153a0aca038cb650985015e54b802502ae0a2c16e8aa5006e2a8c1af8d471bba30ac1b68d0705d6095c0fb8cb308fe1b3c4a7874f1c6a0d642bd887113ee222c4ce88ef00ae2a8c1594057800e136402b832d18822354306844f0ef6233c2f480a7198e3ba403e807114f605840548eb505b638f42a983390aae09e412e8ec705a501c606f83a880af2a6c116824501460da447e4037804a00dc54d8aa30566001c06f8773153608b421d81910bfa1ffa029c1a9021d00de77480251a8e2a5c6598c2b11aa31040538ddd06da341c0fb847f0d9e253c0ab8053051638d43d98037089e331c54c8aa31bca1d5417582570e9e22043bd8e7313ee0b747638057015238f40388eb500fb242406d834080e30ce41af832d024601c423a83f106a5015e55182b280a72a7455182b2806f2a8c6ee80251a8e310454b8cb3185623540538de506da341c0fb847f0d9e253c3aa803701520ed417582570e9e22041e48e7302ae2a741458e4904b60b747638ee900e100de55182b2804b2a5c01b897f0ffa15ec1768057153a21c40438053004a01f454b860d006d01f63198aa307fa01f42b7808d03be1974429871b0b1e0b7c455808a80fb2a5c3fe8a99045a01f2046c7fd03fa2a744ce8871053e0a2417f8b2f10a60ae40d786a3085d021e16e8aa500a62a6c5358753006e23bc54b897f004a18344cf85e915461ff42bd84070496021c55182b2810f2a74438838b0d36062c356407d952e15ec54c81310d6a0f141c986a90e821bda029c03700a604ea034ca990a46042c232802f0395015e1598aa280a70b7401b805306be392403487b7152e015c7748831096a32cc54e847b1a8e377468d8c2b06da2a6c245825f04ae1bb413a894f0e9e37c446989a3152e25bc3228e3509b21a5c0628e511c7a02a440488d5128901a655182b280af00dc0298057153a0c2416e8aa515462a5c30b897f1536203433d8459012602140de88270bcd015e55182b280a72a64012803712c22a8c54e84b107fa04c416e8aa503b62a5c2bd87fd10e22a6c3a9897f0c1a1f7c247889f0ce60dcc1d487f706b60c3c0a2403780ae2a7423d8df11a8e37741b680530f6e1bb412a82570b4e32cc25a8069129e234c4d1807d1dd200dc75b8e73004a0b740cb8ec71c6a0c0c26c83c11c7a02a46158a97089e235445a407d9a8e32cc02987b7096a01a44a78e4900ae2a7423d8df11bba0db4376825504ae169c77480371d6e39cc16e81971c6a) (ReplayFast.packedGroup 6 0x37e454879901b3048c069c7f5028e021a065c00700a2020455185050a0610fc2f840b588a607dc12a8aa11d6e0c0c09187f5010e1b3c65980ac814b2a8c154409f84be09542458d0703ed022e1c68348805b37742d3802c811306c4153827d0e66052a042caa30af901de6628157153101c6314849c80bb02dc0b9405388da144a028c01b15460aca021ca9d08f637746f8859f1362169c26c80a502dd00b63738a9d08f61fd426c86970169006e551857d005a331465981f9153212d419b873701b22a8c6208971013e061c24580cb016e2a940458a9d02ce0aa4157833301b6034c550801b057e0af40958d1b032a05dc058401b9362006c54e8aa301b202dc045873d0786036c18482af030e00b40b38aa50ea62a6453580710ca60d441b1818d0fce2a840298311010a01dc2f381bd10d6080408e82d70ac1006e724835f1ce611ec6f88ddd0036167c2d388d3014601141dc869709b238d410880510dae203c2c7873d057e0af4021802d15321b5c0c383c30fde02dc20086a31156020437c821d04fd010e198821d036e1b1c10b80430fce05a41e888ab02a20c1a021c081043a00b454c880f0b1e0ccc39e833107ce0f0c36b80b707d616f43b186db018e057402e808900860b5c166823d037608e2069ca9d0e7a163c3f7880f0ea60b543588a5513ee0cc40c888ad109a08da065c08b1546036454e802d1532061c40780ca80e3194c3f38070819702dc0ff81f30c6207d410281370fde00b454c83c3055e041c1998483090a179c550858f00ee0ac410889c306c20d94305846301a6032a06cc08b154a00b42c98a9881172a8c15e808b057e04fa045c08b005a2a8c54c81270c620ff40c388190081022e5518127057a1e6c0dc81811a360d7c54e815510e22a940ed8d47005a33146598a99096a04a44a78df11bba234c23d81df06060ff476381f9066e006c13580d9030e122c05b8c411032163c18981330256181436086e711e6037c08d808b0b1e21c42db89f70baa05042a482c902a2181a08dceb702360a5c40d8a030902053472481231ca224f471a89770d5a1acc13680030a06111c0ba411b8b1e20643a987a902361bc42ee86570a1a29a40b0415595460aa2094c1f9066e0552093c02d15422a6455182a9057e0af406d8aa514aa1ac475a8d47030e2a74093813f1ce631041af8ddd1be200b46628cb303f22a6425a83370e6e20c46168455013e253c4698a9d08f63b1c0c3848b1546077c0c181331a3604a446583c3153a269c0168a990b1e27dc41880b703be1e6c0a88077057219f43dd41918e261bc43bc418795462a6c0c3806f0bce06441528aa083231fbc10e8106831b1fbc10e8107878602dc0168a990102041a0c3c0b71536061c10e820e830f2a8c54d8183826e01bc2f3418180de0f620bdcaa30bcd05be34b83b9008905361c488190ea62a744d08a6b01e6195c34c841905fe2144429814d0cfd044654c88190f2604420b0ca650cf1057e2f48a6b051d0116763804482af32cc43441558e6e16d404f41518af21cac3468148821f25c4087411d9536206454e858f042a0472022caa11d6e0c0c02240a99bba2a746f8847b0dce02a20a4c579137d050654d85b70ea629544fb86b101fe20640cc81af03c6195c2ea87c31076149414389db08de18da099ca9910321c62054ce4911e602a402283b9005d04be724835f126d04ae3e08cc5153232cc25a8971126501162c8804482470984091402d954604c401682bd057e04fa094ce491be2114c12f82570b4e028c2c880ad12e224cc36086e711e600bc1dc8115008a208c21b8e511326154c04641279032151c55089f70b6e03fc3984125988232cc4b8881f188219ac49086cc824709e412e804591c60a4402240b5877224f40914045808a02d41a540bb92b2170c05580bb03b1048e728882304f604564ac85c30156090405dc223008a02ec1ab86d282271b0437e810e817b238c022400b8bda002a00dc7370015005e07c801b002e0f6c05e410f91ce1f4c415873a8217182c1ef40eb8d2e0ce424480ea820b15d418b41019a3a2a6c1c7825e8143028445880a681db11ec04640eb9c6a24f206fc35f014103164738072804b1d8401240bd802e006c09440bb9dc21baa05acedf047d011676f86ea8087011402140ab9dd20932054c9a30505029e2d48282814b0d6414140a3934616aa050c5a90b59027e4a2847c811b252471f40538822014a00fc01f0355022e43c8154810f09ac06c406983de0362012c025035d001e003806880ff1bfc28340798e560ffa038caa514b21d4c1d2406995460aa202bc23303e5014e55283fd0be60284550402f9c920d7c34b40258d760e1a004caa500e2132a003c00702da05ac55185e6800f2a8c54b8025000e0b74552802f015600241598a9d15060734095404f8922179a017ca9705ba2a940128009000e01f412840099532009401782dd000e2a5c552800909de1a4c54e402f82ae009416e8007005e2a5c552807d05660fdc54e402f82ae2a5c01280070c3225fc16e8aa50fe627dc0278025000e055c54b807d005d013e54e887107aa1b7436f88ba805f27dc54b87f315322a6c08584b112fe04c4116852303c228240e4802f009e0404002806709b614644224007800e2a8416e8e731d6e02ac1598053004a2a5c54e80a500ae)))) (q (q (ReplayFast.packedGroup 6 0x543a2403582ca068a015c6270c1a08741e3401b80560acc00d896f12d2021c00484cb098608745508081006a01741e1841707f625b44ae86270c1a1d8c36d8031111209b4221817480630eec0bd826902da00c205fca53017d030e1598a9c81731d9400a83f4816b034433b80c680e701cc4fc405f843a011c02f40a3953a11ec6f88ddd1c92234c051835e816726cc39e879081631754222408389f606940418342815b269c34d40a991de2a92052c765002a130a021c0b30616010a046c1df0dae0832019c3430db600cc3c640898caa05fa043c57d154502160eb8315153500b6473802c80fb2a6c0408137016e0f0c36c85f515320884189887713ee04dc0b5885f0dae03ec2c780b7043a036c154827f02921c0c49384ff0c6900f65528765002a23945418008807700f401d81a68093014410e808101f2140c38f819f02e2058c02440778baa23ec004407387f6140c26188cd1541018e028800680930794079403f809200fa02fc6c70e3d01660568a99198a12d40874055800e10542428862802b005454e8aa30565013e1e185ce808f098c2824045816e014410e808106120abc3be8035069e013a021c6c7008d00fe02a819e80730d144e9403582d623c2016cd0713620b94039402b95460aa200acaa30552001c551805100562a6436c8d1b0262331c5358c4108a6341c0fb825500b20acc65980ad0d9e021c6f8835f002a02dc10e80851c9229a45328ddd08f6036c0db88d301460afc15e813f026a0f94739802d0cb20f14165402d88f6377400380511a0e02b432d89711be23b1c46088c3118a0d5401c88d90cd6228437388f3005e0ee413d8045022a0a2c0978c2d01860232015caa3002a00ac0498491005a04dc2f3402d800e087405b8035036e2a8c06d8015005617745348a65005a27dc4c38659130a262c14b82bf060a1aac09682bd027d00b6535800715460acc6f88059006a37744698051002a00ac04984911a0e310465980ad005a001c2c7881907860c2405b83b7043a058c3ca86030222198c17a8a010ec61a1434382cf026a217c09b80b0805b346c32d821d016e02041e18309076e20642c7806308a607dc12a86cf010e02147638aa11d6e0c0c4848077114202a40168e72806b2a8c154402b800e163c40c83c3061202dc1db80810566087433182f50abe1d8c0be86db0d061a14343867d0552036c01589fd131619644e8832f118e103c550402b86b60b3c5008376802b001c05b8051043a341c04083c3061231041db80590056005454c8cc50f8220642c78063196612d44b888e7008622843ca8d1b00ed00560038051043a02dc55181310bde1b6468d805700b200ac1e18309076e31040408d0714d2299465980ad0cb6005400380511a0e2a8c36c8d1b0a4a29ac6208cb3015a196c10e80b7026217bc02c802b07860c241db808114d229942c780630d8222846a386d70086024c2ee849106de242455080350c1620dc3ab87f301fa29f431e8675058900d61e180b701b632cc0288081043a341c616876302fa131462a869f0d06070c1548634802b331c4b881131a8e00fc6208cb312e20c241e180811a0e19ac0928cdb19ba00541b58035185a056c153834906862a8428084fb155e071c1de80391506260c268403f914234cc1a2878510ba1724031878712b60fa42c2884b0a7e1fac2bf803f185a017c06d86410c6a06241e28aa080870164015800700a2087405b8081078629ac5518309076e163c03186c11a8e1b5c6838c4108a607dc65980ad0d9e0954159835f1c6a021472486610cc60bd40a587cd0ec605f473982a901b61a0c34286870cfa010c2c388610c69018e69987870cc60bd43b186db0d0624ea02cc00700a2341c5518c4108a607dc1e18309016e0edc02c86d91a3632cc05686cf0cb6253c4d882531a8e34cc1a2878510ba17243c383e912b601cc2628971185a0be4663405980a2310401bcd0708a607dc3e086cf198a2a6465984b512e20312016c2bd000e0afc09f86230d8e0e7c1e180b714d6036c18483b701020874292814b0b1e024c4e1879d06e221140de837f01ea05e436d8088805729ac0038aa3056637c41af8e3500a2341c0428e491d8e0164017847b014a3774373893d1ca20df4016802b1882114c00380511a0e07dc12a80a514d600bc1e1808115460acc1af8e35016e08740428e491d8e04c43e086cf010e1fd413d811504ee15542a9803703be04c40998a991032151c25a80ff0b1e32cc6628c4101b616dc2ea8549000201f417d883b012230b436d86490d1e02e201bcaa11d6e0c0c091402b94d60c247638e49010a001c0288d071c6a0d7c55182b3188202d40658eb5043a02dc2f780a50786036c0408525057e0af41cf813b027e1b1c68d8623042e00ac3118c4108a6001c0288d0703ee09540408a6b06be08740428e491d8e0dfc1c0837b01be1b6c24980370daa0d1406c40378c463104229800700a2341c0fb8255134202145358e491d8e29a4249897f006e042c36a83e306ba048c4f6848701a500ae42d8371020e09b40318093077608ec0a5890d109617641388a99086a22fc072822b0ec61b6c070802b01c606c2083cc4108a607dc12a8aa31c920dd41b8809302962a642588839092e1b3c22680871dae1fd4091402d9ce600b4620845303ee095413588390d9d) (ReplayFast.packedGroup 6 0x414010868307ad006e39e8a9b024e27dc00a81450df21a4400d86a50b0a20ec1c24003800e009454e831f0152034c062811d12d2259c4aa8e49001a009c0038e3506be014468380051a8e32cc0fc81f7153a00342d280690fea22cc4a78d1b0cb62a64154800701f60d7c71a8a9d01020f0c54d801509b2127406c81af013a007c0728417067e131c5508eb71d8e09b421c82690606048c35680031ca222fc195808e804f001c54c80811536005424e80d9003e046a012c2b31545008e20b84b1092d00862bc8078803f140c4fc812b1541001601180211542007c08780051536005400480c500da2a640698077004900160028023800e01b454c86e30c52009c43e89190afe087401e89a10c7a008c04083c3018d0016003804b00da00ec013801f00422a8454c814b007a20544d083c3022e013c36b80230542035c3418005007e06d405884b301ea0434094852300c9013e0368a99003e043c1e5404b800e0004551403b80a2009c01d8021154201b454c806b153500ee003806d1532009c2e681d100422a8410e81630076148c03581c4804f2a741598aa2803f007c54e8aa30565007e0038021154201b454c807d00960eac04480e3050e20ec06880d301ee0204087821d024e2a6c0b888c901f201fc1e68309003e1734291834d06de0e840134021809e043c01080f315462a74159404f800e00045514021800e140c040804f000e043c0368a991546087402883c30a06020413180ff00e20c24043800700da2a6440a86d700e20f0c0b880cd0d8e0ebc0104087806603f4061808711762a92038c0b7000d01b6551806d05662a72036c007001a2a8a035c127002a043c00480e500e204a2033c00915410196003810f00ce01ac20b813302160fec040833d00da019422d40bd810e02f205dc087017502ce04380b2814b021c0524077810e01da05cc087017102fe04380be802b021c00a4061810e0182091c087024501fe043807e8013021c0044107810e041a07ec08701f903e604380f881eb021c07a4133810e0f4a097c08710d903ce04380f2825b021c42b40f1810e03c2072c08701c9038e04380e281c3021c070412b810e27ea06fc08701bd04a604385d681b3021c06c405d810e0172069c08701a5034604380d0819b021c06640a9810e02a2065c0870195031604380c4812b021c04a4127810e0b1a03ec08700f90496043882c80e7021c0394063810e018a08fc087099d017e043805e809b021c026411d810e2d8c552410f810e086a085c0870975012e043804a81ef021c48840e99be22a746ee847b0dce03a201ccd1b1a0e049462088e100720b6a050c8f3014103ae54e855301da04ba055c3b90b6602aa074c8f301d502ae75b8aa11d8e0c0c05540bd887e03da00fc08103a21e0c00f8777049102be65981f90b4a2a6425a8cc508aa239c07440ab8b7202f4055403380660cfa030c82d134e042a024c10f00922a9202ac06100a9004605780110bd5043e10e8051111d02ae08780870155022e0458a96804b1b5c012411b80a217c208ac0b7000d02e654d80b9154903ae075802e82030144414409f813e0402016cd070059044e40c86890bdd01666598058821f043c12041118f36217a028c051000d043e0438222816702cc55240a5814a2a9203bc077154902fe05f8aa4802b0054552410b82be2a9203fc07f1549041e37f8aa481fb19a455240f984122a9207bc159154903d61908aa481e71e5c55240f190fe2a92072c5b71549038e3e18aa481c31a2c55240df84622a9206ec2e9154903661778aa481a723e455240d1936a2a92066c22f1549032e4758aa4818b23ec55240958ece2a9203ec76f154901ce4748aa480c72394552405f94fa2a92026ca811549012e3b68aa4808f2a6c15983e1153a01f42f3403195361774018853680872a6c2ee85fb0a6d00fe54c8815019900ce3c18032807b20544764031823e2432015c86b113206ba00dc68f0d21003600686d9153500360438131001a217c0b5816d0bcd00363a28131001a00540318765150600f4004821d016e0c7c4b388f911f60f0c04081bf0c0205f44918095060216dc039810d0fa21e0c01f84b103f6053a006c6d91542003418e8908801b1d140068a830f7a05b4484400d93421d140988063002a000410e80b70bde006c015800d072205b403a85eb0c761d9424680930b0a243429b813d0bf607a406e8075037202dc10e80db05520e64155827f12fe0e9c0df402b8e8a018c00082bf0bce03dc397805e80371d14000804710e22162000c01b02e204ec54d804b00021d942c04001809604ec54d801b02e225743138051043a021c42f8aa5027204dc3b380c507860204281878307fa0acc15e8a9d008618342f0803100a2087400d817110be04ec54d8087154a1d9c2f080010f3601d43c1804b07fa031424d802a80630a84045817d0db600c4161402b80560132062c13b1536021c00d817110be04dc09c821d00960144078896912de0a0438f843f0a0a188442b404b80962a74159404b80961d12058c2351531012e00d83c302762a6c10e87671542257431380c5003604ec54d875301021d940b8885f0c62021c10e801501e225a44b78621005617540588857063606841fd84c700960992062c1b713ee0bf441d85e080bb0bdc552401b80362a6c09d401b8036)) (q (ReplayFast.packedGroup 6 0x331400585ed053237742cf85a70146234c68e8a99004232cc05786e711e600bc1dc827b017603ac6208028804b2a845518024804f01440098cb303f207dc2d286cf198a00c4016401f800e00041ee83e10bcd000e0018007003e2a8c02280471541007e0018001000e008c007802701022a8c00a812702c61b6454c82bd0042203c2c78313008a024455085f5001206cc077801f020100c66598454803f1cf400f4027816e001a004c023002a049c004402180461f9c1548007016e008c003800f004a2a844fb821d102a163c01380810626036c0db83d1124e0082013c6d7004500960018051000e00041f08309057e21142918225022a0af428182af077a06b401a83e7032a04240e7846709061182011caa30002001c0b1885f057a024200dc38f0001004e0288d06802300346f8400f953a003655182b2800b39cc001c00700022a8c001800515460af2002c06f0f35000e0008007000a08740b180b7041900065518007016e01446838c4108a607dc54d800d1c92003c550800302e2049c3bf8d47153233143e0803700b207bc2578011000e2a6c0018127016e05c43bf8a99001a39242f48001066a0352008ce7305520acc0228ddd153a37c423d88d30dce113c47980a1185a00e42a980ed067202aa001c007001a39241848011001e2a8454d85e9016e08740898003002a03840098007001a392405b8a9b043a044c2f4801b019e03241598a9d07060ffc34187628037001c0068e49016e2a6c10e811301be04340708309001e2a8411285e90006005401180070002006a011c2b3077a2a74147840b0b1e0ff454c8805026212c402b805b08cd004e022808107860acc024800104061df40458a9d073a02b41864011934e1852007c309057e001c009800d1c9202dc54d802302e2049c007877f05662a6454e865300020ec42f381d50021008e0038013016e003472489e1153617a410e811300060054070800901b602041598a9d0046001c05b8a9b043a044c00087e7057a0104242813e8047010c39686670ca606d405a8a99015a15fc0988025127e063c0c5888d01e20eec011811e8037001c05b8a9b043a044c0068e4901c20054021806101a9004e00383c2801b0acc54e80130b1e2a6400d800d0579006e15e8007016e2a6c10e811305662a74009858f153204c4019801500062a8400482bf027e1f9c01887cf0fca0aa459681b701b6006a009c00705520acc54e82bf016e2a6c10e8113000600540098a99026200cc15e8313036e036c09f840b004e004c54c82bd0019009e55080090fca1f3c00d400d800e0afc2c68233045604c4019800d007602dc54d821d0226005411283fd0b3a08a40d683bd0022119c04987b90599004e00382bf0026077c36b813f0579004e003800d055200ec1598a9d057e02dc54d821d02260054009810d0d721aec0138081057a0c2418984d5036e036c363803d000e1e6c24283b306ca030201ec033027e102c39e8833053e00841c284f115420e6c1fe88aa804f001c098803300261c443838a9b0d720acc54e82bf016e0874089802701b60af4363803d007e1b14189403f800e000c0288a9b002a06d401885dd0fce1f3415b80a50e0202140ee403d800e0acc54e80b7117e13a41894013800e0afc009884502da0c74008809301720152009c00705662a7400682a908f637747398df1057e02dc54d821d022601446838c4108a607dc68d809f002a0af4363803d000e0afc363803b05662a7405b8a9b043a044c00180150262036c2c6877f0066050c05c853b0126125c1dd8313092206dc0098067153a2a6c02f87cf009a066c1a384e8807b1f0438e88b30b3e169c01e800705662a7405b8a9b043a044c10f871d002a049c05c8119012602c414f800705520acc54e80b7043a0c4c24881b701b613c43cd88ab030900f66a3800f0222253c02c8229037201d446986e7002223cc0538093085a00f404a873f062606dc0748713004202aa01ec2ad01b9003600382b3153a0afc54d8005000200340078a9904520cd404980110bcd00ee01d84b1153100ee00384b105662a742c7803b09660afc05b8a9b043a044c00a82bd0626036c363840b011a048201dc4830067001c54d8171024e217a013c007001e02dc1c885e680270af42f3879b01cd003e003800f002605ac088402585522a8a001caa3000e009454e83c3016e0c7c10e800300c6240c48281251ce60aa41d882bf057a0ccc36380270262150c05981b7113e0bf2013c007016e2a6c10e811301b6310454e80151532163c01981270816009a019c0071a36114c04f8ddd00a2341c0fb87c11166167c54d865b0b46036c7248df1016e08746a3894f00b2234c05181b701d22744055402782ce1daa001c007016e2a6c10e800302260114550831f057e0af436383c307620ccc06d82a9004a2a7404081b7004e001c0018045154202dc18f82a913ee087402881b7004a2a7415f82bd0d8e2a6c08983c307620ef404080830666036c00a85430b1a08ac093873d0066140432f84b700761f3c3f387e50062006a01dc0071536049c09880b7043a044c00a89f9003e008c0f380ef00f61c3a019c0071536049c05b821d0226036c0288015067e046c019826d017a19442018153053d009e54c858f011a1c7401085dd0cc60c9c33e8762804327dc14b86911086) (q (ReplayFast.packedGroup 3 0xc01180b3001d000600386d9000100161fe8001000a0a5400780230002001400e801915321b5c29183db04fa117c22e84b3021a15aa002c00b003e2a64002800f004a000c01180210b1e20544d3873d00ba04bc04c802a800b0094001800f000e0004011801f00160ff42918ec7153212d4010802705520a2c616858f102a1cf402e800d000a1a7c00b829300a500360128003002a002406580be8017003c00180250026006c0008007003e17b454c80210136025c039810701a221bc0ce812d0a460aa476382871a3a0a641b683fd02061a7c25a88250b4a30b432d89b1000b004c008800f000a0034000805108f6) (ReplayFast.packedGroup 0 0xaa3000e000454c8021000a000c0048024800f009402380068007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4400000200000002000800000000400008008a008000820100040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4400000200000002000800000000400008008a008000820100040000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4400000200000002000800000000400008008a008000820100040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 44, 53, 59, 75, 85, 87, 91, 103, 122, 159, 173, 205, 230, 234] 0x4400000200000002000800000000400008008a008000820100040000000 hsat ?_ (by rfl)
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
    exact (j7.mp hpred)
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
    exact (j10.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 37 ≠ false
    have hv : Q7.OrbitH7.ext p d 37 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j4.mp hpred)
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
