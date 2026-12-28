import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x15587a)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xb614c2581b) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1e639c718a3)) (.fork (leaf 0x1021f43d83d) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1e2344678c9)) (.fork (leaf 0x1d61b435863) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1151c5)) (.fork (leaf 0xe61ac31843) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1be36c6985b)) (.fork (leaf 0xf61dc39863) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x11620c05803)) (.fork (leaf 0x1d62b4558a3) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xc217c2781f) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1e23a472869)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ba3544a855)) (.fork (leaf 0xfa1b42682d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x2023f4768dd)) (.fork (leaf 0x1c629c51883) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1ce1bc33863) (leaf 0x122814))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x13e2744d88b) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1c237c6d89f)) (.fork (leaf 0xfe1dc39867) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xde1ac1782b)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 60 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x2b7)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xba16c2681d) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1d239c638a7)) (.fork (leaf 0x15224444809) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b635469853)) (.fork (leaf 0x1d61ac2582b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1822844f89d) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ba344668c5)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1de39c6786f)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xba1540e815)) (.fork (leaf 0x1822c448831) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1c631461883)) (.fork (leaf 0xd619c32863) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f63ac5586b)) (.fork (leaf 0x11518f) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1c23646b8d5)) (.fork (leaf 0x10716f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x85)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1de37c6788f)) (.fork (leaf 0xd219c32849) (leaf 0x124818))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x2023846e8d1)) (.fork (leaf 0x1021e434839) (leaf 0x10960b414))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xb215c2a853)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(start h 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 88 [96, 72, 24] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x188f0a2ac)) (leaf 0x3703e0600b916c2a04c038)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1ca38c628a5)) (.fork (leaf 0x2022043c871) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1c234466891)) (.fork (leaf 0x1d61bc3584b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x112a23)) (.fork (leaf 0x13e25c4781f) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x19e31c61847)) (.fork (leaf 0xd219422825) (leaf 0xc4581300))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1161ed)) (.fork (leaf 0x10e195) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1e61ec39853) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1da2b4558a5) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xfe17c2b81f) (leaf 0x11a804))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f63b47586b)) (.fork (leaf 0x19e2444788b) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xfe1bc3582f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xb615429813) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1de3446788f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x123816))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1762744d81b) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xee19c2b837) (leaf 0x106605262))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xbe15c27847)) (.fork (leaf 0x17e2dc53897) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 61 7 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1ba1742a84d) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1ee39c63867)) (.fork (leaf 0x15623c45883) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e636c698c3)) (.fork (leaf 0xfa1b43582d) (leaf 0x1288a0))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1f63cc758bb)) (.fork (leaf 0x14227448821) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1da374668c5)) (.fork (leaf 0xde1a433827) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ea3cc69873)) (.fork (leaf 0x13225c4a889) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1ba3546689d)) (.fork (leaf 0xea1cc32855) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ca334628c3)) (.fork (leaf 0xe619431843) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1a625c49883) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b235464859)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12c828))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x6604c)) (.fork (leaf 0x1722a453889) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1d21a433829) (leaf 0x12589a))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1f23dc798b7)) (.fork (leaf 0x13a2544681d) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1d6394718a3)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xda1ac32863)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x185703604)) (leaf 0x1722d454839)) (.fork (leaf 0xf616c2581b) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1d2394718c5)) (.fork (leaf 0x1021fc3d85f) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1e234467891)) (.fork (leaf 0x1d61b43582b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1be2fc5089f) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ae33c648c7)) (.fork (leaf 0xca18c22825) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1da394668ad)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1e61dc39833) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12222408809)) (.fork (leaf 0x1d62b45588b) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xbe16c2781f) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1d239454869)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xe21bc3384f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xae15429813) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1a233c6388f)) (.fork (leaf 0x1ce1bc33847) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1b62744d893) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xee1cc33837) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x20230440841)) (.fork (leaf 0x1722dc53897) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(prev h 60 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x2bf)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xc21742a81d) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ce38c53867)) (.fork (leaf 0x11e23445883) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xe21b43582d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x14227c48821) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba3446688d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x2023c4768d1)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1fa3746d89d)) (.fork (leaf 0xf21d439865) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x19a324628c3)) (.fork (leaf 0x1c619c32863) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1a224447889) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021c437851) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xba15429845) (leaf 0x5702e)) (.fork (leaf 0x10d1a7) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe21a433829) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x1ba2744d895) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ce394718c3)) (.fork (leaf 0xfa1ec3985b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xf61cc2d853)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(start h 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(filled h 22 (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x18c7112ae)) (leaf 0x17a2ec5589b)) (.fork (leaf 0xba16c2a84d) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1da39462865)) (.fork (leaf 0x14624c41803) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ae35469893)) (.fork (leaf 0x1d61ac3182b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1b232463889)) (.fork (leaf 0x1ca1b432845) (leaf 0xc658523e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x16e27c4c897) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c23746d89d)) (.fork (leaf 0x1e61cc29833) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1da2b44682d) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x2023045f8a1)) (.fork (leaf 0x1021842c851) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f63bc7586b)) (.fork (leaf 0x10d18f) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ee35c63857)) (.fork (leaf 0x1de1bc3382f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x2023e470881)) (.fork (leaf 0x10e1a5) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1be33c6388f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x17627c4d88b) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1021e43a869) (leaf 0x132834))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xba16c2684b)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 62 7 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17a2ec5689d)) (.fork (leaf 0xc217c2d857) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f23a4738e5)) (.fork (leaf 0x19a2b44688b) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ea35469855)) (.fork (leaf 0xfa1b43284d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x10e1a1) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1da3344684d)) (.fork (leaf 0xd219c23827) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1722644a889) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0xf21dc39867) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x15a29416825)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ca334648c5)) (.fork (leaf 0xd619c31823) (leaf 0x11d88a))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1da3ac728cd)) (.fork (leaf 0x16a2644a893) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1e61ec3a873) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x2402803004003004)) (.fork (leaf 0x1d22a452889) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1e2344678cd)) (.fork (leaf 0x1d21a432849) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1d639c718c3)) (.fork (leaf 0x10817b) (leaf 0x10d613266))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x2023c440871)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x184f022aa)) (leaf 0x1822e45a839)) (.fork (leaf 0x1b61ec2d853) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1e63ac718a3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1c234467891)) (.fork (leaf 0x1d61ec3686b) (leaf 0x12681c))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x14227c4d88f) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ae324638c3)) (.fork (leaf 0xea1b432863) (leaf 0x11e80c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1e23b4728cd)) (.fork (leaf 0x16a2744c895) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f636c6985b)) (.fork (leaf 0x1e61ec3b873) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x14620c11803)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xfe17c2d857) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1f23a472869)) (.fork (leaf 0x19a2744680d) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xe21bc3584f) (leaf 0x129822))) (.fork (.fork (leaf 0xae15429843) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1ce19c31827) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1b627c4e89b) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1c237c6789f)) (.fork (leaf 0xfe1dc39837) (leaf 0x103e00260))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 60 6 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x2bb)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1ba1742d81d) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ee39c71867)) (.fork (leaf 0x19226444809) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e635469893)) (.fork (leaf 0xe21b435865) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x14227c4e821) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1a23346288d)) (.fork (leaf 0x390360680ca18822024) (leaf 0x120810))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x2023c4778ed)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x7e0dc0f817)) (.fork (leaf 0x10e1b1) (leaf 0x1646c1298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c634c61883)) (.fork (leaf 0xce19431843) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x14224447889) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021c43786d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x87)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1be33c4784f)) (.fork (leaf 0x1d21a433865) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xa213425845) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1422744d895) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1d639c728e3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xbe16c2b853)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(start h 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1578fe)) (leaf 0x17e2f45d8ab)) (.fork (leaf 0xc21742d84d) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ea3b472865)) (.fork (leaf 0x14622c41803) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ae354698c3)) (.fork (leaf 0x1d61ec35863) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ce35c678c7)) (.fork (leaf 0xea1b432845) (leaf 0x11f80e))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1e23bc758cf)) (.fork (leaf 0x16e2644b893) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1c23746d8d5)) (.fork (leaf 0xe618c29833) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x13a2340e80d)) (.fork (leaf 0x15a2944682d) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x118a2f)) (.fork (leaf 0xfe17c2781f) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1de3ac718ab)) (.fork (leaf 0x19e27c4788b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1be35c4b857)) (.fork (leaf 0xfe1bc3382f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023fc60881)) (.fork (leaf 0x1ca2d452825) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1a233c4784f)) (.fork (leaf 0x398370680ce18823026) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17627c4d893) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1be35c6789f)) (.fork (leaf 0x1ee1dc33837) (leaf 0x107607262))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xee19c2b847)) (.fork (leaf 0x17e2dc53837) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1ba1742a81d) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x15a2744688b) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1e636c69853)) (.fork (leaf 0xe21b43284d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1c22844e821) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1da3746688d)) (.fork (leaf 0xee1a433827) (leaf 0x121892))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1722644b889) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1fa3746689d)) (.fork (leaf 0xfa1d432855) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x14227c1081f)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1686c9590)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ca31461845)) (.fork (leaf 0xe61ac33863) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b23544c859)) (.fork (leaf 0x1e61dc3a873) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xb215422815) (leaf 0x2102202402803004)) (.fork (leaf 0x1622a452889) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1a233c668c9)) (.fork (leaf 0xf21a432849) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ba2744681d) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e6394718a3)) (.fork (leaf 0x1f61ec3985b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0xee1cc33863)) (.fork (leaf 0x1822e45b8a9) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1568fc)) (leaf 0x1722d44c839)) (.fork (leaf 0x1b616c2581b) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1ea394718c5)) (.fork (leaf 0x1021fc3783f) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1a233c48851)) (.fork (leaf 0xf61bc3584b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x17e27c4d81f) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ae33c638c3)) (.fork (leaf 0xda1a432845) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1aa2d44a815) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1e61ec39863) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x15222414809)) (.fork (leaf 0x1d62ec5588b) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xfe17c2b84f) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1de3b47586b)) (.fork (leaf 0x10f18d) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ee35c69857)) (.fork (leaf 0xde1ac3384f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xb615429843) (leaf 0x2023fc778bf)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1be3446788f)) (.fork (leaf 0x1ce19c23827) (leaf 0xd259d338))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1b62744d88b) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xee1cc2b837) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xda19426845)) (.fork (leaf 0x1ee2e45b897) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1822f45d8b5)) (.fork (leaf 0xfa1742a84d) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1ee3bc73867)) (.fork (leaf 0x15623445883) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e635c698c3)) (.fork (leaf 0xda1ac3284d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1422744c821) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1da3446688d)) (.fork (leaf 0xee1bc34867) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x110197) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1c23746689d)) (.fork (leaf 0xfa1d439865) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ca324628c3)) (.fork (leaf 0xd619431843) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1a224446889) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1f23646b859)) (.fork (leaf 0x1021c434851) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x5b036)) (.fork (leaf 0x1161a7) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xf21a433829) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x13a26c4681d) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1e63ac728e3)) (.fork (leaf 0xfe1ec3986b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x20238440861)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(filled h 26 (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2b3)) (leaf 0x17e2ec5589b)) (.fork (leaf 0xba16c2a81d) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1ea39462865)) (.fork (leaf 0x18628c41803) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1d61ec3584b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1fa3ec798db)) (.fork (leaf 0x14227c4e899) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1b234464889)) (.fork (leaf 0x1ca1d432825) (leaf 0xc758723e))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xde13c1780f)) (.fork (leaf 0x1622b454831) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x10218428821) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f63ac7186b)) (.fork (leaf 0x11218f) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1de1bc2782f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x20238460881)) (.fork (leaf 0x1131a5) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1de33c6388f)) (.fork (leaf 0xe21a433865) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x2023846f8dd)) (.fork (leaf 0x1021e43a839) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(start h 1 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 59] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17a2d45689d)) (.fork (leaf 0xc217c2b84f) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1d239c728a9)) (.fork (leaf 0x19a2744888d) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xda1942682d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xe214426811) (leaf 0x10ea1b)) (.fork (leaf 0x15629451883) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1ce1a433827) (leaf 0xced96242))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1e638c69873)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xf21dc39837) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xde19c17827)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ca354668c5)) (.fork (leaf 0xe619c31823) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x16a2744a893) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1e61d439863) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1a233c66851)) (.fork (leaf 0xde1b43584b) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d639c71863)) (.fork (leaf 0x1021f43d86d) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x2023f44087d)) (.fork (leaf 0x1f22e45b899) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1558fa)) (leaf 0x1822e45a899)) (.fork (leaf 0x1b616c2984b) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1021f43a83d) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1a233c64851)) (.fork (leaf 0xf61b43584b) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x19e324638c3)) (.fork (leaf 0xe61ac31823) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1da3ac6686d)) (.fork (leaf 0x16a25449815) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1be36c4d85b)) (.fork (leaf 0xf61dc39833) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x12620c09803)) (.fork (leaf 0x1762b45588b) (leaf 0x15d6b3564)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x17a2d44e83d)) (.fork (leaf 0xbe16c2b84f) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1f23a4728a9)) (.fork (leaf 0x15a2744680d) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ea35462855)) (.fork (leaf 0x1da1b42682d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1ce19c31847) (leaf 0x122894))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x17627c4e89b) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xfe1dc39857) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1622b41882d)) (.fork (leaf 0x17e2e45b897) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 60 1 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x2b9)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xfa1742d81d) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x1de39c71867)) (.fork (leaf 0x19224444809) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e6354698c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1c22844f89d) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1da344668c5)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xc8589310))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x114a27)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x13a2540e815)) (.fork (leaf 0x360300588ae1582a048030) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1a631c61883)) (.fork (leaf 0xe619c32863) (leaf 0xb8569236))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x12223c46889) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x108a0f) (leaf 0x12b826))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1de37c6784f)) (.fork (leaf 0xd219c32829) (leaf 0x124898))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1021e42c839) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xea1cc2a853)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(start h 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 88 [87, 86, 84, 96, 72, 24] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x15787e)) (leaf 0x1141b9)) (.fork (leaf 0xc21742d855) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ca38c52865)) (.fork (leaf 0x12622c41803) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1d61bc3582b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1181f7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ca1a432825) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1e23bc758e7)) (.fork (leaf 0x13e2644b893) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1e61ec39833) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xba1340e80d)) (.fork (leaf 0x15a2ac4682d) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1161bf)) (.fork (leaf 0x1be17c2b81f) (leaf 0xb4561234))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1da3ac5586b)) (.fork (leaf 0x19e27c4888f) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ee37c6b857)) (.fork (leaf 0xde1ac2782f) (leaf 0x12a824))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023fc70881)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1de3446784f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x123896))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1b62744d81b) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1ee1dc33857) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xde19c27847)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 62 0 (by decide))⟩,(bitC h 27 1 3 (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xfa1742a81d) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ce31c53867)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e636c69893)) (.fork (leaf 0xda1ac2682d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1822844e821) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1da3346284d)) (.fork (leaf 0x1ce1bc34867) (leaf 0x121812))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f63dc79873)) (.fork (leaf 0x1422644b889) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1ba3546685d)) (.fork (leaf 0xf21d432855) (leaf 0x130830))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1422741081d)) (.fork (leaf 0x1ea2f45a895) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ca354628c3)) (.fork (leaf 0xe619431823) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1a626c49883) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f23646a859)) (.fork (leaf 0xf61dc3a873) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x79072)) (.fork (leaf 0x1d22a453889) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xe21a432829) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1ba2744a81d) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1e6394718c3)) (.fork (leaf 0xf61cc3585b) (leaf 0x10c611266))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xea1cc32863)) (.fork (leaf 0x1722dc5a839) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x15687c)) (leaf 0x1f22e45a899)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1da39471865)) (.fork (leaf 0x1021fc3d83f) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1e234467851)) (.fork (leaf 0x1d61bc35863) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17e2844f81f) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ce33c648c7)) (.fork (leaf 0xea1b434865) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16a2744a815) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xf61cc31833) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1322240c809)) (.fork (leaf 0x1d62ec558a3) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xfe17c2d81f) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1de3b4758ab)) (.fork (leaf 0x10e18d) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ae34c63857)) (.fork (leaf 0xe21bc3382f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x2023fc778df)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1a233c6384f)) (.fork (leaf 0x1ce1dc33827) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1762744d88b) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ee1dc39867) (leaf 0x105603262))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xba15426845)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 61 0 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x63e)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xc21742681d) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x13623445883) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b635c69893)) (.fork (leaf 0xfa1b435865) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1c22844f821) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ba3446684d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xca58d240))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x10d197) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1c23746a8cd)) (.fork (leaf 0xf21d439855) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xee15c1b817)) (.fork (leaf 0x1722d452895) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1aa324628c3)) (.fork (leaf 0xe61ac32863) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x14224446889) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1c23646b859)) (.fork (leaf 0x1021c437831) (leaf 0xf15db256))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x5a034)) (.fork (leaf 0x1111a7) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xf21a433849) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1111f5)) (.fork (leaf 0x13a26c4a81d) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ce394718a3)) (.fork (leaf 0xfa1ec3585b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x1b23542c855)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(finish h)⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(filled h 25 (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(bitC h 57 1 2 (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x18ff1862e)) (leaf 0x1f62f45d8ab)) (.fork (leaf 0xfa1742d855) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1da39452865)) (.fork (leaf 0x18624c41803) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1b6354698c3)) (.fork (leaf 0xf61ac2582b) (leaf 0x12789e))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1a232462889)) (.fork (leaf 0xea19422825) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x2023045c8a1)) (.fork (leaf 0x1021842c821) (leaf 0xb6565234))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1de3ac5586b)) (.fork (leaf 0x11018f) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ae31c4b857)) (.fork (leaf 0xfe1bc2782f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x2023c470881)) (.fork (leaf 0x10f1a5) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1be33c6384f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x116a2b)) (.fork (leaf 0x1021e43a859) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xda1ac2684b)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(prev h 63 7 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xc217c2d81f) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1d239c728c9)) (.fork (leaf 0x19a2344580d) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1aa34c4a855)) (.fork (leaf 0xfa1b43282d) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1141a1) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1ce1a433847) (leaf 0xce595242))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f63cc69873)) (.fork (leaf 0x1722844c889) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1151dd)) (.fork (leaf 0xf21dc39857) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x7e0dc17827)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ca354648c5)) (.fork (leaf 0xe619c31843) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1aa2644a893) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ba36c6985b)) (.fork (leaf 0xea1cc31833) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x640a813024043084)) (.fork (leaf 0x1d22e454889) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1a233c66891)) (.fork (leaf 0x1d21a432829) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1d639c718a3)) (.fork (leaf 0x1021f43d875) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x2023e440879)) (.fork (leaf 0x1722dc54839) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1857032aa)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x1b616c2981b) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1e63ac71863)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1c234467851)) (.fork (leaf 0x1d61b43584b) (leaf 0x12689c))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x17e2844f88f) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ce324638c3)) (.fork (leaf 0xea19431825) (leaf 0x11e88c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1e61dc39853) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x18620c21803)) (.fork (leaf 0x1762b45582b) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1822fc5d89f)) (.fork (leaf 0xbe16c2b81f) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1d239464869)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1b235c69897)) (.fork (leaf 0xe21bc3582f) (leaf 0x1298a2))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1be344678c7)) (.fork (leaf 0x1ce1dc37867) (leaf 0xd159b244))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1762744d893) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xee1cc33857) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1722dc1c837)) (.fork (leaf 0x17e2e45b837) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 60 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x2bd)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xc21742a84d) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ce38c63867)) (.fork (leaf 0x1922a444809) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b635c698c3)) (.fork (leaf 0xe21b43584d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1fe3ec798db)) (.fork (leaf 0x14227c4c821) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1da374688cd)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x120890))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023c4778d1)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xbe15c0f817)) (.fork (leaf 0x17a2e45a895) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xce19431823) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x16224447889) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021c437869) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x4e01c)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1de33c4784f)) (.fork (leaf 0xe21a433849) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x1ea3545a875)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1e639c728e3)) (.fork (leaf 0xfa1ec3986b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xee1cc2b853)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(start h 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x18bf102ae)) (leaf 0x17e2f45d89b)) (.fork (leaf 0xc21742d81d) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1da394628a5)) (.fork (leaf 0x18622c41803) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1d61ac3184b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x2023e47a8b9)) (.fork (leaf 0x17e27c4781f) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1a232463889)) (.fork (leaf 0x1ca1d436865) (leaf 0x11f88e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1ae2644b893) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1e61cc31833) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xda1341680d)) (.fork (leaf 0x1da2b45282d) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x2023045f8b9)) (.fork (leaf 0x1021842f851) (leaf 0xb5563234))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1de3ac7186b)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ee35c63897)) (.fork (leaf 0xde19c2782f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x2023e478881)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1de37c678c7)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1b627c4d893) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x10760740c))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xa213c2684b)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 62 6 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xfa1742681d) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e23a4738e5)) (.fork (leaf 0x19a2744688b) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ea354698c5)) (.fork (leaf 0xe21b43282d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1da3746684d)) (.fork (leaf 0x1ce1dc34867) (leaf 0xcd593242))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1422644a889) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1ea1d432855) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xda19416825)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1aa334648c5)) (.fork (leaf 0xd619c31843) (leaf 0x11d80a))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x13a2644a893) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1be3746d85b)) (.fork (leaf 0xf61d439833) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x610a212422843084)) (.fork (leaf 0x1722a452889) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1c2344678cd)) (.fork (leaf 0xf21a432829) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e63ac738e3)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xf61cc35863)) (.fork (leaf 0x1822e45b899) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1887092ac)) (leaf 0x1f22e45a839)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ea39471865)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x1e2344668c9)) (.fork (leaf 0x1d61ec3786b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1101f7)) (.fork (leaf 0x17e27c4b88f) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ce33c638c3)) (.fork (leaf 0xea1a432825) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xca13424845) (leaf 0x10e1ed)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xf61cc29833) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x19222424809)) (.fork (leaf 0x1d62ec5582b) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xbe15c2781f) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1da3ac718ab)) (.fork (leaf 0x11218d) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ae34c4b857)) (.fork (leaf 0xde1ac3382f) (leaf 0xeadce252))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1be3446784f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1be36c6789f)) (.fork (leaf 0xfe1dc33857) (leaf 0x105e04406))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xea1942a845)) (.fork (leaf 0x1ee2e45b837) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 61 6 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1822f45d89d)) (.fork (leaf 0xba1542681d) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1ee39c638a7)) (.fork (leaf 0x13623c45883) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e635c69893)) (.fork (leaf 0xda1ac3282d) (leaf 0x128820))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1f63cc758db)) (.fork (leaf 0x1c22844e891) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1da3446684d)) (.fork (leaf 0xde1a433847) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3cc71873)) (.fork (leaf 0x117197) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfa1d439855) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ea2e45a895) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1aa334628c3)) (.fork (leaf 0xd619431823) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x13625c49883) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c23646a859)) (.fork (leaf 0x1021c434831) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x5d03a)) (.fork (leaf 0x1622a453889) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1d21a433849) (leaf 0x12581a))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ba2744d81d) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1d6394718c3)) (.fork (leaf 0xfe1ec3985b) (leaf 0x133836))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xd219c32863)) (.fork (leaf 0x1722dc5a899) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2b5)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xfa1742d84d) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x13224444809) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b635469893)) (.fork (leaf 0x1d61ec3582b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1fa3ec758db)) (.fork (leaf 0x14227c4e891) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc758730c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x16e27c4b893) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x420740c815)) (.fork (leaf 0x1622b448831) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x18e31461883)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x11b806))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1d638c5586b)) (.fork (leaf 0x11318f) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x5)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x19e31c4784f)) (.fork (leaf 0xf21a433865) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x2023846f8a1)) (.fork (leaf 0x1021e434859) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1a233c2884f)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(start h 2 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xc217c2b81f) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e23a4728a9)) (.fork (leaf 0x19a2b44888d) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ba35462895)) (.fork (leaf 0x1da1b43284d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x110a1f)) (.fork (leaf 0x15629c51883) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xde19c31847) (leaf 0xcf597242))) (.fork (.fork (leaf 0xd214424809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13e2744d893) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xf21dc33857) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x620bc1682b)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0x1c61cc33863) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1aa2744a893) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1be36c6989b)) (.fork (leaf 0x1e61d439833) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762b4558a3) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1c2344678c9)) (.fork (leaf 0x1d61bc3686b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e639c718c3)) (.fork (leaf 0x1021f43d85d) (leaf 0x10de14426))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x2023fc4087f)) (.fork (leaf 0x1722dc4c839) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10e65b78b31104d10b626a8bd509ad109e49489c71321107e49881c28837088c2f244158b3e2dca209cb670d9d0b2e16582c5037d103e25084a9015a13840e2440996d205ec2a7828487330b541cc440796da2c043ee440183ba1d243a143ff82f6133a1fecb7307f32b5c56043f583ba1d243a143ef87820ef40e243e983da2da21f3cb73159a2bb41ee43e391d630bc47743df95ae2b641c343dd96e62b1c61c8ac287af27fc50081c2879f23ec47a81d287972a6c47443c788c6169a1e2c9bd13922dfa1cec96307390e8e4ce899516fd0d961b28367037d0e764b381d287330b3c0df438396da172404a823287031a343448b6701e20df60958379825a07121bacae715ae168a1b9c59b06e30d841af81be869b0d441a681be86db2d9c217808501d10dae1aa8353037d0d8e191832903890d7680d902a852b0a54733433f852a399219dc2951cc50cce14a8e6086570a5472f4239847235f218fc2391af50c7611c8d78863708e46bb4319847235d2120c2411add0c5e1208d6c862709046b54311848235a2187c2411acd095e12b8d508617095c6a7430384ae3532179c2571a950bb612b8d4885cb002c6a042c184e633aa15fc27319d10af61398ce6857709cc67242b984ca3322135c26b19710ade1358cb684db09b4655427584da32a212acc9b04ea095464642b584ea3222159cb650cad0ac65b08648855f113c08e429986b606fa04fc09f037d0a5672d80011cb90a160f48b6885030474014812284fb021403f427b940628140e14279965e298a137cb7105ee011417f42699982330c133c68b16d5095e6a281dd1a8d09066b18d6502fb05f45b4423d9aa62ee46aa42399ae2079c6b942378da22dba082cd311a5e34145d98d0681eb03d468d400b801634ac68d8183001609c41398d2b020a336c6758cfd001609cc1328d2b020a34b46898d151a0a341c67c8ce904f233620c1ccef1761041668d8cd11752334a005c27b020a09cc676827119be09bc667826b197e060c11c823d0482095c11b800b2052409c627400b8016317211bc23718d5095e1338c748483095c641423d8482324a11cc2391945060e1348cb0820b09cc138826504d609b46808d0319de33ac66d8cdd19a2332c65c8cab020a095411e8c8b191a321c63d818318f1041664d8105192909ee139827104ca345c68c8d051a0e09dc67e8ceb19ba09e66648cc11746330a13bcd071a0a33bc5d7427584ea31dc0ec8c7884eb08f463d427399c20794671427184ca09bc666426584e209cc1328255047a327464f8c97191632346438c7b030231e2139c26d195909c61358cba84df09bc1368269195d09be1358cbc84db32940018ca684d732cc0ed8cb484d308e41328ca08473090411c8c908483095c1208c8084af099c12b8c7284cf099c1349027204a3132134c00b18b5099e11b8c6884cb08e412a8c8e8473090411c8c7e8483095c1208c7084af095c13290252046312a132c00b18b1095e11b8c6684ab08e411e8c7c8473090411c8c6e8483090412a90232042312212ac00b18ad090611b8c64847b08e4636823d0482407c80e8c448483002c629423d846e318211cc239047a408480f8c46847b002c62a423998c608de5b18c5e80172d7c628400980122ffc005423180122ff4005422380122fec005421d80122fe4005421980122fb4005400780122f240054005800a2e3c00341e7800a2e3400341e5800a2e2c0034003800a2e24003400180022e1c00141dd80022e1400141db80022e0c00141d980022e0400141d396ca2d845bd41c596c62d7c5bc41c396c22d945bb41bf96be2d8c5ba41b18eee001a0d2c7410005066e3398002832319bc001418f8cda001a0c6c669000d062e33380068313199400341878cc6001a0c2c62f0005060e3158002830318a4001417f800e189c002416b800e1894002415d800e188c002415b800e18840024159800e187c00241578006187400041558006186c00041538006186400041518006185c000414f80061854000414180121844005413f8c16002209ec609001104ee3018008826b17fc004411b8bc2002208cc5df001104562ee8008822715bc00441118ada0022087c4590011043622b800882130b040024107857e0012081c2bd0009040615d800481fb0ae400240f7856e0012072c2b50009038e159800481c30abc00240df84fa000206ec2790001036613b800081af09d400040d384da0022068c26b0011032e13280088163063c00240af831a0012056c18b000902ae0c480048153061c00240a7830a0012052c1810009028e0bf800481430574000409f82b60002049c1530001020e0a8800080fb053c000407b8162001203cc0af000901de056800480eb02ac002407381520012038c0a7000901be052800480db028c002406981420012033c09f0009019603e800080c701e4000406180ee000202fc07300010176038800080b701b4000405980d2001202bc067000901260328004808b018c002404380c20012017c05d000900ae02d800480530164002402780ae0012012c02b0001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1fa28fc4e30a3d11760ed8085069201fa004c00908b9139e57e8b0116060ffc5b6421d8a920874273832d0ae11a0e1d98bd5076919fe1db8ba7076119f65b587bd181a1eea0c9c1e709c605c40fb81670325130e261812481670794059459b8b362dca2d2c5a516e519ee3f28b6c8cf31f845b646778f722daa33ac7b716d519ce3de8b6a8ce31f8c5b6466f800e2172336c00110cd19ae1118b188c0b08c430240ed81da2d9a334c1e50d7909fe000827e843308644f1466791862dc2332c8c116e1198e0ee815e8cc3076c03f40f181e22d9a32fc0e916cd19760758b6681df03bc5b342f785ee2dc232cc1d9005907be0f78b6885870bd45b84005800a0b0a32bc21d0ae107ae0f58b6880d7000c035465583ba1d0a11ac23516d908ee11d8b6c85ff0bfc5b842fd85fa2dc217cc2f916e1194e45d8b708c9708c45a14649917e2dc2323cac316e5190e5638b728c8300245a8463b957e2dca315c82716dd183e3da8b6a8b3b2b145b944eb95822dca181c59d16e50af6004860e84db139c2758b7c83070c0c0c18d391a6234bc15e81831a7204146978d311a761c9468d8d1f1a1609b46778236857b04cc5b341838c560af468d81830c8218ac31d826d1a1a33cc15d85cf04d20adc13a8601056a32145ca8c868c8318ac5b38d071a1618ec13641839a0a342c0c1826c8c7733bc05d42d985b20b7c0df456f96e62bfc2b746398ba205ec1204637818603040df463596d206840ba828483e72da40b781f703e518ce12d804d023918c623781be887b0164017843c8c5f2d9c05c813101d518063008c98857b0af4691449389263fba316c4931fd918ae15e8d2484d309a466245cf8b9e3352314cb6d0136096c119462596d61a1c3124627917a2dc2312cb6b0fde1ee2311ca7514fe101a310ca7114ee101a30fce050fe6381a30ecf1912d23c6a30dc8c10c8a00fc5b3461996e20bdc07b82f88c2f39041318e3e8c2b384c70a8e051c0e37e45e38df08c273b2c47e8ecc8c231f745b642fb85f62dc2073cb6701d22eb4073460d85561362305c17b09ad18265b882ff17260bea303c08300fa0a12301ca7b14c916f61f184d717aa13522b3c3cf0b7a074a0f8c1f116d10b965688acd16fd0afe56c829309410ae64b2896116fd09de14784e1094909ce5b380f1172603b2138c2930b621282132c5530332148a131c26316d1095e235852d094109062ab8566847b2dac3de8c1f0f71028605080df037d08e65b687630fda1f8207ac91f1236070a079c121174e049a062c3bf07762df2005c23d0c0608e4120826b1ac2095c15f82b90016099413882731a8234bc6a18cef04ee03cc6778d311a5e330466180c50dca2d9a079ccc919ba03d46778d2f01e6334207acceb19b233a467f8d1301ea349a15cc2b919f20b940828d0e857f0b9408282bf1a2634a40058d428c0736046c5423d9b3a366c301823d1b19180e1358d5d062e0c7c185cd811b1109ae1858603057a34a413582bf1a29180e69f82bd1a46346c69e8d31176a34ba15ec26b1a22343c13b826d84aa33d2135c255057233ea12ac2bd0c06181c135826d0c020952303c269198d180e2e78cd68c03325402a8c968bff39340038e4e8bfb3a1c0028e888bf73d542298f528bf33efc29a8fc08bef402c118900c8583404c0049014857f0ae467f82c10b9e09c466d42b9857e17dc13482b88bef173c66c42699982330c134808916cd17d673d82ad1cf108ce1198b6c8bcb118420745e396d62b542f0c7530f69177e5b4854f0bb60fbc2eec17103ee07c22edcb6903f6011c1f445d9883e2afa2e7ccd1013a334a0f6cec51db23b6c7658ecd1d7e2f7c75b41e996d207a405281ec8b97074c0f281c48b8b2dcc56a8ac68b7f0a9416c827e8b7b21dc46145a38fde1fb41e7459f80020b342cf45a1963629fc532459f851209fa2cac7bb16d5162e53d8a688b0329e4534457591fa2dc22b9c341066e07122b7cb73157e30cc563429986ae0a622b6c5a116e515ae5b98afd13ee2afa2b4c3ad01c60eca2b3c2ab099d15964f789f10385158e5b882ff04de12a42508107015a07122b0c833106e2d9c01e80ea80ab01545b4455f8a5e11b4250448389c2138c0e24481890612040df45298a5214c45be455d86c60be22a3c5b108d6169a29fc97112ea074a29ccc1b132111a6231846904f22dca29ac53f15062dc228fc16708ad14662718167094d144e15184e10a1f13645de84d2895b0d1c256450b937e27345bf424d9c0a0934703441f9266107a279c54d09e513fe5018a6489fb2eec0f744f793f627e40e144f59b723732279c2ab064112c623184b0880f2bc420344cd96d207cc5de83e889971d2c3a144c99fa608747ea44c79e320f0c78d44c584b6049a261cba5024113067778f00897f3d8410c8f62896b3fd425a44af895e2dc225ec4750b3512ee3f38b6c897311ac2ce44b796de1b3a243c4871ffd12d62438ffc89672bdc5768b7e896316c42d244af91a222f2256c5b10b3d126e1c58bcf071912665b4855307d1125e5348c4314cd12567d084e51f45124e7f485b71fd5122645d8b70890f3fe41118ffa890b229c475445f87ae2afa22dc92f08b511765928b50880f2bec5bf422f82fa08bc203445b925a070a0f9c1f316d1116647b88f916fd115e2528bcf094d10f60bd854f03e9) (ReplayFast.packedGroup 6 0x3f242ac8fca8f231acc35884870d6a0c2c25a831e8f1f09b40e2478d94fa2dfa3c5c4dd16f91e26446887113de19b23c3c7ef03a519263138c290c911e1634389448f0713742a584d6831f21f4329818f0ccd1e0629782648a8b1514291475996da17440bd8628817f0f8c3ac40bd817a02fc0df477f80ee01cc077477d952a29c4536477b96e214cc01e82f68ef3085c10a87148eef171c2e9863a8eeb1d8c33d4773953a19023b8c2ad12b20eb23b7ca9514e629b23a0c5b10e8107460e58bb703a11db614883bd071d1dae30c872103951da60ce81be8ecf21b4441866c8ebb111c05c841088cf119c23281be88ff281c23f8b728eb705dc331475982f6174431c88ef11d60ab42ac84ce8eaf074c1e7888b11e11d563a886748e9721c433645678ace2dc239ec9e90e791d0e2db85b10b39081e100820707dd15f62be874084cf099c5b344fd96d213f41f447418b6e13aa39fca7b14dd1cf6439868e8c6311b4318473b8e521c84043849a8e730a1c13f4737806202fc0cb86588e6b0aa413f44b189622dca399c83710662d9c05e836c8e632dcc2e6859b0e5f085c10a81be8e570a2c13f472983ee07ec1f7472782ea198a391c47d08f606fa0e3c1c7177e0722390c1f703f6071238fcb71052614f417b471d9502299238dc03b03f6073238ccb7315a627b427547178066068c32c471585c20b8c0df471193e627d40e1470f93e61c36446866c8e1710c44d38b708e13131c793470796ce03c45d0865c8e0b021c076433f9f4a0cfa381cf811f2d0c767ba8f4906391c0678f8f328d7717d478746ad9dea3c3a355cef51e111aa67688ee68d4f0adc75d46a59d4e3aea2ffcea71d8117f62ff85fc8d47382c70f46a19c16389234fc3191be91a6e6ef8df48d33377c6fd42ed85da37320ecc1d91b551a5e6c88daa8d2b07646d246939b2236922fdc5fb0d261ab47bb45fb8bf63e0a349c691063a1aac7a546918cb61aa479a465b8c2e1a9c79046178bea1a9478545f58bea1a8c77b45f586561a84774432b85ea1a7c76942f5856e185c75e42b78bea0adc17a832b1ce117d62fa8ea8856f180415b869b1c6d18062fc86991c4117e62e586971c19172e18c86951bed0c6618c86931bc10c6617686911b9d0bb613e86011b7509f60ec83191b4d076e0ed801306d609f20ecc30f05da364a016c00f001a076402782cb00590cde1a08903121a0cdc2e5422f813a098c1174231907e08c44d78a8b15c62d0a2fbcb1115d5132659f865a84ab095435d427584aa347c13a85f91a6d0c3e12a830f0bee3482249c4c909251ade26486b68d671acc35b46ff9f3e3eba37ecf9f1f591bee7ce8fac8df33df47c746f79efa3e3237acf3f06751bce78b8f2c8de33c5479646ef9e2e3caa376cf151e551bae7778f028dd33b1c76e46e79d923b72372cec71dbd1b4e7648ede8da30c6c75942959c560a52366ce2d05291b267018e168d8b380470b46c19c06386235fcdd51bd5002e0058dc68d7b002c6e246bb9a3e0c3a12ac6bb04aa33da35dccf31a190b0680182c0863f40041604317a006401a185d001200d060e0c18dae856b060c6d6400b8306002c6d8426b856a36520c1c6bb06160c7c18b818304d6357a35dc2b51b311ae615a8d968583401416044879fee121a249cfe709251ade7f284928c5b3f8c31646b59fc218b2264cfbd09911ace7dd84c88b9f3ee42e746b19f6e173a19fcfb5067d1abe7d9833e8bf71ab47b9433b9ea20cea199cf4f066512fe7a684bf0bf63d6a25fc4bf1ed11ab635586ad1e8e17ec7ab46ad897e3d92355cf310d533c74353cf070d4b3bcc351cee50d433b3c34fceb90c2f17d4752431b9cee0c6a189ce7506250c4673983108bfb39bc17a45f58656185c2fe8e6d0bea39f22fec5fd1d15185e74a8e96852b38f414a42f39c760bca15dce39057517fe71a82b686571a6c19585ff1c66185c72145ff8bfe394234dce1d0d33382434bcdf30d2b3774349cdcb0d2336dc300cda306330bb46c7430f9a6a09d2176c5f90c020c641878d571a660bb2300cd811b0517e668e85f799e63422134cc8704d10d76642826885830d7416085f720210b06160901886bb0d742fc85f7201d17e61609016899313247e885f91f8d13262648fda8b9f173c7e785f91f89173e2648fd8867f0cfc7e685f91f850cfe2648fd686770cec2fd8f5e867712fc7b64333866617ec7ae4333897e3daa18ec31d0bf63d6218ec4bf1ecd0c6e18d831d0bea3a1218ec5fd1d250c6e74a8e9e86270c4c18d85f51d050c6e2fe8e9086273a5474e431186220c4c2fa8e80862717f474743119d2a3a6a17ac2f5062217d473f43118bfa3a3217ace951d310a5614a82f50c2e392a17ac5ff1cb10bce19f82f30c2e3922179c5ff1cad0aee19d82bb0c2e391a15dc5ff1ca90ade19982b70c2e391215bc5ff1ca50ad615a831d0306356c18942b59b02361a13ac27506360c441798d5884eb36046c242698576173c13482b704ea0ad430040eb93ea1d3432a40e996e22d9c01e80eb01d20bd45cf857286e72dcc2e3837282bf07740d0817502bd1a3e000888f10cd1a361188b1b16851a2e56a8ad9052612a2306c5c70c1916fe00085be8d0b0774233816502bd01fe0ed80b5012a01fa2b8cb6f0db90afe56a82be895b12b45b944cb83ba132a2a4c1db0132))) (q (ReplayFast.packedGroup 6 0x1ff629587fc8c2b385430a8def1bf1243e15283450e551f3e23b87348b6716cc3e781d2921738144048e0685f72dc417d8bcb05f1084e5b8852d0ab90846108821316f9198604b8660921302d405b81be920b21847c448f9855619fa479cbcb071523b62a784ce91d7153c26b48e58dc21b7c0e148df8522232208fc11d175a047a3adc1a10eb5235e5b786e091ab2c0456448d3855a19fa466c3b317a20ec2464c38f17420e22463c291038906762c68593033a0594331817716d1099e04d83b28113022413348bd8a6622f2461cad7159122964528b6891832bfc56448bf80060f340e248bd807a07222aecb710592157245dc177099d22e602381c49127224c33646e38d9e1b8c44f88ae916f2da40f78b9903e122d6371889f01d922ce5b8842f0ef522be5b38039085e03ba456ca8114dd22a641986e3113e20da452c0471147096c14248a193ce2bf4564489f8d9e04b45b3483796ce20dc01b865c913b05a40e6489b906220dc0e5416d82da0674331489982ce138c2554897850e06fa448c6e1083d222e44282810ad20712444ceb71daa3b5c3098ea30d49221e57f863a910b04ac04881229107197c038865c8a8b14942a2488181360eb21efc29307bd21fe5b882930a5a0bda43dc1c90152072a43cc12f02622df239cc34505521ce243ac1090389026604c845c89732dcc2d884b890733e4437d86b3090e19147cc8fa90d621ad425a8b331071117e5b98aff08bd10d620e84350a7121b640e830e90d72dc41618bdb05f921a61c28be1070d034e385845307ca2642065c0d301960fa23dbcb6902e207dc0f741e783ce074a3c7c4cf09b202943c747b38c56306a3c8c2970cd909a6134879084d70d746d08b691b1a07fc1358da91b79191613487b68bf71ecc322835d00821ed42fd8f928deb1ecc37a431d8c8a1ecc18e433f84d20cfa357c2690d5d12fe3d984be8d730d7435c45fd8f6a17f215bc35d0f6a010415b8ec086231ed418845f986ba01042fc8e2486271ed418946d18f6a1b4215ac35d0569219e1ae826a83b301041ae81d883070d740c145f580821ed41ae85f51e110bd61ae87b500820bd2353c04106ba1ed4353469f86ba010434f45cb86ba01042e5461780821ed41ae8616865701041ae87b506563b9a34ac04106ba1a52300c35d00821802432c04106ba17e470f42ed86ba0104176427d86ba010413e430f86ba0104187410586ba0104082431986ba010418c8dfa8d7f002c35f46bb86ba1ed402086ba8d6709a4359449384d2124a35bc2690d6d173e13485ce8d6309a435846f98c8a1be237bc6450ded0cce3d9833286771ecc7a0833a90c719147bc48618c8a3dea42fcb67025a00dc07845098a1214d424b485d85520eb242dc17b0475216630a8dd91bc52026406880903a503b60778b9101d9215e4918925038521562a781770509214e05c812290a30d0c1f7849a909f3b2c19b8ecc909b0b3416981be90932dcc580863a908f107424d47259a621c9469742759de2131c13a484196da17440bd8234907f01041ae8da105d920f61348f9b0ff61bfc35b86b11077121c35a84b510711f8e5408a648f2729e453646bd90622daa005c35d0d7a002c0ff8d9e80170ad400546459ede11fc7b8435d9aa605a46aa42698f262da2020c04104d21f8c5b3864506b901065b8835d008209a23d9cf451e861ecc218c43116cd20e680482c0905f2dcc57f89f707b920ae2a6852289632dcc2e384b08ab315642a78a66905310a42198b7c904f1f843b681c4904b2bfc4fb8ac8904715642a78a6c90430a8c1de867e903f21a4443866c903b34c40998d2e8db7107420846d78dae1b6c0e143f5838613dc3b283f4809f013c40c481b965e27b4564481980621962323cb731602191a40acb010ba60eda409cb71121e29cc33348118ea230243aa480f8a9e148a3aacb6b0fda1d523a8cb6b0fda1d442ca480b912a28d2346ca7d0d1908a626a822909b106c630781b10ced201e153827e886326dc2188b70900b00d432c4803890610b2400c4cf09ae0a8c05881c48fff2dc41e781d310f2199a3d5c7ab0ccd1e8e2e485a6811b02343d147fd8a4a2df21cac17d09ad002657c800887270e541c9850e8f233e6c37f87910ff712547d447f990d619b23fbcf951f4d082e6d9820b1b691fd60b884e3085916ce70287fb1c0d106e3c585b3083516d62da86048fd31e2c28742759df23c34791425596d619d460e8676820b095408282748fcf021c39047e587de0714043838c8fc70d7401f82688f3b36cc3ce8db48fc3021c1e0849a83ff36cc0ff8db487a73c641e98f1a8fbf0714390803703a117562ea85c90c8d1f762698bd309ad1f6e185831e8faf174c2e386468fab376c6f147c394061f0a3e7ce050ffe381a29fcf190a7e3c6a004ca9d00111f365408a648f930aa426747c390de19b23dec55916d10b5e16e82d7037d1eee04780b28f7323ac61688ec8f6f3e4424a86fb1f323ea43c847b59cd20a5c73547b39e8610d47a2478b89be1e2a3d7c37d0cb9191e2ce8c430c8d1e963f587a48f573014332477596da1fb43ba47a98d02070a0a6c0890d12197a0a3cd311a5e051c0a681c48f4f0aa4287454b8a962df23d2c7f116fd1e8e04086608e6f3c9c79d405180a21cda3d0c88911e11e6644a8a9b11e10f6e1ed81c48f27) (q (ReplayFast.packedGroup 6 0x153c13c4aab9b92295434a81ff09e91a8635082ba9553273c4ee41c9807a0722553c53514c92a965b98ad509d52a8e5eb82c28393059429e81c895430d2c48e838c953f29e44f68a64809327745b84029805201242664a9980f2015c495444d889a0af254bcb710a7a0b0a548cb73123a262a547c9471d6d2a367f885d31fe518566ff8614840f2dcc59889f70c85080e103820301892a2e2d88b730b6e1d04620859c84971fcc1258b6c8e4f0594393485996da37c46fe8858950f2dcc2d8834f06051c965b983590b9a166e5b987250b352a1602481c4950700ec19482fa94e324147cc4911885e2442535c42f14d51da61498256833f067c3b446a38d4617f2536c2930b6212a2535c039060129a61f7834707212986149849e94bf2d9c043842f01d929760b381cc84fb295468d881d04f9296e0e188070cd921b62e68628861f2954187886c94ab33bc05d49df9bca37e44ef4a5390863b0a392cbf30ad90c3e18781050e4a346a45dc723055622ea528cb67025a2832440c5d11101293e02b8a0c800b231c1f7800503891a0e1e080910d050016241800494973b2c2b98ecc9493026c1d74a478576383c7114a439d96079c7664a41868a06fa057c0af038928fe1a38a389477254c7c243af875a2f841d7427188c609c251cc3ef10420ecc04881c4946f059c271849e946b05942504a2b870e01d41c7417982f21a1215dc9ad05750c6e4d6831a8bfb26b42fe42f3935a0bca366c9ad0d990a564d6829485eb26b417a46a7935a1a9a195c9ad06550a06223834301361a0c14083ee945316c423184a88f5f2d9c43d87ae944f07141f7828d071928960df81651447119c241845694430d1414dc29b04fd287654d8a6c8fcf0ecc1d88453055a23c2061c0c3009a19622d7c38f07160a343f345ab8b5616bc4cf4a198556183405384ce942f16bc3024a1186e21052506cb67006e1c1a46ac92911a9136e0bd84da94170edc03783ac9413171c2e98642882310641a18410940f1d2444e43f996e624741fc49fd96e62cd4494863a93e727c44b447d59c26185430f87d493c727c4301463f96d6168c33e459f80a603ca278cb71079e159c31f859e89df13bc27881c493c314d4505847f094120264048b6a8f3f36cc3cf8db4921b3b2c4868ecc93bf38446ec869a93bb266c29c49db82d212824ecc0890ce9275e05384d893ab095c29689d3815a12a2460cb35118127460bd88ec93971ef454d89a69393023c4ac49c584a618aa4e1c17d0ca927063578f850fed26f63b28654937714d453249b9965e109a4dbc557134d26d61a5863a936716dc2d8864284132dcc4f68b2f041126be5b68af30fe219e24d6ce3104a638ba0c1c1831b4236a24d5cee306963b821dac3ef0769105e2088423082e2df2071c0e101c60e324d4c10902020e3214ec29d04fd269e2e483fe809f067c02746d996ce10bc01e80e683b724240ed46d58daa1b640e1499f83fa07e45be499996fe1fc456e86769327111c14048618482155c1558bef09a109be5b88419052609ba42bcd8d0d2e36f46df81ff1b3e1a4a320cb070c811be657f8ad510351bde7918f250c3a3c14355413f90ae04fa364cfa70b9d082648e86c88407080c10483ee8d932b4c275466b95b619aa360c6c90d8238147038dfd1be22f1c6f746f58dea1be219dc33b0df10c4619d86f685770aec18842b5856a37020c1c1831b851be643086f88d2321847c544bf897e3c7c79c431b863a1ed4020835d0d210c4e18987b506363ad2431c3131d61210e1898eae897f12fc43143339e7a0cca129cb6b1086094c5b3413f82aa04fa4bfca030f211eee01087ba92c32d9c096890901dd243e16c81bf0c62243a496c91d12fd215648b89608f671ecc5b74837906620da0b6c16102d9013e05b804e9023068442a477190222daa395c5d30ee11c3e496870e8e2f0b5438b446588ca0aa4395460b8b92182a30dc61b16e1076e00681da903316dc574423782ae08da3adc04d10310b1623d82c488ef0b3c23b873883cf240c2b9890d03cd11b62368345051616fa324c4790eb500264e980088b3f19245b8435788ca0d5c154859e931f1d2432a473d92361cf234bc6b90d2d1c163828b66931b023c091498b95ae16724c4cb010b39261623b8479037d260613f81be92ff2cd4461497b8c7a19924bbc87d16e125d679d833287fb2dcc50283fc92e714dc26e84a88c8f2dcc48b8ad70c8d258e48b896292d31d3432a496595c6192a4b1c27b12c32b5c46a447188e211cc0df43f58892104211bc153029e0fd205dc0bb046e2d9a4aec123173204924adc6f50ded206605b8197103125660918b9b024d255e4f28a9b0e7d2556791895390c63cdc25f41379a6204dc697495195be192a39bcf110e6e0cca09fc56510e619b209ec13f027a048a4a4c61316e1251e7658bdf1d991c06380831c9287113c029812492771b8436f84f68f43271c3d0493996762dba49bc9fb14c50f2e44a83ca926b2dbc609862a8e5b04cc3968b66925f138c0b987dc81db03b45b341458f1605140a584829257040c0e2492596da37bc30f8df91c1d21b65b38d0710d917762ee8b689243266c5b8491f9322305248cc27b0cd91eee1be87ba89af133c07284d6900f249c49581c2858b0d4c14382c5100d244601982f684db04bc098826d06f9) (ReplayFast.packedGroup 6 0x2434352890b0d452e5e7c38f951f561ac4249831705822e5657986af092a3e9a5c9cea116992e461a380c507652e3e4f388c0971b271c4ee4b8b812e04925c4cf131e4d2e1e023848293031d6c4c04b85813625725a6c5ff0c262c42584cb6d006a06fc1c1c21707051dce5848772958304ac097812d169927ee127878a87072db412d838292332c0440d46338d223e6424a8fa90dfe18ca2d7c42f0b5d22ee009800f1175076e009801503b504fe0a88157027d1d160a8815512311b364fd874486271b341894295852a0c4a368c6cd0da1121e14a86d0862f121c18b430b890e0c2a375cac10dd52e0e5608efe958b2b0477e42b5856a2b120c1c18315890bce71482f2958736fc5614b5f96be2dca5c0c6d516dd1f9e46687e696f71b745b74ae395362b8a386c9150e192a0e5418b7090db21b45b6491192222dc245ac6cf116a2d9a3ddc01f0f75288623081990a5e203a2bec47f0af927ae3618b6e8c9b11cc32644238bd2108a4b4c9eb12d100b605b802c92470a0c510416d88f205b2408c81116d11f0e49187c296f327ac3b284ca88cb0d142324b77806e2d6e09681fb008e01aa2fecb5b0bf91d8643c876116f92dd643c885285a70df4090403585a600d25b2c215042e21325b1c197032a06fa432c8650bf900d60cb803489f313e47d04b61966e298a5a5ce1b15dd0d9e1b38b4a847708cc036823a96970d94238864c93bf383c35045f99696277a15dc5f905752d7e2d8836b06052d764e3879889eb13d434c4b5b9bb221925accb2f096b266c4c8448f920a3e147cc8f951f523e9c35884b48917122c24781cf839e2e440e6426b84d62b0a42bc85715852b1e76b8ac696af15843154b5584c618aa5a9c37d12b92d4639081cc967f2dcc13d8b3e8c8b2414322462d8f1618b25a7c47f08c62cfa5a6c13108c60c742074b4b967a383a5a4cb691b4207fc17a4b4595322d141be4b4784ee0712402c1bf109a20125a2c2a30cfd2c7e3768f11163d18b618e8604896b124c35784870c5a0c5c25a82c0932b113c589460589522edc25145ad932a26fc4c844238a7616b421182510c091c9e0ca8726968700f429e8421109a0c025a0c12d03f601aa534ca69010e071259fcb7316622b324ccc99916d52cf630f8df08cc302143304b3b9c0a381c52ac24714a919360ca864c96731cc410b80a09667026c12d811e965b017432f4b29966e2c52574c1f915d10ace02a82b2920f3b2c4838ecc964f041c0e244a5894a2fcc24f47db9d963b3448687da964b2da46d081ff0b952c3e6c68b691b4207fc5874889958e251c4444b059d7e2c421e8c44716090f2678c8f1b07920f445be4b2386222c761998b1c829305240a24b1f9e4e256c4ba8b1d920a20e258dce2705e513be7d084ef1f452c665b8803d15a521762e381bf06e2217258bcdbd15852c565338c3b14c52c4e1b08b0496233b545634b0f8d2613d2586c45307f614e2583c03f007a194a108cf191e360f341e883c904212c1604b83ac960705d431444f989f23e8a57cc4f51bc927864f08a6695ef13d434d4af38c5a12d2577ce2305751e4e1db8a0b10e918ce358883a8c03026c31942fd85fa2dc208cc5bb02320eda17fc9e50f250bf617f8b9705f913ee30085fc8183030404b811c89f313e427d81c48c7b18f4313458193ca2a6c2c04aed8a9e2da23e7c70b15b90d7e1af87ce8f43240c3d04aeb9df63c342638f2295d3093c0e54223905a20d444d8b7f0446267a4b4c76512d12b9e048895c8e2f013405b871695c727dc59888ac8ec3096409047458e8a1d8432a464d842a1c9a264c4c90c9916fe2df81be95c32b5c412403380022392016c03300592b7e04d811e95bb271c29c4adb95c62b745bf4ad98d4a1aa2569cb7108420bda567cb2f07f12b365b98ad709d517865b58ae50bc12b2e702824b1c0d2ade1ac84210eb921ce25484a50b6e2ada386c8730e191b2637d89050d912a362e7883a94ab092c0e243cd87a6071478c83cd1e3526b653c8a6e8d933e647c28fa91f2a1b2441d48bf9e323c6c1e988bf0a7d26ae0f281d292031a9c35447db9206074a2d2cb730b5216e42d247b5898e1c0235ac7ef0fda1e9448081d28b7f0dc42df465b8d6e3e9c24385cf0fb60d7635a84b4863b16a42d68b7c863726ac52a8dc9063501064d58a551b9226b418e87b500820d7432d8f3290732a3441c4269951a09a241eca8d107920fe6e48a55107d191654686448bf726ac52a8dc9135a17ea354c9ab0d510ade6e48a55135a0ada2fcca551b9217e2375c9ab0dd513064d584c083b329540ec45f5935629546e489ad0be91a9e52a8dc90d4d1a7e52a8dc90d3d172e52a8dc90b95185e4d58dc914aa26b430b469594aa1a52300ca551b921802432ca551b922192176ca551b920bb2082ca55020913d66e484f48633372452a83188d7f372435f400b9b92002c6ea8dec8d7726ac6e48a55135a1aea243ca8d090d12d654684b4958f26ac7754ac59b92374a561cdc91ba12b064d58eec93b708f44ed4abf96e616a42dd85a486072dcc2d28bc506051e1e3f687868cc7059433149db8cee19f42db89da806b00d40614ab782d2183a195cb7108421dea17acdc91356295417a86a9151e0caa41dca8d0d6e20ea55ac3471369009e0138320955f29ec532471996e6247438c4aad8f7a)))) (q (q (ReplayFast.packedGroup 6 0xede0fd804b09f90cb61f7872914b90c8e233850e860f14ec2da413989061e2c023825902720482169cf911f0e3e547d58c0e853f3e443194201933a2542083cf911f0e3e547d586b706160d743fb85ce816302c41648b6b05b62dc459b899b040220c4490810710de233c3d5425795ae1a82100c0b112362cdc5b58831020f113c36e80530176239445d81dd012e0b6206dc5c9082902c60588b6b01b611fc46540db81622dcc5b58b3701b624742b740f98906038615084d881b7036c3678b6681b702ec0588b6b10622cdc54886dd0ba62fc4289844f06fa236a065c27b115902c606583470161032e5b386ce816302ec06d8b7101c214b430483290646154c235852716d620c436e805309962cdc0cc85230bda179c31586cf04c602c42df80f906fa09fc18388da81630c9402985a9063a300c43c80cb06c602c410085450949032e03380cb04e503e638b80530aa616fc12b80f90c0e06fa07cc37d038a022c4ac40db81762dac41880db0dba014c2658b3701c2154c22781991176236c083812f026203e43a782d3053e0c84081832d076e170c18e410780a611ac2a988bb11b604bc09880f90b7e0df4226829f0642040c08383b7095216ec2e187fc85a7014c2a982d28e9f244c5c645bf8162128c0548545814607d2295c9d3094111364898b8c816302c405381f4882f0f5c4de40db8dba014c59b844901722dac41888db033222ec07c835908d617cc2a985230a5a2dc42958545025e02e4224805301c20fd406d8659089a105c2df8ae3157d0c7e3a7831e91b7014c5aa812089972cdc070855316d620c460e87b30dca1b3c5b380530332302446d8553166e2dac4188c1d00a61ecc0cc8c090be61b7c46b85650995236e5b8852d0c1227cc19188e500023052265c4cb01ea236c4724c1d88d61e0246dc99b0e96236c4c84c0984c6302232cc0b70cb116fe0298553089e183450c80f70b7e09b43df4233812e08ca293c527064e18221b2c42106ca0fd260cc2610579305e15083230641304e0cc8c0d8e4207d2340c04f037d178634085e08c6b096c31a49218592248429c418f831e2dc24a1c74f174d08c63b2898e81c30a5c1188b7301c20b6c1648b71123a266c29c88cf0f55038611880e108fe2dac465cb73166a0fe2070c23116e6304c0708639123a2dac2b7cb7315ae2f92070c23116e62db460986dd01c227dc2b740e18aa6113c02980e1052e0aac3678b670fea0df460688cb012202ec4a14c1384622cc45b9498993122dca475c17b11d5081610281c49317262c5b94bfd84c627124d7ca0511c922ee5aa811c84632dac209883104622b7c59b86e484632cdc5b588bb05922dc420985530dba014c0cc846b052e266c3d58231089e2db4418862b0176098c422884b05a6047c1428101013a05f430689af08b122ee2a98bfd00a6113c60980e111762dac60ac44f00a624e441885530d9e18ac05d8b6704c6047c04b8bed05a5304e14b80d7051230325fec8bb12722dac41886e4919707141b1804b064122ee2358b6b0dba113c45d8199052e154c2918535179a2dc44cd841311962b7c5b6823717f930365b8899b181922ee02985530c1a1fd42e3848d10c2148c0ef86cf017622ec5b34c1184b61022607c83b0b9e1fde7c884950fed204e40987a497fb24ec5fe4bed83462fb2606cb71064223f43d54c0b814e02c445b47ab8f562dc2604c17d0509301e41887b2980b098c3ba4c0390f22df412c895898032db412d8bf297ff07fc58b4a198b8e28625fec6e111ca03d43364adf80a6096c56f4bfb908a18aa5fcc17111d5255e59b89568297052c035444d8b8611325f9cb6d0b9205ec119485b96da172442d42658a660992508c5cd14210b4e0f482d29177038416940f78b8e22ea070c0e101ee0c824e4c12b13912fc60b884e30fb92b7e2278ade891f3c14575870912a60ccc2474bed834206fa5f5c8310dc92f9e53c89e514dd2e2e6ec8de317162daa5f2c59d188213aa4c6c12b13192f8e05c825b0136111c44546e5982e18aa2d9ceb70dd21b947658ecd121a3b0c48188430b662f8670782f297bf064c0e24bd388fe298a4f5c105061e346c4f58d069733210c5cc4bd1807a108432e4bcf8e162642103cb7315fe081a5e5cb73166a2a4213ecb671a0e09f255dcabd1576298a5e4c01b003200743ef4bc79db21baa5e0c6a30c3e2daa3dac5f50f692ef65b984630b8e10525dccb6b0d3e2ee25ddc6131d452ee630f86a293c32784531497792ee194a462c87d1189232e4658666976f3adc3098ad891ff23fc35a492585a22ada18bcde312490b0618b82c0967b024409246a187ae23020bcc21502f1099e1ac826685771a8459e82ba976b20cc11e4267888e099a5d9cf2306652ec6575833287eb02e41fa4baf90c63b0a03fc21700fd217e129885e942f094450b4bad890216fa3c2c9670f0912ee60784ba97571b845d4c6df0ac9099e2e6826696072db42e6821516052e9e3c3867c97171a642fc47558ea21d54129808901cd1efe05a8b8a86572dc4168832a863f1e1c3df430b86160c7a5d2c89d0c1d2e8e4928aee8e1b27bc3864b9f834e13325cec1330ac12e6e082869297333b0c5caced915891aa63518f990d4a1bfc35486ab0e023e1c7ca8fab0d62124c1858b95063d1d1e4f887470ebe1952485cb11158e) (q (ReplayFast.packedGroup 6 0x1afc209856f00e22dbc36e40719a36026c12d8105023a257435c89d300a6060c6f488591d6e1b0458d829503da2da4209805d014201c45b786cf16ce2dfc46b86df045209ec55641ed8d9e2d9c6838713103a2aac5c58aef10c63b0c36984f916de085c0f68a03140a239227cc1bf03ba08540f68a0311c907b67ee8b6f166e1b3c5b3881d1a0e346c70d8fb11196298c77887bd153613040f68b6f166e1f345b8898707be13aa0f6cd8d03da2a944c341ed82f617442638ef11efe211c27c885109060ef4268820507363c143768193043e091c6f88e0710ca1a9c75681ed1d7e2b145638f1104ea3c9c591456f96d210341c58b6f0db9104e59c8b7285032dbc17182e10816100c2098b6902f60a02209cb7308ea1cc2140cb69081a0a0436e838b84b6264a140c41316d61de45b483f707d6100c2068c4b0dba026c12d895d05022da40cc8b35123a311c4c58acd0ade11fc2a7883b00ee01a4580823485030a041f785b707160e3c03888c685032da404d895d04b6066459a85d704b624a414045d797ca13ac2ce847f0bae153c140883b160201dc4204c4d953626b2625cb69033207dc5b4854f116d1c9e2e8851288272da4209846f0e4d312654d8be68827103438a80990825311e2e985cd152102065b3812b010203b222cc4590a160f8a114c483045210b4151817306f9027e06f8025013d264e04d8992988b27b45524b9397262dc2057c1f1005602ba4fdcbe516e5122614b84888e0b2d9c270837d0e0a09444fd4c43808e304a3c0c46b0f0101ee0398067046901be03d806f04690f6e148860487a73c6c1e983da987f2b543214c3d8112021c241887282931f042ca414580960fa20a1c1450292050c2414705941a1c1424141b982ee06fa0dbc1b9036e197a4d4c19908c214bc22b81cf09c22282071c9a901c6135261dc41d010a0e1a14ec28305390bee29982fa98730a2c25146c38d862dba61ac07b00de08fa619c03905852dfe4fb8b7e805707c40158284848b0df4122887898632a6c49d8b6087670ecc5334c2f981230b65df81ea98530f041c54c2794f200f45b84c2593da2aba4c4cb73166a24a44c48c3d109101fe042807e8bc702242f149d788fe27dc4eb42a1854226da611cf130de6256c37d86b305820d743588fa91f3224144ba8c21898e3c9a2f0c5e116d52dfe5978a9b14c50eb600b801106e217341d649d793ae133a4b6c261018925ae4b5896d16fd307e7c886911f320b4a1d8c2ad112a0ec21eecb7315fe0f7260ec131087e048a070c37d04da038207cc0f9038930560e2828f081d303e5b38039025a1972601c70912ea3e447bf89051f321bfc24a848e97f317e45774b8d8112183a59ec1c509062fe2586c0890d7a183a457cb67050e0a3448481c506fa22ba4eac29313a92b9e1be8a5c957f06fc554c28b09412a1648e82910a75297648481bf009a03ca505cb690e4207140b888b6919f05ec12d823e90f72d9c43d88ce9403015447449a58dc21b7c34748cf86fa1c1a347c3d70386107c34748a196ce07dc390837d0df3021c07645af8e5216ba340c2d90d01198620f86f88b2314bc51a458595aa1c44564456382562cf226cc08501d90ebe156888d075d0ede0fb81fb0e420a8c467419d812e076a053c51d014e2d9c5b786ce814f2da405385910b2606741afc9090eb619840df427f9456158a053c28b06be09fc49c8bf70be617b42f385850af21644053828b059e0374286851b16e20edc26c8b6907761e2c12c85de876f23241db8b668a07098c2ef427f8bda179c2bc8591014e2dac1458b6f04fe140c286851b00021b3c5b388c916d2080c36f86e111ca22dc1eb817d131e073c0b4865484ff2fdc2c8828b055209fa33fcad50cfd1cd63dd824304922df233fc92911410ede4d284270cfd04665b481990aa60eda053c119050e029a08cc591014e035c08c858506ee19fa08ccb6f0be611345b840a78be6247400085910b0a164c5b785e70bda2fdc5b586cf15ae2d9c39a899b089a2aa44728b0d01762804053835f055200dc44f850d09b219fc08c8b6903f6011c035810f02221d8239ac591002e00545fb8b7107321cd2500ca0111822da43c9cb6d0136096c0b7888a814f16442c28bf706be0aa428684cf09b2029c3c940db81b62dca36cc25310661b62183c433060d0ece61f8a6480eb01d403383b280d301e403483b291e723cc1c449d38d722da46d08da917fd21666f188591bfe1f524bdc01f003202441f783b292b3019c037838892a3271c44a88e8928b01ec0398388868b0d14154867e92430f04048812b0165246e34489b112890e46149839091f717441dc48db88860aac50548cf8f26143a2fcc30f0d7236a458b8de5063217e45b5488185522202456cfa908631ac4218488796e62cd448e84ea87eb10741fa483b96d207c426b87208f531d343d447ab91f625ea3a7c1fb039d0aee2e582ba8e2704ac57346339be2219221dc44b0876267a061c1bf0e2a030a314c2910e41182668d881d0d29181e7508bb688631adc41d835d12720c2a212c4250861170e447874a841711d447642059b6636d45b4820b040916fe04e8713023905be5b6816f0c5116d64438b728153028c05488b68ad7074443d8a848a8b2dcc59789290ad514ee1a583bd1191149e1f788c889970ecc252c45311d1) (ReplayFast.packedGroup 6 0x239264ac44701721c4a404c17f1011262e3de854f1629245e5b989171315324e01a81be850b30b41424c91851e0712456c9051159097e12f82bc8467174c5808232991f27b45324c8d90b22c6a567cacf16e531ee00b8ab68adb15b45fb8414970f1384271837d088e03cc4428b868ee71e9463d87728cb73dfc24a87fb0e06196a642c42b16ad176657f89f7046e17624e7c453139e047a152c2a50e5d25ae5b4860b134e0394036491f92d63c62373c45301a6247c07646d38da61b9c5478ec2947f0b5c38248578b8e28fa1d6cdd910b10a0e1418626854b113c04d82a507591a4e18786928fdb1fb41878d0707fd1fb642b8b0f190918f65b887ed0b4618f2645c0530892047a5a5c37d04da0a8c28747ff96d213341db812982560244094463d8c7a1ffa451cb6902f6228a313c023003a149a30dc6270c350c5e5a5872f062d322607a89dc990f386c58d4c859716386c5774c839fbe165c7ee4c81818a232263fc0170eb931f65b882d5122131ee42587a481d707740758655037e05a42af4101838a0fbc151838f0202143a63cc02b100207c2186c021004600742d8873085f30c3417c4c7784da2572247cf051de23be47898c21062209d419989050dfa123a2b5c65d110615aa5c6c837171a03b263ac39b119131ce5b98b310c7503de2ab80f698e30b140df490b8bfe242a637cdfd1c25216e53c885a989f3adc3098b049217313c48544b196e60d1c258479f890209923cec79f0f391dee143877a976b2ed45b5407587de071403a88f298db29e453744bd897a2dca551c169038d1a3e36f868e90b7309c29a8aa316e1072e53c8b7114f227942178c69059e3192057c04b03f607d2036cb6d02f600ac42d8bf300da02ba01dc03b03f6072a635c18d11e12a8e5518c68954f2cc454f450188fe1404553455b8ab60af2634c535184e0bda611cfdf1845319e02a87bd05091e6e3a9879a942f285c5b9496b92d63c6a632ca9b16c1318e4ff888f0f2126ae54089aa98c316c41e34c5f8b6e16c41aa4c5d96e210bc01e871e98b73dfc482414596d207ec0a2476d86861db2423c3d7108d31662db87d68bc32dac41885e098af25d44a984e986760a7a136c26d09d213b443c4c55941228e2541cb710a660b245414c2b8b62209a614c0871851189e61586268b5f16bc0e54c538dfe2e5a498c93116de08c4472417596da05d44364c518b6e0a4c434465f96ce094c01e865e989f2a3c5884c4b9d7e1eae58887ab1d991a666ec8699188f27ac58748ad9f321bf44564c3796d2068c02685be98232dbc36e4bf98a3e03345f5c0210dc92f9628981c48a9b153423a860c87730d1c1f783b8878f171c1e34bd196d20aa405044bd8b8e12f25e1c4630f16129a123c2470cf92e9e34e896712bd26ae59b83b28f3b1e744d58204862f2dac6ec831694b7070c4468a5a94bf159439f4a1793da285a09dcb670256297a08acb6b15ae1a2433b40d181a2045409d8b7c815f02bc0b881c490a310744284b5f938e2ce648984b4905714cc164882a9647171c1a3882094c30d1c2754a1795aa0d524d6c5651359284620e86e4819b147c06649e9952a2a743d2499388c2153c3fa8513167a0df440ac04701e51d0e3a182a3102925de171875a8f972dac56a874d0f9603aa497c53307321af23e5c7cb0b29198e0fd8047025a00dc21e806a8c6306fc31886628f5b2db43b289bd0f5a19ea2afc28b0abd24865b8899b12ed07ce5b4819704b601340f9480388c2200a48ccb730b62118c06d49038b92118c49748fb8a6a14b41d940df81be213a463c9f71536298a432c9f71536298a423cafd0c751eae588890b12063b2a3b8c7bd11d11d563708b6e8e8b131c79145c596e627b42e2473188c603321edc91f132202ec38586e4819b071424183da818f031c06683868e4b2cc413d87cc8e0b0d3c1fa46f98a5e147a372cb6706fa1be40e245f18be2111415e46d782ce07dc0e746bd8332203a054cc0b0152127a353c90907fe2d9a322c0a70a8d10462238410856b0ad46d9818310ce36345e18db485632d9c01f82b08bf3138c38242bb85762daa1b2c2c706c9032e59880ca882f1dc43aa42ed85da17e20a7c14f082d030e5f680c28a77247429d464385da2fe231aca1116e5178e5d38b6a8baf24a448c45c38d7a178a2dfcc1116d115be4f485c289f31eac5b844cf97d62dba25dc63516d1104e3678b6e881b2f445b343ff8d9e2dba132c2c904c90fae2198a1686ab2dcc3218c3709d501fe1aa807e87a7021c490430784a20c1a1c5cb6d097619ea16ec2630b7d014616e8050857f1b945b7404f85be013a140c9310e8908a61e98f1881bf008c00f820481bb16dc15f8bef14c1005e2e88b690502005c06e840d07ee08a45b7860107d60e2c23386cf01bd0e2e1c58b8504b6026c08e83ff153627dc13c43ff80ee014c02a817b0906143c21682ad0f7a23a44c143eb8136233a114c01708161c9206fc09916cd03765b786dc80f3037406f84ce80e329e4532401796d20fdc20680170c022dbc36e4017881601c400b80df16be01c41408b6901ba037c0508001002a0fdc201840d04f2281403c86d683db3dfc322407987162e1404d807881431ef454d85d107fd01e64fb85d111f60c8c03c848280e30a046d08b6907ee0fac2058403081a2dac6ec8b6f1c36))) (q (q (ReplayFast.packedGroup 6 0x1ae2342cde91bca1852340cb3113da180a336c4750d7919860bd886082a72db46f7861f18dd053e0a98749029d18ce0058de90d8116d659889f70b6918c66f48dfd0fa9076668d881d03b10f266f78b6d00161b14360861f1bb6379a108c4f714c5083e50d8f7e841b0844106820f079111f60bb819508fa262c41d4629832a065c0ef87c9037d181e12982be8c030754216458982ee1a12141c5cb050516163038b708aff3adc75f80568adf3dfc377895b0e6e07b22afcb690dca228412d8a51008e2e7a0d4c1a9034e03c22adc573152d15463bc87a28a8f2da4131817d185d14962af86808967224c47244858b221a021e2c26108aa156a15ec2cb0f9a2dc2141cbc10c6508c62178293070d066e1d183c50a7104460b28195146a18a40e740eb8b621b5c0cb8471157d01260b281ce800f001c59888c680631b5c1be401181122e92003c0070d9e2d9a006c3bd11bd001e5b482bd16e22b8c37080490dbe066c07581a3000e3264235804d0022003c00686dd068e029c018852f060e2ba436b811101d6068c00386dd08d614bc36b86e116d6012436f8c990022003c00683d7166a1d9411886cf0dba03ac0d1852f0dae00c437080490dbe3264008800f001a2cd405d8a8506fa21ec52e825304c618aa118c8c10caa05a43d884a10c560a441318ae6822323944488c630c0a149c44f81fb14ba01ac13081111901072e12c82611901001e0248007090903ae5b581cb0902012400382310dc2012436f8c9907ae1d94075423191ca000414181be83b7096413087fc83971b7c37083d70dba2cd45b5819b068e029c02480070176025c0ed80850b2e15fc2c484850a8e20c4118893111ca2da431582630aa20a5c4348389096610cc06983bf0a4a25740e588788aa30f5c447866c8a8f14bc5b48b6b0dc201242a389690cc1151e05383eb03321b5c04b81db0afe021436f86e107ae1b3c36e8b35009202ec186837d01da2574214845101a622443b2865502d2073c0fc8bc28967189c434852b01a62d4a242c6e10dbe2cd45b58585112225a215ec19b068e012421786df0dc22da438b8b6b057a025c0ed80850b2e15fc1ef86e311e61a841f7889112d2275215ec0a7000e120449782838dbe1b841eb8b3503ba22444d288c10b0a0a5c2db85908397154415e419b80922dac56b81cb03362cc441241cb8092072c5b542578d5a1bda0e5c6e104ad067e0cf8630809301245b44175883a31fa024c75916da001c37086df07ae2dac49685990afe165c3678b670dba2cd405d8a9b14de012429a809b050605d414581ca82eb0a2c464852b07de0df40b7404980922cd454d86e10dbe0f5c5b68a6f0a6a085c10a857f0d9e2d9c36e825b0e5e29745f68717113e04ac5b88c6d15c61b5c398416f808e1312024cb3110c9001e00386cf16cd001e00384b30dba02ec57e8aff0ba60d1c3c98b68800f0d1c2598aff16da001c57f817516d1001e03f86dd088e2acc55c800701a6239400084b3090a2bfc5b685d3017606fc5b4825b02de2974024889f185512ce57f8b6d042e08542cc857f0b2e121400386dd1572310447280010e5e2da44728001013602ec12d8a5d0c021c5c60e889f025e111c2288b71111e01242b787910a4e232429583bf0ff912160038aff16da1b7455c8ab3188202ec2428215042e239437080010e5e2da43008adf04b62974229844701a62a6c09589910d1e223c50e897f116223c429a8b7103e600c4152448595fe1d645b442a58ae60b0a062c35917c5012630087170091001e05d85d315fe2bf45598ab90dba07745b6809b188230c4053852f068e151c1f5807f054a2a6c5378a2f0a2214841cc871516e22b8c5398a7d158e114c2288539090a265c453805509661f9c00380c5159e2da2517cab315fa2bfc5b680a7068e174c2a382a51536310455c8a6f18ba2b8c5638453088e14e445388f1145e2da43ad8a32959f07f427e4ac78a5e026c5b4825b03321b5c445404988a60122519caff16da2ae45598c4115162dac03f80ea9397272c5b444cf9662133a1f1cb690aae05ec1f1825b00a630b2518cda1056a002c1358de90d82341c1878b0f1bca185458d83130dd21bac76c8ec310c62e2c577432b852e21f41954527868e149a516cf0504e926de3488f911f32307c49c8106878f0d641e349678c56306a3a2cef10d5a1d12444cb67017a1362352cc6b11d119a634387ef12ce19a2261cb7304f62b3a02bc889162100be0178057098501a6048806912b917865b4899f033222da2d3ca0314c9162e2f0856489f315b405384750b4d12ee5888ac7151e1a92152c04f05490f8e5b480530aae228a153c2a7136d0ed64f2858a869b26c427c419196d206640c8801305c60d3416d82d116e22da42a783cf07c6015425d81d300061edc54d879911e20ab404b8447076912ee16d82d116e2057454d875683230b6c1688b71079e0f8c0c8865115361d5a0c8ca9b05b60b445b883cf07c6015438a881104c62da42a781dd145a23c44478a33038612ec3088190945b28b451888f087ab0f641ea899e8a470b442f98522993f0664011801f0036153c5054c9d96de1b3a12bc91d04ad326e5b988cb18822f2a64cc5b70b620f741eb8b72952705cc27184d28e5b2dbc4c78890826f34c469781370e5a290a539ca9314e629ba64bca051406) (ReplayFast.packedGroup 6 0xa020a8c00116d22fb4053854f0b8e0d6423a815102ae288438a817704160ab44bf845b088e22dc34183b682ab117425e8b6906b200041c483c1077e0eec0aa8c3b083a2fb41c3842516de170c0ed415596ce2dbc367414388ea171c5b38b6f123a0d64053815102aa09ec3e18b3111860ab4395850f1442108c1f08445028603b20d8cb7108ea171c05387c3055a23b40bb8715144104565b8886f0b8e0d6423a80a7000214bc26a834d16e226c448e8061042e2dbc5b58b6d10662b5c344891b0c4a04540d883c30ace168c1ce8a4d0fcd13565f6880f0f861c54156817711d913162238b52884b0f0423a854f0fea171c28987df16de094c59885030c55076e1ac841d16d230ec5f680a7078e153c2e38475084a1c540bb809318f2076c250442586b2029c3ae4389814e0f1c1ac88c907120e3c5b3808900ba10942978bed16e211d4053880f0aa21c545b58b6d01262dbc2508bb514f218f2123c4e3048e1d4c25144bd8a5a11d4576852303322da2007c00f0e5e057a22ecb6f000d10ae7cc8c52870310bc43d425784ae1d121bacef91df62b64778899b1d450d262688bf509a902961a48a408147029405181cc85ab3c142638683104212fc10285f484e7153c26d42238aae014c2248c1683af21c438741d58ce2151c33c41498a66148a089cf0515d503d6525894881e32f1c05086ea81cf0aac2e8844f149102d65ca89bb01432a3c75f407798b620e2022c09500a60df405a84c4804f011401340738d9e02ec4428b6680d301cc0348b6e80e72db40398b6e80d32dac3678b6700d220c403b406994b20b4428e806914ae232c05085ad0a2e171c1ba8b69152a2a742908bdb0f7a00f41ff807704a620d40e381690f4a19d404480e7086e034c60c842b0445028648e834b097901de28e8a5705a2232c28b80690b8e0dd452c8a4d16d22a5454e862b01761b8403b81690c920e6404b845c80ef21142ca87f10f820e8c32a864b01ea142c4c8406994b21b7452b8b691536148428b87bd16d6232c1ff85c716ce01dc489834b01422d9c54d8b690a42145c5ed82cf0a3a1ef41298831117a00ec01e87cd01262ba444d892f1212017439b806901e210dc215845106fa04ac151878e814318ac05d8263102a144c09d8a0a80ef0b4452c8a57059e0b5454e8a9516d22dac1ff8b671536232c2e385210a2e2f6c3de85ad00ee094c418882d106a22f456d87a5007a1f340b48093113619d41b889090702053426b89a101a6075c0ea8add0ffd01de52c8a4d16d6028452b8a5905a22a7454a8b6916d616b4315884504c602ec36e88cb07fe2d9c54d85c70a2e1ef44cc80890fea144c4c9837d00ed03465b587490292263a050c99d12c901de373871280e70b3c16a8a5700e61cbc4658b6a80e72a6c2e88a5716d2145c47587bd0dba14840bd88b70226096c63c851d04be026c05088cf0d9e01dc0398b6716d6232c05d871304e630741d080d109f12e0e3de8b6904b605ec0238284965f19c46048678965b05a43a985b10ed12b0e46080cc902b04b440a430f861e2b0c6d0869282971c840a581c4961f146460a4285850a2da215acdd9056a2daa57ecb6b0c4a2e7433442b5948e0ad430f8df115ed152e2aa854a87ab0f543904aa384a62a8a577cb6b0e1a070c3a6867c95cf0a4c2d88c3a959f2b8c5b74ac783fe2c5a562c1ff15ed2afe6ec828295672db43978c0095572da410188b69467171c155899484bf114412f42af80a60aba47fc8ff0f0d28be43e899b0ccd01a65b4806100c615a40348a0a83e32da40f883e902e2011c1f744a78a9e304a251c4a7179a128a50ecb6f000d21d6536852b10e927ae6fc8be0896b247425a473780c62cb2318cb370c6104160828ac31b422e6a361c68f0d72346c3618d068d7f1afc39b4779907e24b436081530ef127566428b6693a72e345b549a993522d9a31ec7ef0c7926ee76d8ac4934b3b6c5c146eb9db61baa431ced917051b4e43186d292d7218c762484390861b4a498c8431d890bce70882f2856b3844577400b856a002a0c1c1831bcd24b60c18de8907f060c005469b907e1a6a34bc83f1bc90c3e18786968d730c3c35c4105820a1a5a2a8cbdd0aa124964b58b6c8bb32cbc2ec406d80da2da2444cb3717cd005600a8888908f211c5b942ed980e2dba15dc2ed0575224e4fc8892918314bc4dd434d869a2dc230dc61b16e122c63678b6e82eb0d0c0ba48a794f231a232fc8330cbd223e61f8b7290f72b5c6284865868e3182404c9e518991f563ea8b728b6b16d45b94589832a1622267c4cf16dd19a634e86688adb2dcc2e6821706c215b23e6cc9f16d11a162b68b728c67056c40446318d9e341c14a87cd10620afa14ace1b061e1ae40c189d30c660a5458d86310d09209668d881d06311ff62f989248c6336845b48d1b103a2aaa1e4ce1b1b420ad45b68def079227ac14a89d30c611ec63d887cc8fab2cc462247cd9b420ad413586331c360a5458d8c470d091ec63d88b6e8f77111c59947b1899e368415a8d1b020a274c31987b11b420ad468d810513a637a46ec88588f630c4c70d8b1a8f2701bc3dd479184ee1c8239bc6c10e6d1de658d82948e6f323414a473195021cc2318c63116351cc65978a648def0ff450188e48d431a846d082b48d43002c6ec8de70d82386c243468f820a)) (q (ReplayFast.packedGroup 6 0x247432085ad0c4108965b3822513ea2adc11e8ea30a2227b4258423d844a27d459b823d05ce2aba11ec86516ce00f4112842115ca105c29f86310c3e341c35c8d1b03b22b1c49683ad190e210c1638eb7006a0b3418b8baf1d5603c475f81ff166e27d46d086091bb22d946f78af71c36312c4d286ef047a1a8c56c8efb1e2620746c686bb1f6210dc78286010bea320c1d7460196ce171c59b89f51b1a386c1638eb7007a08f46d08ae50842105c29f8dd91f62207468d861f03fe341c78285f5075e3f7c48e881b162a237409f81850dbe239405688a90f95144653c8b3714c910de2eb84b0844b2cdc1128ea30b1614cc23a86bd00d231b45d5422588c610dc11285330cd908965b3863110ca187c68386b903b22b1c49683ad190e210c7978ae5166e3ec43128767044a3f7c6c687ed1bde3764755896b01e2144448989c70dbe1c3456e85ad01762ca40c288e50e1626743d4458b94f22cdc53289f113de2392288cf0516ce207468d81ff1a0e368427d85ff0976269478886f30e12315c0898e1b05e910de59b88650ea201a421b82e70e7d10de432875100aa06642838511166e02ec21b42e791ae162a11ecae51d9608f41738416886f2d9c01e8ae90b8e076c01880f304c609844b38b5713aa226c21b878b0c01202e59b8621105a21144b3475195ca2cdc3b382251bde1d4448989c70dbe1c3456e84f90b5a02ec0c288e5165226743d447518c4a3f7c30f8f2f1f622cdc6d087508f531d3454a877304572bbc33a80890cbd089659b822b044a24dc58a4767966e2abc4f189ef11c91d465b386311a0e1ae468d81d9158e24b41d68c8710861fb4755896b01e23634782881d03fe376427d85ff0976269478886f30e12315c0898e1b05e918965728b37123a27b440d8afb0b5a1df43208a770c421e9441681850b2a19dc31287510f521d9c0e9464193da2cdc53242e99656190211ec84f003e3b2c52182e90d0e1fbc11e47638ec6202a461c8d11629220e59b85ad0c4229ba056c565166e2d9c02a81c3165227cc4c581dd14ca23840be85130f92151c4848535085a18ac12981c7015a071464a8bcf1105188631088c292932cdc594898b12911a5657c8da10d290b2e0ce834701ee0b1416548a7850e229a165c2cb06bd023604687208f3729ec3cd4a4996e200f4217829318ba2f5c54b4a4188ea09920fac54f033207d251ac37d13a5285e2638f051de23a8c6838b67189628b44a98b970e021aac40e8b4893eb153c4dec475029126ee4738b2891132a6c44449b19d5a37641414855966e279454d8c6c8d3b2db434e87ef165d1fae6f78af71b421a521e1cef9078519be41688450fd619ba0ebc1d710aa27d4472497f8e021aac4b2cdd912011e6e418879a92a32cdc63688dd00aa259c2a381850dbe27cc403874b0385215656a8b3511a9194e57c8da10d2913264e981c487eb2cc44f6885485670b6c1fa4149833205220c7c18f0ca60acc26482b0863f056c0bf831e9293304c23a84d6926f01543de8284926b08ec606490b8d46242a495c05502fa07ba48dc4f505691dd65b68b0b0ee924565988a1687171e941c544bd9be212f2476c1ff15f1195632a86a28e572344473872a919f107c56a8b8e917b2cd433f486f90de187c5f0486f95f221ba3c0c2db0be61e02456c4951efe239c75b86e909821bb44ad8839120a25d47938f11172a2ebc4ef8dd915ed0f5620c83d4821304243024893953613dc537488f95022cc453345ab8b560c0a442ca790aca299243dc05900860b0a438cbf101f106ee0dd81ab0999192646888e70c9120666ec88588f8f1f1c33e42fd8fe22062137cb7108320a4c42f838f04de24ac17e472b9d9a1caa437cdf11bf2195417945d795aa175a225c5c10896306242fc2930b6228aa3ffc42f010a148a3f3ceab0169037e7518b711d7e312c58880df15ed1f3e48a889287ab0a4c2d8838f14560f5225ecaf909791e3e5888dd9056d19862e886608e573adc582471182ca0e3c38d83ee8e1f2cc448e8ae08d131e9c5b140b592d602d2338c84f120119566ec8af68c972a5453a8a668c332a6c49b42f796e214f430c82f7051206fc0b28b508c933b3475b8b988c8b11cc51a463d96e6279c44743c39e260f0a2e1cefb1e220f0a2b3c89d0ce50e3e14985b1071d15465b9888f0b3a24cc3884523852616c41c343df8ce6165404483de89a72a6c531417389c6118c0b985c909a51486047812b024d140e5b587f30cf90956385841d132108f65b58ae5047a0954551867489f32f643e7416f803a006c1be80b902dd13a65b48037003a006c00c87df038e066429a8a6485f70bec5b844db8a6a299a26ac69b0d463a8c5b88ad901be0bd2123c91d159102ae0558246897b37e415a445d9f22218c78884c70dde3c9c4ad89751159116e5fe80f2888b17042dc8b7c884b28b462b43e19df20f0a1e3c27518ad0f0e35682571e520ccc18888ac875f3ca479184bf066613a2135ce1b16d207fc1358af90d320ad21cec52f0dad0e262a78802869b16744fd85d313250a0654d895083b7118c28941b183f6012c03541578b620c0a0aac1c3137905461a3846b0c8a12b20a1c62b126a217a08ac5b108ba2da425e8b71014e0f1c0a881150362018402e806302862daa0a8c0a708ba0f1c2e38155052e05440308447075e) (ReplayFast.packedGroup 6 0x2dcc57f863c8443195475642099d6e341c35c8b6703b22ffc49681531c362c6c40e8d1b16e62cd45b681ff0ca62e8c5d782950da6062c4c48f051e5e2b547ee80550faa081c2e282090696174c778882113161edc26384c11b421bb406f8aa70c262e547888f2712ea0cec2638f051d6e341c35c8b6703b22ffc496815316362ebc7788b951e223c9c4ba8f9103fe2dcc59a8fdd08c2125437d81f71b1a20c406141f7898e3bc47828eb716ce207468d8b6d0c3e37bc6838bb91d5a15fc516895312fe307a06fc4c71de23e4470d8f051d6e2d9c40e8d1b16da187c6f78d0716e23a8c01e842f1d561f9c6ec84171e221fac06f884f1e4e1a8c516897515b2254c19d86ab0d221c047cc86ff136d063e5178b708317341c5b38da10c1104665bc88ce81fb1dd416e8238818702ec3fa837d01e6018e1318966807f2cdc0c780fd0aa606644328063042a085c5e2803f16ce015408c84fd031607dc061867f0dba096c02783c5023e0dac24084410b55062e1108227050903f60c789ba80c7018c5b8803f10a9028e6ec84fa81030d1c217803d0a7a0e3c5e4832c80c721945b68b67031e00b401e803f12ae062c29e842f04ae06643cf82650aa6004c032806300ba02042bd88f3070e03f445788a1014622da12bcb670b0229220c7c18f007e095c5b88b3715360bfc0cc80550b7d095e432818f0a7a085410b8257073219b212bc03f13ca3192112c2630999079e01e86d70526156a0c7c03f166e095c05d813b16ce00f401f842f16da01540c78b0b10aa2d7411281990a9e1a740f3886b16821f34115418f827621945b3803d007e255c29e842f164622840c781990e2e153c23b81cd01260864505425796e2202211ec347085e1ffc43f839d0e220e62115c28d0dc908964f28c64843306fc02e8960831f2794632418b807e25a439e88e4831324b41d68c86830f2cc4647413f8a820faa080c33b12a61a447cc86ff142d00fe01f86dc81870d1c1f788cc815b30a4080403f807e2db40bd825b166e01544c58284807f04fc5b88a79166e21945b38055131602ec0c286df0aca22144d6819908ea2374056834f083a261c4be874b095e239401f81dd13e6151c49589671142094c06140ad9a0e2d9c35c81d91a362b1c496861f075a321c09f8ea1015a3bc40c28b3716e21b7c4d68649107e1b043688843098207fc40e88850d2a01540cc85bf1c362e8c755872b1df23c4c3798c2111ce3adc6f78a9d152a23844688da10f9a15944c586131f223cbc4ba833b030e175c4a88fdf106220b441a8d8d123e2ee45db825712a61a447cc86ff136e1c046ec8616830f02ec5b38b23030e0df4131896704a6294438383db007e25e430d4187964603cc095837d02e2129a061cb67083a1cdc0618715053906066d08b67103a346c7508d071bb213ec70d8b9316920f0a09fc6dd027e27b4258413f90ca06044328b37027e27d45328535030e175c258418796ce02e4217803d00aa2c8c208844711420b340898b6300c205720c0cb6d042e08540c08475125d06065b6817b04b624dc594415d8e6622ea09fc86516ce10bc01e8b3700aa057453c8823017604ec0c08533033211d435e82eb1682282c591895104a620c439b813f038d060659b8a7914c905767978ea3017604ec0ae886516ce02b423a85330a9e0664217803d0b8e0d1c08981f703f62004513817700ba24ba0aecb37155e1fb46838b670d72076468d8ac7125a02b46ec8859190e3aac77887e7103a07fc6c68da10b963ec431888430982187c26386ef1186298c76688e70e563adc77c8f13184225d419d815d0bae12c20aecef11f223c1451689530d22386c354413f812624ba089c0551136259c13184cc815b04fc4328b67015a1b745b6817b04b624dc5e2805516da044a09fc6dd16e229e443e899b0cce234409f89f113de239209fcb7114f224840c0887d13362cdc39f818e822705ec12d80bb0a422522016c197005902b605689ef13e22392056cb7b02262d9c55b8865022627d45b3803d044a100c0c4818b0cde19440c680030962171c59b8aaf0efa08045728597123a175c40d8afb15e2101c1d1850b043225bc36f88d3027e02b2089c6dd0c3e341c35c8d1b16ce0764563892d075a321c3188225030e062c3cd87ed0da6063417a8ea31d5625ac0788d8d1b42243440e81ff00aa044c5208533033211d475b86bd0b7e3afc6ec8def162213ec4d28e1b15b23bec78986f302ba27c44f788e482bb01540cc85bf1bde290475b8dd91e5e061c0c5879b1b1a3684486861f03fe1aec7948975067601540cc85bf1bde290475b87cd08ea3764797818703161e6c6c68da1121a000c0ad861f166e3e440ff85c700d222fc79189530d223e6437f82e71fbe041c3da8f051226271c28983da8227044c4f889ef11c9044e5b382250312062c3378d070d720764563892d075a321c31881870f361fb4369818d05ea3a8c755896b01e23634328890d02ba2cdc3be823d1fbe3ec4797861f15ca2cdc6ec811312261b7c3868add0b5a02ec0e18b290e1626743a68a9d0f4a08aa100cb37106a29dc100411396ce20746838d1b164a36840ff8e1b02250bd653c899b11890b9e0c4818b0cde247444141139e0a2d9c40e8d1b1a0e1a8c48585ff134a3c44379870918ae044c17a8ad91bde2b7c75b423d966e))))) (q (q (q (ReplayFast.packedGroup 6 0x120c04b868881872efc56b87d7169e144c5b38b310c561b8436f825304f62ab43fa837d038a00dc527806a815b0ffc002409f9c0e18cc70240238046008407a406382b2056c3ed40258032006c07a4005966200144fb84d2800b2d9c03180b900aa111c2b187bb16da2cc40c58005106222ec04b83e1102a02b40128b3115ae2d3c3eb8513038a1fd43de818514c61b7c13d40258686107436d8403004a027c0e280c30f7a223c2848b7102c6288a056c0b900aa1eec5b6883107c220545c38447166222ec04b8563015a20c41f0881500aa2cc42b18ad7169e1f5c28981c502e2319c5318a0514062392056c343083a1b6c20181c502e2319c447849708d22dc429a816308ad001602a8b6700c61eec5b6844701722cc40c58d8d000a065c0ca829903c20c1c20e86db077a2cc40568777140a280c47240ad80aa2d9c598819503c2057468386b903b22ffc13e81ff0f7637bc5b6861f125a31bc40e8d1b0d2e37e4437883f0d820c4c70d8ba30da63bc42608f05098e1bb411080b5092a3e447d88f7f0786118c7ee8180800b341c5b386b903b22ffc6c6827d03fe015403187bb1bde2db430f892d18de207468d86971bf221bc7d8818b000a2d9c03180b900aa111c2b18b3115ae2d3c3eb8513075a1f7c1be845a800b111c5b380b906861b6c18384c71de201543dd8def1a0e1ae40ec8bff125a31bc41f86c10626207468d8d8d0d2e37e40ff84951f22158c5b68f051efe368434f89df0da6130437680ad000a3a8475587e71e223c9c18886fb1c362ee45c98a2d066624140f68f991fba3ea4358849306162bcc35787f71f0a12fc355858501ee28cc51f416382c62132201c34307790f861318438878b20c402a8721044a10e21e1c0b901822d8c3d38345170e137412c896c82bb111c05c803d109a025c0ae41e181722b5c5a787d70a2603045b187a7170e07840ef87c88183111c05c8097018213140f087f4877b0ef43a1876c800b14f401e82eb0dae2d040028bd5147102b62638f051de2341c35c8b6703b22ffc4968c6f107e1b04189881d1a36363434b8df903fe1a7c4ef86d309821bb424a8f911efe2dc47518a490a7a02b475587e71d6e1b5c6ec8fdd1d7e3c4407a84fb16222b641f043ad8dae1fd43de84da865b1c845b380b9084200f429e889d0dae00c426442e78e420154266826312ce094c0c286df179209ec5568a0a80c71b741d6806305ce1cc45028a0311c90b9e02a8b6703160b9c031832d16622dc4149842f030a1b7c13d87410a7a21a404281970356119c25043ad9662231a1c3c46303b6030a196c83115ae0c5c5a787d703b6030c5568a0514062392031c18b1662341c5b38295065a131c77886b903b22ffc496881d1a36363434b86151c362c6c7978f051f6202ec0c286df04f636844608a630e820bd44708fdd086a118c5fc889f102a20dc031432d96620cb456b87d7169e144c5988b6700aa02ec0c286df04f62d8455688e10fea26441be870b05fe03ca196cb71096a061436f827b11c2298a17fc26316ad0b9e36e8b31118e0bfc1738731140a280c47242e796ce062c1738317098e3bc47ee8d070d7207645ff892d1e0a3a8c3188dd910b23cbc5988fb11c36235c58d86df108609ec2608a630c9215ba18bcb3115ae221c1fe8a0311c90bfe59888c705fe131c7788d070d722d9c0ec8bff125a207468d8d8d0d2e185413e81ff05ce3f7441f86c11e5e3c147d8818b1b420c6443783131c360bd217fc2e716622b5c44383fd1406239217ac1ff1b1a341c32186d3098215bc05a8abf1d590b9e5988b6700aa0b9c41882f51662231c0e842f5868e16c400688c708c6030c5568a0514062392173cfb1068e0bfc1a38b3116ce2b5c17382f5096a02ec502800708a6091c46087130ba61b5c5a783b717ca00dc08942e7831601545b88ea30a7a376417342ff8396001a0e8c83100aa171c5a781db01862ab45028a0311c9072e6c687ed1b42062c24a8f911efe3cbc2638f051de2341c35c8b6703b22ffc496881d1a361a5c30a8c87107e1b0418986d309821bb44ad86fb0b6200340ff8e1b039600f429e842f0e76044a0e5cea11d561f9c7888f2712ea24147cc8fa90d62124c1858af30d5e1fdc7c28953145a2e4c6ec8282818f21a406380c903a1028e5b68def0c3e028a056c4630b8e16c429e8081085e0a4c36b8523015a25cc06481cb10290bd659884b511ca23643e142e7800e341c35c8b6703b22ffc496881d1a36363434b8615107e1b0413e81ff1b420c64437831310860aec755896b01e23cbc7828f7f0b8e076c0188e1b050617fc25d89a51e221bcc4ad820904b602ec07942099b1a2cc47d88b6d1bde187c3878b491805062e104819903160b9c4c3418b8dba2d9c01f8b7316622a7c3188ea304ae1c642638ef11e5e3c144f68d070d7207645ff81ff125a386c0c58dd911da216427a8b1b056a210c3f38eab09823c443778f2716e62cc47d88fdd04f2231c395842485cf00fc3ea42dd8b3a11842e984d684cb2e545dd87e684130154104817b04ca096c204429d841205ec13280550b7d0996594825b18cd08262b88209007e2db42ab88e71312113c5b98b3515aa1f544f6834b141209e44bd882118da2a0c50541b98f7e06e212bc91516e50826104803f0faa261a11ccb5501e5082601f8208844f) (q (ReplayFast.packedGroup 6 0x28e20c2cb0508b9060601e85ae82bb2d9c29e86d705260d5c20e834310d200344138c3b017a1c6c0648165100904d615184e109a102f61ab8b67084200f429e81c9017a15aa002c6dd000a2cc446341139662231a06ecb6d15fe27dc1318a1d11221eb441740c386ae324a056c357006a14f45b181bf08ce0cb40b28276808300d429e8a250dae02144284005808200144c3404187fe01040028831017624cc1ff8b67123a0d2c02a83e101e6205409580ad11ae09ea056cb31184a0ffc5b3805504f2299446087e3126e1e5c5b881bb02e210bc06e8b0d144d010668d868f1b1a041449681ff000a24742638ef11e5e2cc47d88f0516ce341c13e881d15f218540208fdd015a3dfc24a8e1b052a2c6c6d086430da61304376895b107224144ba8f271e2226c405a40ad9a361a3c6c68105125a07fc13e8af90c2a2d9c40e8d07098e3bc47d88f05162a2a7c7518da10f6220946ec886f057619244218eab1e22130439586f11e4e0f1a020c1131a361a3c6c68105125a07fc13e8af90c2a2d9c40e8d07107e1b04002891d098e3bc47978f9116623ec478285c7157a16342c98b231576299455687590a6a187c6d0882510de0c4c0618d1b0d1e3634082892d03fe09f457c8615107e1b046838b67000a2aec6d0882510de0c4c08985930eb2187c598891d033a2c8c2bc858d103a131c7788f2f1f220d2c7d88f05153e2dc475182cb085e19242d988d11d6e37646148f1109823b3415d87210de23c9c75580ad12ea1cac5b18e1b067609d45e889531bde1a44020842a81873dfc28f84950b120df470d8a470da6130437680c312120aa41a289a7078237bc07a8dd904421e3c05a848f02ba2402061cabd155a163455c85c716ce24741a58055018603cc2b183d30fc2092c131825b04c2096421f81350cf61e2c1ca415d91ce3ada089c15d1fba02ec089843f08a2001448e8b6703160c1c1a5805516623ec455e85b1018623040958087039603cc0d4825917850576002891d098e3bc47978f050316346c3478d8d020a24b40ff827d15f218545b3881d1a0e20fc3608fb11b42209443783131c360bd2089c0bb1a363634082827d03fe1a3c4968af90c2a01545b38b331bde37e4437800506962474341818b1de23cbc7d880c31fba346c3478d8d020a24b40ff827d15f2185441f86c106262d9c40e84c71e0a368470d82f481872d9c02a8b31157a16c42318ac3006e20545a08bfd149d00160028b31118d00161ff800480eb14d42ac400580ea2cc46128831000a02ec5b38055022620c405d8b3115ae2d3c18b87d70185044e08980bb1662171c2c680c28227044c5988c2510621b7c11c86e10e4a03fc13d8b71037613ac46080dc822722ec2b18113012e06bc0da81ab032e2944511411380ea2cc4612883101762d9c02a88bb0ac60f841e284e1052205741d385130afa14040dd849e8187144c2bc83870ab20f8429a80f30a320df203ac3ff00e9030638d8482815b27b45988a9f14ca2dc42a18c27022501d668d868f1b1a04144968b67103a341c34b861504fa02b441f86c103fe015478280c3098e01d43dd834316da37bc0ae861f1bf22f8418981851c362e8c11086d312d603c4376805516ce1eec68d881d020a341c34b8e1b17461a3c49686151bde37e45b6861f17c23bc40ff827d044202d40ca83430172111c24a8f9116623ec42058c5d08ca2a7c5b1835f1efe025c04280c111761b646418180830b2d9c061807506860574223868305cd047636b85350a0215643fa40758186131c77884951a361a3c6c68105125a2d9c40e8d070d2e185405681ff16623ec47828f2f023a065c0ca8e1b052a029458d807501a61144227843f01761b7c75b85f90dc209ec6d087770c861b4c5d784c104ca1bb47888f2712ea1bd40c28b31154a2a7c2318b7107260e3a0c2cf7f120a20e47ee84630b261e9c0ce8b6280eb2d9c061811d032e0654052815d0176030c2638f051de2346c3478d8d020a24b45b3881d1a0e1a5c30a811d1c362c6c598829500aa2ccc5d186d309821bb47978def03fe09f45b6861f044202d47888f2712ea1bd40cb8195014a1a0c24a80ad1f621b8436f827b0eee1d045568a65030a2cc43a0877716ce2b545528a791436118c5b887f5085e28d403a41859efe241441c8fdd08c6164c561819d0c5220520b1c7f704ea28ea0aec29110423164313411d9e5e030c2638ef11a361a3c6c68105125a2d9c40e8d070d2e185413e883f0d8207fc02a8b311f623c1408e80d301761b7c370827b1b420c64437831311822ab413c86d7114623445b68def1d9a187c0ae8b231fba1f54456415d96ce0b9c00c86e4823b02ec68d868f1b1a04144968b67103a341c34b8615107e1b0402a8b331bde37e45b6861f17c20c4c79780c3098e3bc424a827d1f623c142b182e716463f743ea8f7f023a2c8c7ee84e100463cbc26381ff1f623c1429e88ad08d2144c34587d6823b3a8442184c10dda256c41c890512ea3c9c78887e71c36291a061cb670186111c02a80b90ac6078456b87d7169e144c17340c395ae1f5c5a7851316ce015459880c308a6034c05d8b590dbe2dc4370827b155a1fd41be85610471030e02a811d018602ea08ecb6700aa04742b180ba823b2d9c56b87d7169e144c17340c396ce2b5c3eb8b4f0ac6030c1318815023a) (ReplayFast.packedGroup 6 0x1b7c3928a48804f0ffc013811282c7118c306402d805a31c2054c34b14c1009e5bd8b6d00822d9c0b180a91de203dc7ee881d098e12546c688671a0e0c3c49681531c362c6c3bc894703fe187c6f78b311f623c1468d827d004e194c2e98ba30b8a1b4c1108f7f098202d43768f111e4e0c4441c8905066609d45888e1b16da187c6f78da11bb20ada054c0a90352061a054c34308861a0c07b80a882c72d9c0208a49098e12546c688671a0e0c3c49681531c362c6c3bc81ff16da187c6f78fb11e0a3cbc5bd816304fa3bc457c8ba30da6088426080b50dda3c447938975067603dc7ee8839120a3dfc55340f7889e014c155855701ee0d1c23185c71432265434180f9006e2d04182875b08ca06fa0d4ca0514061b520c3c34300a22b5c15585571662282443083d111b605c40bb82d70646119c07c89810922181c274402780a6110c05c856306860144155855710c20f440b8817705ae0c8c23380f9004e26042488b87076e12340ef81cc81532b5c1558557166224741fc8b4f0fae05744eb80a901f1058e48e8b590dbe1b84471827b04f10106598804113ee2a6c53141019a0e0c3c3498af917462d9c5b6861f1bde346c40e8221177215fa014c047005203ca03bc4951efe3adc7d886d3175e09942608b1e808301041ff4063892a2cc47d88fdd154a01da020cb7b00c601045b88b3115021c7427f8a0511c9018e03184c71e0a3adc5b6861f1bde341c35c883f0d8a2d9c0ec8d1b158e24b40a980411d421b445b886130dd23bc426086ed103a363434b8df917c2294c5ca8f111e4e386c5d18eab1d7e2c4413a833306763e4424a86fb00c6131c782804116e2184c7788eb71d42341c35c8b6703b2346c563892d02a62db430f8def103a363434b8df917c2294c5ca8f111e4e2e8c7558ebf162209d419981ff1f222cc47d88da1177216143558dd9097e0c6c104406380822dc45b68b6700c6040448e815d8172111c3898ad70fae2d3c0f08513008e072a080cad7166212d437086df137e273413d82470ede2bc40e4878d14c9018e5b380630172111c389810110620f8440a81ec82032d9c03180ad8172111c3898ad7166224743eb8b4f0a2602a40e286d70fea14d43de8a66815302e45e4881504a6098c4b340639d6e2db430f8def1a0e1ae441f86c516ce076468d8ac7125a054c0208ea10da22dc430986e9103a2cc47d88f051e5e1b8436f87251b4236340ff86970d3e37e417989df14a63aac5e38ebf1622269478886f10e1225d419d80631806161470d86a280c72cc454f40579d5a3afc02b404196ce040405c8b6d1c3602b41a1804116ce040405c80ad0686131c7788d070d72076468d8ac7125a054c70d8b1b088e1c4c21087b1103a3e4475b8b6d0c3e37bc5988fb11e0a1a0456a8d8d03fe00f413e8da11772376420b826b1d5a15fc3698baf04ca03c413a8ef91e221bb47868c2106660cec0c38aa7162a081453b8ea309aa2a7427786ab0df612fc1d786911fba3e647d48b970d620c6c2498ecd00c6241c16086b515e627041078523142a2762020cf7f008202a441883e1170e0572054c4c71e0a3bc468386b916ce076468d8ac7125a054c58d87b11bb2378c5d186d309821bb475b8baf04ca3c44793831106ae12541a1881d16da187c6f78fb11b1a07fc5b1827d0d362b9c11086a30afe3f7413a8b1c80832d9c05c84470e261084020883107c220545988293088e235c4c386df080609ec0e2853d155a1d04054415d906210e41498b3111ae261c36f827b0a7a1d045148231093e18ec04481690f8a19ca020c35716ce010400e8047065a16dc0ae40ad96ce040405c84470e26058c056816316ce04045988ad713da282448e8719155a02e4223871303c22d3c0ed81a8815b02b441883e1102a07b2056cad716ce040405c84470e26108459880ad06b6025c102891d15ae02e422387130fae2d3c0f085690397078c0e542099f0e1a447cd8b96840b2d9c40a812d05fd06a602381ca82c72b5c5b381010172111c3898b3103522d9c3408b3115ae27b450481010172111c38981630e3106a60d4883107c220540f641a996ce02e42238713015a0d6c0d485d30b8e2a420f6cad7123a235c36f87d7169e09ec2898aad03971fd40e241a9806a0cb415184e107a20c8a0b1c1db065904067978b670f62341c35c81d91a362b1c4968153103a3e4475b8b6d0c3e2cc47d88f051c362c6c263842f02022db45988ad7123a16b40d4891d16da2cc42d68163123a2b5c59889ed0efa080440d84070391058e7bf8b67098e341c35c81d91a362b1c49681531c362c6c79787b1103a3adc30f8def1f623c146c681ff04fa1a5c6ec87eb17461a8c3698baf044215fc0788ebf0dda26944ad8f110396300a080cef102c63bc42638d070d722d9c0ec8d1b158e24b40a98b1b1e5e1ec440e8eb716da187c6f78b311f623c143408d8d1b4207fc13e869f0c862ee46ec8aa70da62ebc11082650afe130478882750dda3c9c199810082c73dfc24a8dd91bc62e8c3698baf04ca130478886ed1e4e256c4ba86fb120a20e47cc8fdd1f520d1c59186b10fc2124c10282c10fd62bcc35186af1d5a15fc0b141a991ae1b7c13d81a9048d072e6c68eb716da187c6f78da104122eec48041c9905a2fea0d4cb31106216843258439108a101a0cec343088e))) (q (q (ReplayFast.packedGroup 6 0x30c4ee406b80d630c2061c453139e013442e406b800a2dcc23180a302f614f432685cd04b6026c035835906ae030c01a8b090c6e085c2a48635047e02242db87f30cea19dc0b48253106610340e380d516cd01ae36e800516e60614051817b035221b42bb82170fda37c46c688671bb2060c70d8eb71a36041442c86bf190e1b4c5d783ff0a7a00145b9846305262264051864d0b9a076c1a38dd91e5e026c0bd8783092a363475b8fdf1f623c145b3827d023a00f41be8ac5016e242442e8bd1068a1ce408583c107de1ca403580f505d62f1c7518b291d563dfc625845c83531b741ff8eb71c363634433800501462dcc231864d0a7a17340ed83471bb2060c68d810510b22c6c25687ed175e087c2d8829311323cbc0bd8783092a07fc7ef8fb11e0a2d9c683811d103a0f4c48480f517a228c46d0828300ae2ca47bf845c830b0014258417f94fe2c841d940a3814630c20adc83d127209a2013c2cd004d03a61068f191e3625c436b889d11360f3400185e281cf20c40ad817f1285028e36e818516e2039c0518a81106200141ff844716e6118c2e381db16ce02e43898b370c56156413187f501d1039e75b8e1b1bde2db430f86c3107e1b140c28ea1090e2dc430986e9014600147ef8fb11e0a3cbc36e83ff026a2d9c6838da11efe07645ff8609092a24b4476815317462c6c5d78eab01cd062641880b908c6171c0ed8b370dba259c64a82631096260c40a8b87038a143c0b887f5055a1e0c3de85550ab223a435288f114fe015447f80f30cfa04c40978169063a128a0c2c185000a2dcc23180a310621b741ff896701762d9c13188150b62061e29e813b019906160518135966e235c5d486028147028c1ff40e9902a0712051cb371b1a219c683830f125a054c5b38def16da187c41f86c503fe00147c88eb71fbe3ec478280e916e23a8430986d10dd2028c7bf8495098e386c3f68189175e3aac5e38ebf0dda2c444d28f111e4e2dec1888d1b0df620742188dd91f521fac7cc86a3120a16145d840a396ce2074051844701d22dc43098eb71bde2db430f8d8d10ce20fc3628d07061e24b40a98ea10da21ba40ff8da10d262be46fc8be114a62f1c78284c70dda29e453289f113de00145b983590b8e3f7c7d88e1b1702346c0808bb910c616147888aeb1e4e0ccc19d829f1bb20b52074cb7b16ce028c0028b73084202e42e38205033a118c149853d0b62226205ecb67007a10845b983590b8e076c29e8357017a071c5b1849d0e6e2ef2073cbc7030902b675b8baf04c9028e59b8f2f1b1a219c0ff800516e62db430f8def1d6e3f7c7d88f0508c6131c2d887ed1c360ffc5bd8b671a0e09f468d881d052a0c3c110818912d63afc36986eb0dda028c75b8def16da187c1108ebf16ce207468384c7092a2cdc7978f911f623c14149853d007a10bc44c8dd915ee1a8c02b89a51e223c9c62b897504ea2bac19d86fb08623ea47cc89051efe2b9420b8da10ce1028e5b886131622218c7888f271b42315c051858515d502661b181b10389009e01e853d05122b4a002c00501ce009a002c00516fd01de1d884ca80eb2dc421781e680c702e42624005800a1b72020c8ab01d100a63fa8075095100160028b310082001434080bb0a7a00a41ff8197036606ac0d7813b14a20db451140298176009c12d85d102f600a420980bb0276018c5568a0514062392031c135141501065b88a810e3a169c50288e4800b0ffc03189870176018c7978027069602b47788d1b0d1e3634082892d03fe09f457c86151a0e2d9c41f86c1098e00145988f050082009c12d8b67102a018c79785d1069620840568ef11a361a3c6c68105125a07fc13e8af90c2a131c0028b311e0a10bc01e87b10a7a04ec0898dd90906059c0c984f51c36061c0e38a5510de0ad423f846304a629947ee809907bd01065b88ea1153e1b4402084631fba3684412826b10de01da020c5d110422d9c0bd87830082073408ec25b16ce205404d81c51116044c1e98243049211444144099943601da031c0ad1de2346c3478d8d020a24b40ff827d15f218545b3881d1a0e20fc36084c7004e17447c88eb716623ec478281a916e23a8430986d10dd213043768a9f1efe12540318343088e1eec05c8be3110204745b181e31bb209ac34c8e1b01321fd46d08b2505063aac4378c831896161405a85c280c706a45b88b31153e3dfc2638f05015a3bc475b8d1b0d1e20fc6c68105125a1b040ff827d15f2185475086d10c261ba426086ed1a0e2d9c01380051e5e256c0ef8d1b0d1e04144968af90c2a3adc03189751b423c9c4128f1110de2e620efc0bb16ce026c12d87270082072c0e6c11d03c61fd2031c47f08c6018a0e5cb6706fa044c4ae8ba10dcd06a60138005017614f41498b67085e096c2e8817b1662205409d8483030e11fc231857d154a2ab451b81350225061e5b3825b02f61c9c020842d0226078c08e411396ce205437240ad96ce009c00280ad022602ea0aec5d102f61e0c393837d048a15543fa4113923a2d3c020804d01361b7c37084c304f62acc5e88278815b2d9c013891d022605740564113923a2b5c59885ad0dbe1b8413d82470fb218ac36f86e104f620b441a8407152a2d82020c25b102a1c9c04d85d10a42273c0e28a930fea0ab43b84027993a009c0208b6711ae) (ReplayFast.packedGroup 6 0x12c40ad80050022147462e401182b600140cc8b730bce028c2998b6d0bda0e7404080e91e0a386c6ec8d8d1a3604146f18ba310ce060c0a98b1b01ea3adc5d786310da6184c5e386ed0a9e26f449c881d092a187c79784750b8e07fc7ef83ff1a0e1fac3518ead0afe02844ba833b0022028c0ad800516e60ffc444851d0bda1c5c0d88533007a11d4217829314da0c0405d85f9021a0392008cf910a262d2c0af89530d923dfc572803d085e02ec0768561114200420bcc5b1164629a20b0cd1b1b422e6a0afcd0716da187c6f78d8d1c363c145758da11201028e05184b0812f144c0cc839d0a5e02e41fb80630e26025c1db815e81ab3aac4a98c4f04e9028e0518b73000a06640ad8179039a2dc4051800503322dcc0bc815b073a17cc23a85c70dba096c04d80bb0dbe1b8406a888b03b2114c5728c890e9a2dc443e8a7902c2159450f84e511d50766002819902b60e740518b730dba096c05d88150d9e11d42e385b116461b9408e837f12e507362d8856d0dba031e12d80c681ab0d841a580d4838f254c36440f582b6001402780f50363163c2c4837081eb0aac2278053000a153c28e832102b602ec3898199073a171c47c8b450206167c3ef826304a61eca051c6dd098e3c145b880a30c2603d47788ea11d6e386c6c688671a36041449681531636294c5ca8f111e4e20fc6f78b6d0c3e1b1424386e909821bb45b980050be63cbc4ba833b02b6207449c81ff1fbe12543f68eab189e09d44a986910dfa1b3c6838dd90fd61a8c2c286ab0e02307c7c38f9b0ff62a344048fa71efe1c0a051cb7301ea00140ad80a316f503d65b681b116e600142f983ff1bde187c6c68b710dba09f40ff8e1b1a36056c40e81051a0e1a5c07a82211d423adc433892d02a62c6c5298c4f0142131c7828613107e1b1424386e9178e1bb47978975067624e47ef84951bb21fac351858515d6254c34886fd038e2db40d88b73000a17cc1ff8def0c3e36345b886dd04fa07fc70d8d1b02b620740828d070d2e03d41108ea11d6e219c49681531636294c62780a1098e3c14309883f0d8a121c3748bc70dda3cbc4ba833b092a37643f586a30b0a2bac4a986910dfa24e47ef81611efe3e147cd87fb151a3e9c3818da10f69071e60f8da10f6906c65b980050bda056c1558b73068e11d42e3819900a6013c2278995164623e44bd872106f60ddc1dd83bf082a2eb40bb809303ea073c12c85288357114460c41a98a620faa067c3ff0539031e1a381990a5e0e742d8800d006229741458527179207ec40a80cf018d062603f842f07321dec0df4185866a195a0b0cb71166e2022040c5b1068e02042178293049e30ac640833d16ed028e2978199068e16c400680310bce17b4029804f089e11b43df81bf02ca073c39d81fd03f21c842148b7d0122028a074c03d01d1039628e871303320e742978bf70b6204440b085b10eb60a44491860506be06fc0728583162505863ef81c504a6205413187b282bf073c0b2871482bb2a04449415b96ce0ffa0a5c34b014a2a2c237859082832dcc1f383dd15a2116207acdd9123503160df848102c2057a050cf050141030e197814a81431c240508f10817f3c1426386ec8143218c05089a48157008400f801916ce02e450840a3828216ec5c8406b804a282a019c32916ed00a61118a0a800b30c4367800516e600a407b8b66805301ac0148b7113561b3c0148b7100d60014019893901463a8441882bf1d6e184c70d8b73127236840058d070d7236a45ff892d0d82121c3748b670e3a11fc54085590c1617340bd84d71fbe3ec4782860904b6026c47680bb0c2a20540618b1b1e5e294c36f86e1178e22147bf84950906117403985211622114c02a8ebf017e3aac47a8dd90f3a246a019c005096100a603580a3000a00cc055893900522a6c0628831057d03160628a9b16e624e412d83b511f6298c23f85b1052614ac29380bb102903165b386cb0d8e0842014c6cf014600145b980ab127200cc035883116ce0afc49c825b01762054014860313c627bc47240c38bde17a42238c76805310bc1a385b10526217c2318c2b090600a2055c005096100ce1ff8c31000a2dcc23180a30b9a076c5b380c300d620c436e825b013602ec40a80330dba2d9c051825b000a2dcc035883101762054231813505da02ac002834716e502ae3e381690b622464251821f018900ce58187591082085c2bb8a55015619f41be874900662972075cb73026a0622062c3d30905030e00284b080d71b3c59b86dd00d62dc40ae858116ce00145b980a30c9a173412d809b00fe030c21180c5088e099c0ba816710a60efc2f781a901d5030e2638f0500d62dc43098eb71c363a846c68867107e341c187892d0d82121c3748b67103a346c34b86151636294c5e386ed000a2dcc051807f0136096c0ae86190b023dfc32681ff1fbe3ec479780f512b63aac75f8b11134a3c443848975120a056c7c2895304ea030c0c241a98a6e21e20c2c6e11911057675b806b16e2184c70d8ea11b1a219c683830f125a00145b980a31fbe20643f68b1b1d56294c75f8b110dba3c145b886131d6e386c7508d8d10ce20fc683830f125a1b0424386e9178e12545b38fb102ba3cbc22e8f7f0b15057623184230b9a031412d809b088e064c0ae885281eb386c6d0864281ab)) (q (ReplayFast.packedGroup 6 0x3c48e83f907fa280c47240c982b6025c0028099033214cc01e866d01ee003c0028099012e153c4de85330cda01a406489ed123a16b45b6880b14dd03de1a38b23047a037621782ef05d62ddc3e687e4819300140ad800f0142025c0cc80990b8e11d42a789bd0a6619b406481ab007a2ba41ce8475007a14cc2178293035229b40bc8a9706721e2a064c2eb096a02ec5bb84530e261f345f240978ae203747ee80c9098e3c1470d81ff1b1a346c082809702c22be45d18867125a185458d8ea11de21f9c7888f2716da187c6f7883f0d8a121c3698eab126203c405f8f2f12ea0cec0ad881d013202847c886cf1a0e36845dc8b9304ea254c3488f990dfe041c38086ab1bb22d2206ec0c9098e3c1470d81ff1b1a346c082809702c22be45d18867125a185458d8ea11de21f9c7888f2716da187c6f7883f0d8a121c3698eab126203c405f8f2f12ea0cec5b880dd189e09d44a9869101423e447cc86ff1d6e3684309809902b6207424a83ff1f52341c5dc85850d561c047c387f70b9e124c1858af3067e37642fd40dd814203dc0ad40c9800a025c23081990a5e056c1ce8b7101422db40078ad7123a266c25a80bb0fae325c22987130a26091c0e287210fbe2bec0018037113a094c2d6868d0bc6165443b8812812f025c1a1815b083a0264050875d016a003c56a8343088e1a0c0ad80b9000a10740cc85070a2e27b43e68a09033a0edc0968037113a12dc4e940b5800a056c1a1841d0eba0b8405c897703320e741ff89a902ca037204bcb7b000a056c00780a101322b5c22380b90e2602d451084610b8e0d6404b40b5923a04fa04cc571092a02847c88141098e3c1470d8d8d10ce346c082892d02a62c6c0ff8939001e058457c8ba31de22db430f8def0192056c6ec8af70d463ab405a8f111e4e1de436984c10dda044c797897506761bec149800503320e74217803d0a6620740538fdd0a3a317418083ff0c26053c56a87d513da0d2c5048da10fc220845a2809903ed053e6838b6d0c3e37bc70d8f051efe1b244a982751b421e3a0a0c00f000a24e4053891d07f20ff450188e4827f06641ce84610fae0d345f28263138a2f22064c0c9098e3c1470d81ff1b1a346c0828939001e058457c8ba310ce24b40a98b1b1d423bc43f38f111e4e1de44218eab12d603c405f80a116e2044c79789750676001428e861302b61d6c28a8505014e3f747c88199092a119437d83ff027e2b544f68a090152368441081f70062014c22781b9048104fe49c800f000a032424a84c71e0a386c0ff8d8d1a3604140b08af91746219c496815316363a8477887e71e223c9c3bc88431d5625ac07880bf01422dc40898f2f12ea0cec0538fdd1f222db430f8def1efe1b244a98275169a1a8c6ec8af6822710141fd868307da056c002851d0eb614140cc854f073a11941ff80dd02ee05943a7880281bb06fc0428015025a2142064c005001e24e405383f9192d02862b880a1001e2db438780c9001e2db40028199014203740ad870f0a9e04fc2e381ab0f9a0202064c0c90b6903762b880050142003c5b6870f014e03242da40a196f6003c5988b6d15fe03744fb8ab516e202840078006814302842da40dd801e1c3c5b640c9801e0d2c0ad842f000a14cc0cc8b3516da2bfc4fb80dd07fe0e7414989b30a7621a40c080c9022503a657f8ad7048e27fc0a788e4814300140ad81990a5e2db4007820713ee29cc06e85b70392003401880bb0142167c079896700aa212c0a040db829e235c20f845f0dbd02865b68aff102e1b7c370845f07ae107c3d683dc801f12c45b98005001e0d1c0bd854f1232179c2f685c7186e1cbc23283450a362aaa007c00f096100465b8899b09e1003e5b9834702b600145b980110e2e179c2f6854f01422db4007801081431ffc23b842f17da06fc050838e801f00145b9800f193a14b40ad871708ea171c4188477085e2c8c1498b2d0b62054428183d301b62b940748b0d167a1b8a06dc4a10bca024c01c8218814305dc555401196e624e45b6800f0792386c0028c111a361a3c6d08da9158e24b40a98b1b1d42210c5b885f31e5e187c6f788311fbe056c78284950142057477884c702b213043768eb70c26294c5ca8f111e4e25d419d80db001e24e446b8b710021036e7c886fb1bb2378c5d18eab189e09d44a98c1f0e0232743558d070b0a036c351415d96e22a243a988310c7e063a050c49516e624e400783c91c3600146088d1b0d1e36846d48ac7125a054c58d8ea110862dc42f988d71e5e20c47ef8f051efe05747bf849516e624e45b6800f0792386c0028c111a361a3c6d08da9158e24b40a98b1b1d42210c5b8815b0be6235c797861f1bde3f7c78280b11d6e184c52986cf178e341c30488ed17463aac05f8c4f12b602844ba80f512a62bac2c286a31bb2036a0aecef1098e1304376895b02b23adc3098a53172a3c44793897501ea254c13a8c4f1d562e8c6ec8de282b3179c2f685c70a9e28cc47c846d04062fb40f882630f6503d636480111f2103a639e8b7911c9039659b88d70021036e3048ac48147039c41884f102b205ac34387ef0bc6276c3ca848880231b7c0ae400f802205ec051800516e611d42e3815b04b6026c38b834708ee01fc3978ab3037e08fc06d800f0fe616dc0b485950cea022436c40118dba) (ReplayFast.packedGroup 6 0x96c04d80b9088e09b40914063801e2cc4031408d84ba17c2031c6dd000a015c03183470131018e02b85d1001e018c046834b1042096c56a8005033205ec2a789ed11461f342ed88b707fe31540fe810b023902662e8882104b606640bd854f11461f342ed88b7147207f408586cf023902363ea8063801e2cc4031407388c206640bd872f0f46067c046848a80c71b740ad800501322dc401e800f00ee015c2e884610a26153c3fa809b00c6096c0cc8293085e2a5c21e8b3d07de021c55083db08a601ca04cc0051c3636344338d1b020a24b40ff800f02c22be430a8b1b107e1b04189807700ae198475b86130dd21744230851302b6153c3fa809b00c63cbc0bd80bf04b6051c24a8f7f1f223c142638dd912362ebc5e386ed12b602a47788099015a3f741ff8f111a0e3c9c4ba86c912a609d46278ead164a1a8a054c91d0d9e02ec0e540778dba015c0ad8adf000a153c12d800f166a066405a89e715aa02a404d85d11536228c2ef805500ed02fe12d8acb18862cea05ac00f166202d4418800500ae0344230800f02b602fc29680c711ae096c06d80bb0dbe0f5c36e82930136210440a8c3d14aa0e042ca84eb0e92107a05fc00f016a2b8c5b840b5801e2cc4002805701a205ec2a7815b016a034c36e8ea116e202d42638ef1000a056c0cc839d00ae03440a38d8d10ce07fc24a8f7f0ba2386c7828d1b15be026405f8005001e029c7ee8b71016a131c7788ea102b606641ce8d8d10ce07fc24a8f7f00ae174470d8f051a362b7c40e81051d6e376449686130d7e21646f186e91636130406e86ed1e223c9c18880c91e5e05844ba891b120a3aac37e8c4f04ea254c7c28f9b1f522a341ff8fa71a0e1c0c38086ab0b0a368414140bf8192041475b8fdd1e5e376449688591bc6184c0b086bf16361ba41ff891b01ba13046838eab017e3c44627895b1e4e09d44ba8953120a3e1437e8f9b0cb61c0435585851b420a0a069c293085e06641ce825b0e2e052c3f08c430389034623085d10546138413940c986862f8a063c00f000d02d60078c9b000d0266326807f018d015e0078057099e003c5b68057166a235c04c8ad50192003c5b6805702b6235c04c81190ea62b5441880050b8e02ec05a83d307c2264a064c0c90aa102d63f9859481332db402b815b013202d40078b35000a153c23080d10e2e11dc29680d3166a036c00340d38fea037c1388865068e1ffc04981be81a312547bf8e1b1a361a3c0ad80991b4236a4563892d02a62c6c0078b350792131c7788f0516e23a8442184c10dda03a47c880d10b8e3f74069844f088e037479786cf1e22256c6838f270c1223b44ba8ba301a9034e06880050a9e118407487f5001e056c59a805711ae20c405d86df0e26034c2db83e104f620543bb8a850389035606a86c881a709ec50440d18132131c7828ef1001e056c59a80570792386c68d868f1b4236a4563892d02a62c6c750884309821bb45b884951efe235c0688fdd01a6113c22380dd1e5e1b3c788895b1a0e3c9c30488ed12ea2e8c06a80f481a703a4002800f02b6015c41880bb0e260f844c940d1800a153c23080e90fea0264007815b166a015c418834701ee034455880d31856011c1c340d182b6026402b800501d20d1c0078b3516da235c41886df017610e41f0827b13261f8406980d1112103de0ad8057000a153c07484610fea20c442b8047070d03a602b800f11ae2db42ec800f000d02d649c800f016a2b5402b800516da029c46b80c90aa102d60ad80b5000a2db402b8939001e029c2a784610a5a036c3fa80df8526235c217883101760f8436f881504f60fbc61e8aa1070213aa05acb6d00ae24e4002800f014e235c05a8ad50aa20326418843913da1f543e9872c816b03247c880b51e5e02642638f051de224e45b683c91c36346c3478da11b522b1c496815316363a8442184c10dda3dfc4ad8495000a2dc400780a71fba056c30f8def193a341c30488ed17463aac3f38f111e4e25d4364895304ea2d343518dd9158903767508b711d6e184c5cc40c996da015c00788d7000a029c2ec40b582b60264002893916da015c5b8800f1062153c23080b9088e1c4c20e8acf07c2261c3fa88150806071204cc057001e133c0078b3100ae0014007815b0132247405a85ad0142235c56b883116da10e405d83e10e1e1b7c0e4884b132609ec389824708a62bc4311853914de2a541d140b5801e056c002891d0ffa025a04cc0a102b62db402b800f013200145b8891d13ba114c05d871301d220c41f089928143174c2e38bca81330264223815b01721c4c02b8005001e2b5c41883e1123a0d3204cc005088e056c05c871300ae003c41885c7000e0f844c94097959a1bda02bc00f166215c4007805715aa025c00289ed1412032407b80a91042056c21784771fba36340b0871707fe1f341be809908f2261448484d88133003c56a8e1b1b1a219c68d8105125a054c58d815b0c6207fc57c8ba30da63bc42608f05098e1bb400280990a6602840cc882b0d7a0b4406e8f2f01bd015e70d8d8d10ce346c082892d02a62c6c0ad80970c6207fc002809902c22be45d186d30142032407b8ef109823c1426386ed1fba3e440cc8b6d0c3e37bc7bf80b508c21254797882b1bb2256c75b80ad15ee3c443518f2700ae25d413a81c681ef)))) (q (q (ReplayFast.packedGroup 6 0x35c2d8894480d72cdc0118c49166e01ac01186df110a1b82035c7cd000a2db44c4819900d6155c040851d0a0a02340a281fb006e098c44d87b2811b014c2a6844f0b8e0aac1dc84f301222c9a040c023000a2db40eb84b080d7008c59b8c49103a008c0028b370d9e07fc6d08b6d03ae3f7c22686131e5e01ac7c880d1103a008c0028b370d9e341c35c81ff1b4236a458b892d02a62db40eb8fdf089a3bc43098eb71312187c6f78f2f0332179c5fb854f0f9a386c1e48b1b0dd2130428280d31b1a1a4c57c8ba3015a08846278ef91e26308437989750dea2dec68d808d01b600145b6898901a2008c22681990bce2fdc2a780d30f9a17b404040db9d4216143a289530d223e6437f82d301b6176c0fd803704c6226c3d940db9b1a3bc430982290e02376430b406b9f6204d46c686dd1c36341c35c8da9162e24b40a9869315f2027c7788def1bf22db430f8d1b0d3e277c0568eb700161b1418986e90982040403580d59a0e3adc4b240d3800a008c36f86cf131220c446b80bb0f66159404c8263131e05f445b81fd03f206f40e08707025604c4222883a81a300140118b6d03ae12c2062c36b0ffd026640387890385025602981a305be1962046c81d1a36376427d403b96da05ec1c1402380462db4002803b04ae17240bd8b37162a1ef412d82851536013404c800500462db40bd8a9b04ae17243de807f0e461f240df407980fe225a020c42f00fe06fc03c88a680470ffc002803b166e008c58a820112262b9459b85ad0e1a2b744f488e512821d3433a402396e210bc020803d00762cdc046802300a6155c3db836316b6282c146885b14ca27bc4f888e4804700145b8803b166e02340ff8da11a0e1ae46d48b171bb2378c4968859103a3bc402085d71fbe3ec475186a11d6e2ca454d898b026a363434984f50b6613040118ef11b421ae46d48b17125a376442c8d8d0d26378c27a886f14a62e547978e1b16f609ac68d8eab164a0a0c6258ad900d73be43a28f1318421bcc62b4023804601aa046c13b017501065248040805b155c0298195032e2dc401e842f058a00b4484808506da1b644b081ad12ce03441318171050901067518b7100762cdc5bd81c9000a175c7ef861f04ae3ec479789c7165204d44c58a9b152a2a746c68041122608040cd870d05722bd43f888e50cd627cc522817d06920ab44af87d10552259c5b180850db1010675b8da1103a346c70d8d0703fe190c7558ebf0d421ae46d48b17125a182457c86151636210c52980f1032e3bc40568dd9011a3be47898c210de6315c3a28b491bde05ec2e4807f16c61c8c3e4403b800a095c0cc8b710a6600ec3e682c9007a153c060804080db2db412d85c902f606642a78ab30e5e023c04a8935018a22e201dc03b16e20664299803d0a9e147406087cd00830ffc05d896704c6176c5b8842f045622ca01dc06d03322dc429984750e2e153c35e82cf01a62dc400284750a661af436f803d07fe062c3e6803b03ba271c5b880bb0dc223942b28807111a296c27c88ef052e04ec152403b96e211d429986bd059e242438b81bf008206641ff80050bae00f42a787cd01aa094c01d80d1122613e439b837281ab0ffc4b382630bb6034438688e50e9a27cc3e0867c81a72db412d872f124901060cc8b710a662cdc38b84750d7a0b3c1ff818b000a1b7c4e3854f10621d4c46b80bb12ce1f342b28a5f04c6212c54a85db01a607740bb88070386296c45b8add09f2223414b81bd008223ba069c1bf01a2244c2d682010f4a19f2068cb71007a10bc09d836b010a1b9445782c302060e32067c08501c503264528c0b038901b603689e501920f8c03640c996da25a45b882c9000a22cc14b80c78dc2201c25940c19062094c5b8842f0db2021c3b5406d800a22f45b98b71138e00f44f280c100da2c2c3e68a9b0a3a1e6417d8337147a1d8a036cb710e2e10bc01e8199112a271c5b6807f031208540b68b6d0b9205ec12d823b16e216fc036805510d615cc47740c1800a06644e380cf079501b62a78287051a2fb403640bf82fa1c5c0ee8b6d0b8e21b41b8881501361cbc33e8235059e0a2414d8a548153120c2de40099096002203bcb7300ee0b3429e829308322dcc1a785b108c62a1c291885f00ba21345b18165018212aa04fcb6d1bde187c4f5409996da085411d847c812f36845a485fd1c0a381c04f8ad9101a1f6a046ceb71a362c443d581370b9501de1a7853d0b620a4c231889904dd01a63dc88ef055a272a031cb73069e055a02bcb71052631f2008c44f00a604a2007cb7115020042002c00508c200142a780a900ae174436e825f00ee05ec26b89d104b6056c3fa878306fa02fc0028199000a015c031808d001e2cd40ad86dd00ee05ec2a785d109ae1fd41be891d01322dc4296863901522744156880f0176025c0348b8503a2129205fc0bb016b026c4c98c1d170a0f0404383a1016a126a054c00508c21b7402b85d102f601dc3c180050a9e1fd426b815b06fa02a40ad80050a9e01dc3fa805702f6174426b837d13a20e8405d8b84815302a402b825b00ee1744002815b0176026c4c98c1d027a1f841e08087016b10cc39a40a9801e001459a80a7123a025a04cc9dd08a602ec5c2408d82b6015c0ba80050a2a001400785eb02b6015c2a785d1011a018c03b88eb099e) (q (ReplayFast.packedGroup 6 0x217c1c780050176044e23185c707360e7c1cb850f12ba04b424140d995022cdc06c80530ab22dcc418810b8b8e0e1a06ccb37150215645b984630216001459b89c7150229942ac8b7308c616c441887f5001a171c5de838711ae04240268047086a149c0e2894d100e253c06c83d3034a1cbc12586788217042c0bd85c9123201fc10a825b0c16135c271837d08ca2972085c005166e2dcc4e38a8114ca15644188b6d0b8e04241c388d7086a01544a688071296253c47781a50b4619e2084c4630fea171c6158047070d012623185b1061a0122083c26301a5040e75b86e91776210a080c83f0d8103f67ef86b281ef3f7c35b40f59fbe0d72079c9fb05b9025e4e4809681d313dc0aa40e785b20af2071c831063d03862f7844a81bf212c17440158a5e136a009c0130029036e2f381a881af039c5b540d392ce2dba068c30f0d2d01be5b9806f16020342037c29318be0344069853d0ba6120c61e806f0709034e5b983550a7a1a2a068c9b50119033e1a08574817b14f401a829310e611fc2338c5f06a230ea04cc12f0262152a04bc98d0a42114c500408d8526317c29e8a2b081d01ce2e4846311d6288417182e109c201ca03dc12d008e03ca00bc5ef17d2118c5b8853d007a108c21080b90b620a4c38f801714da0b0c1f9808518ee0e44045810f027101e62318b710a7a10842d88293002e19144b98ac1002901c62ab887080d32db458580fc802f2dc414985b118ba14f400b40518212237a024ca0b036a0332017c423083a02e403f864d061a118c2d880410dca157c5c18b7714a2136c017810d049e2f0a020c16703e6138c61c81be807f0a2c397402d8a5e1074055837d0222005438a40178c8a2132005c03f00162794632400b8d9e002c00b8b71000a00fc016402384da155c07081710fb9005e36e800b000a008c00b82c704ae02e42248033044601042f485ef00a6155c15580a10e260c840e28325064e05c43b084ed09a10106002800b04ae008c028836503ba1c344724017800a002c00b8b71166e00fc53c870d14ca27c44724017966e001412b80230082005c02480710bde17a42e4817b0172096c210803d005200d401d87231316269c305883b081609b45b1840d01ae01a2038c005007e002c3868a7914ca27c447240498082001412b8c7b004500a603d877f0f25005e01480410046001412b8b37009217bc2f4898b006a01fc39180ab04b602e40bd85c91076182c0ca826d002e01e42068069835a2c62014c03f166e00f40058ae50046108401a800504ae010420b80b915fa096c03f872314f205ec5338937138e00a2024c023000a095c63d8041804601040248005007e002c016404988163172020c00500162db41fa84b0805b1c3447289f101a100a61e7806880170ffc00589f113de2392005c03f0046002c0558029007e2cdc002825700e200b2014c02916e20342014c557058e00cc014400b8dba0ffc68d868f03fe00fc59b8da11b522c5c496800504ae002c12d8023103a386c0bd85c91d6e0d3c7788fb11a0e182414a8af90c2a2c6c0208b711d42037453c861310861304024803f000a095c011800b00822dc4055825b017205ec2e4834f0bae025c23f842300c624643c185ef07f6087c116819302de25745ba81c5025e04c4046409794f22cdc53240499be212f47558c4f1df23c4c3798a6508fe27b47ef8dd9026a363404b842300c624643c186ad0bde0fec0698e05049a086c5ba4041800a00fc12b802300162cdc05580b9006a033c4c5807f0e46096c0bd85c9008220ea005cb7b07fe346c34781ff007e36846d48b17125a054c0058def16da187c3628d070c122be404f8313000a175c77882571f62008c70d81351746363405686d30202130477c8f130de601246d08b371426283c04c8ef1015a3c4c6c68d07103a346c7ef8eb703fe184c06a86ad01b60d3c20e85230112183c12980bc81b73a846ec80d281332dc404c8076809303445b884230091034e30b84c7075d012602485ef00ed034659b8a7914c9033e011847f000a095c1a7841d0c9a284c50785b10a4614f43ff838f0526022444c8b431532158430740998bde17a45b8834f083a284c5078523161a0122046c3d90835020623d82a6808305ec2e4819500822992024cb71069e317429e87ff07aa0b344268b63009100fe011803f000a17cc12b407386ce01ca01fc03f02ea008a036c19904b6198a01fc023000a00fc2f98256807f00145b68b37007e01b45b98b01122d01b601f800500462db419589f516e229e45b8841d15ca244c4cd818f0f0a2c1c20b83ce807f2db40028023007e0b6c3828988807f001459b8b6d00da089c01f8895138e2a6c474406d80da2db4002898900460d3c20e875c80db01b45b88b6d000a262423a8023069e02e42a7841d166e020445886e10dbe02640ee89f30c561f3438a817d1152033c372408180da2dc45b68005131211d4011834f0172153c20e82630332176c2ee86e10dbe1b3c04c86e503ba27cc38a817d019d01b60118b6d000a1ff44c4403f87fe00fa035c38b16d9008e59b802300da01ac0118b37189101b636f88850dc101ae0cc806b04b62cdc011800502f60f8c61b854f0f9a16fc4528055138e113412b85c908ea269c26b883b00d20f6c0f2808f079e249c1a5806d0e8e2392036c06d046a) (ReplayFast.packedGroup 6 0x171c50c844f05560ee40488482805f155c0b1844f0e26120a008c00b16e616c4008852f005e002c006801103322dcc186852f00622cdc06d8005138e36344338d1b020a24b440e81ff1de2386c0b08af90c2a2c6c1ff80131e5e00b42178ba10852095406e834b017600fc0fd8047044a050a01fcb730a5e2cdc37c854f0b62346c0ff8f7f019a08a4565803f02f6182c047830309be04f42f0403f9f2212544338105125a2be430a810116360c4c08184c10dde256c37d86131bde2e8c1108c4f1df22e244ba8a711f5203dc16080f50b9e1fdc7c289550d5a368406a402f96e2317402b8293059e164406281be805b066429783ff002e00dc0fd8047113608940694017801614bc2d88bf90175004e37c852f03320c342d885f3005a203a008cb7300b200447978ef1001a36344338d1b020a24b40ff8b3702c22be430a81011c362c6c189810309823ec400584951f223dfc3f680ad002e10bc7508eab0025005e59b80050022002c778800d1c3636340b081ff1a36041457c8867125a185458d81010626040c2608f7f1f2212547d88f2f0d9e005c020834b138e00bc5c18b7711fa252c478402f96e601fc005864d166e16c401780b70d4e00fc145811880b32dc42178005068e1f841c78113017501065b9807f0c9a096c36789c7086a02ec40a802f861a16c402086e4802f2db46f78ba30c3e08840568013989e3be4611401196e600340058017166e002c1ff801116e6018c2f7802e802302e420e8b730016004c45480110f7a0162009c97d16da00340058b73061a02e420e88a1069e16c400280610f7a155402c8003113e2ddc01b88b5002623f402187a101120a5c149828b0f0e19cc3338b630a6a2272030c97d0dc200340058b73061a02e420e88a1069e2cdc00285b101c20044001889f16ee00dc45a801311fa022401c8043052e0a2c333866516c629f4158864f0bee14d45d282fd0acd005e5b8801700ed016659b85b117f20052021c6051192043c2fc403996ee02e420e83390bf202f2008c34f083a16c405a400d801a133c006800500221d5401c402b8dbe09ea008c00d106210e403e826300b205ec002800d12522cd4005874100222dc4149842f106214f4556802b001a00445b88aad02f600144948b350e820a4c2318bef13fa174c26883a518e900ae254804309c200ac064806f011a17242cc80de80b300340028929166a002c03e8741106200445b8829316da2124231853d155a14ac08580470a4d010e0068aad166a00445b8800b0a7a05ec00289290e8220c405d8293085e1284254808300860134023806f06d60232021c52103d621ec2414011801a2b8c008403992522cd436f80928023018456f8039001a018441883e10176004201cc00d10620f84006803900c2014c02c80a708c2204424c807100860254052407196da001458080710b0e01f44fe40a783460684052405996da00340028b0100720164053807d13f902d63fa882680b300140068b35007201841598b6d084e265c02c40a98dbe024e003884680c300340308039166a001449489c701761b3c21a800b08c201f43a0852f00da2fe2030cb6d001a00140308b0113fa01f646b86df04f501860068b35000a0184213899716da016659a800903920162030c0610072003408a88e5000a24a45b689c701761b3c21a8461023a153c006883101a6212c1318b3503921b7c3708005138e09ec0658059080223dc0be802b18ce02a2030c1990071016636f86e1166a09ec06588d5152a0b9201cc00d166a1cc45028a8109fe2392006c6dd1062003413180d2801b003401c80bb002100365b983471062003413180d2801b003405d807a801b03645b9803900a6154c2d8800d16e616c406c803900a6001402c80d9017606840d18039121e0184157405980b21a12006c1e9001a071202cc44f0756047a01ccb73068e2dcc00580d908d616c4049803901ca02d201ccb71085e14b41498769071e1ffc42f827f10ea14341cc851b008e00e403e886b00b207ba049c005138e02d45b9800b01b216c425c80e716e210bc1498a2b0125039e07280b4812716c43b4809308d616c4217852d05260e3c3ff839910ea1e641a08a6a81bf021c61a8384807f2dcc2d88919007e28aa05acb73068e2dcc06f80d908d616c418180bb0a9e269c2e4817b0f06096c30584e309ae0df42f680b481bf2dcc1a38b6d01762cdc5b98005138e037c0f2808702122dc454086cf023a1c2c12a892711ca039c14b86670b460f3c3af894f0245039e5b9801f003216c429340df81b2037c217870b16e22a0409482970522199c47e80e716ee0712094c00501762dcc2d881131191048e4a68678823b04ac04380ec821310bc29140e78a9e2dcc23587f481bf20c45b980d90a9e042206cc6dd16e603644d58b71085e037c1a3885e81bf2dcc1a380df16da2dcc06c89ab16e210bc59b800b000a0e3c56f80e6820f02ec083812681cf2dc4149842f0b62225454d89c711e22f4c47d852b10ea15cc61940df801603645b98005068e26ac5b88293085e2cdc2d88523071e1ffc04480df076614d407340df966e20c444a8a9b138e037c4f086a511e205fc0b488ff0ce5039e073887500720ca416140e796e20a4c23f847308e2039c488411988c6120c207860b0a6a156206ccb73068e03645b88b73085e))) (q (q (ReplayFast.packedGroup 6 0x2a04051400f96da235c36f8b3f0c9a17cc01d87150cd9001e00386dc801b04ac59b89130d9e2d7c56e8b71134214f401e80ed00ce257418a82f8801320c400b4007800e006459b80050006244c4e386cf0029001e59b80050006244c0038b7311960ff450188e4800f30c4002800312262d3c003825b02f6172400485570102240c15080f9008a2d8c0574009800a000c00389c712262d3c05d8008800f003c5b88003000a244c5a7844d0176108c006855701c2004412c801f0036007401b8b770662001c184803e803f02ec017800c8023155c070844900a6108c5b68c8b02420274096812f0262008c2e985b9088a07544cf85370fe608745ef400d800a000c30e800f16e2184c68d868f001a3634082892d02a6040475086d1103a1b3c68380d1013e210c75b8a53178e37bc6fc8b6d0c3e07fc36f8b370dc2368434f89df1d563afc62789a50dde258c0058f911f62386c75b8ea10c3e12540ff8f7f1772161477d8b8906221bec07e82c101ea1ac47d48a711766376435d400f8176003c019802e801f346c347800d1b1a04144968153001637646f1809f0c6237bc6fc8b6d0c3e207400280030d9e341c34d89df0da6244c59b80bb0dbe2d3c24a8f911f6218747bf8eb7175e008400580050006244c29e8b4f001e011c2418a6c801f003400586cf003e002c00280030d9e244c05d853d169e00942aa80110b62003a012c0e10022120c536401f803e098403c40219e5e2d7c56e8ea30dc23aac4b18ebf01e200844d286ef12b6386c37d86a301fa0b0407a86b11f5229c44ba8b8906ea0094013c5b1030d008670d87aa803f002c0138421006a108c0028003122602ec367803d169e0084096800f0b520264070800b08460014001891301761b3c5a7800f0b52007a010c121024e03b41fb805b16c60bda00fc00b0906108401e853d00060a140b881c50042094c2b0862f003e21e2010c03d0a7a120c0e28277051e21cc044814d036e2e7a00fc99f03090046210842316ee303c19e833905e2093c316400d9062003402985570215003e29e8b0e801b003400289c70006244c5a780bb0011003600289c70006244c59b80bb0c9620c40058b4f16da005c0068b710a7a003c0068b71166e2db400180050dbe1b844b180ea801f16b456e89a1133a1dcc007803d1062000c0d781c901a605344258998801f003c023867d02d21e5c13b85591415003e29e81bb0f221332006cb3700162a042ac800d008e0122006c003166e00144e38b3915021564005842310622db400b86df0dc2258c48980bb0d9e2d3c0068011001e0fc41fd83e501f6169421d83e9035e06cc32e400f824204cc33480d7001d004600180051062041c099866901ae003a006cb37002e003400883f107f603ec08b85a5081a10ec0d783e8801b14f459b8107117604b407f82850376003200bc2630c55004629e8285037604840b8827706f100360b88b468013096c3938815038a05cc3fa82ad07521ef45008b3280070024002854508c6000c36e4007838a012c061400380062b7c00b400396f600245b68003000a24a42da80068007003400b800b16e600ac297804f000616c4010801f02220daa001cb730016003400b802b0f0229240cc85530a5e0014367800916da2c2c029869d01b60e742d8837d0dc21b7c05d893b00060064008802d033214bc59b86cf00320044214808708aa1b9c493880701d207740b4852508ae073c250808b133e0dbc08d80b2805b0494016808b06a60da42424003801200145b68b0b001a07143908003006e22740748927103e01ec60281d2805b24ec05d8b6d161604840928263013a256430882970eca031a015c0091861007e1488050802f00240028b37002e24a43aa80a8802f0024002828100aa00ac2a7819907fe228c5b98005001200342978199112a271c54d88f1002e00142a78009050201540cc8b6d16161a744e3889515361a943ab802d0d9a007c21a401796e201d42178019002d00ae0048c30803f1b8440340098dba002423f846316e62ab4004846316e62cc40028929138e11fc21a884916da05ec12d863b0ba62fbc2688285009a119c042823300ca0e6c24d4011803e2faa004c009000a0044005802b00620ffa015c0110d9e00aa018c047025a07ec49489c7017610d450680ed010a00c401c8929160231cc5018a0511c900e65b6825b099900c659a803116c6317c00089ae8057001449489c7017610d40058929166a1b84015874111822fe200ac01f004202ac1ed4009800a271c0088929086a00b400880090f7a1b8436f805680130ffc00a8047025a07ec01b8b77000a004449489c7166a02ec00585b1086a28340778085001200140088929138e2cd405d8435002a00dc09680ef010a022441b8b77019e07ec00585b1069e038401c8043052e0a2c37086df12fa2d8c13d866714b622dc29a8a07138500264dc86e1005600c445185db116e2db4131826102fa08bc0048041132e268c3b7806a808325745b8810d0a7a010202bc27b04f101062fc8a6c80632d8c0d681a71551005636780050016004401887bd1252271c59a80bb0b6210d45fc8014806324a44e380bb061a10d43fa86e50d9d004600886cf16e60104008855700622dca020cb7706620cbc029844f055602ec0968a0d0242093c1288261007f11143f4403182c6) (ReplayFast.packedGroup 4 0x240028b6d1616000c2a28007122602e429787810502271c44a8055174e17cc33683f700d20642004c00b001e004400380090a5e066436b8003000a244c5a7800b0a9e191c30584e106fa269c05d80148023001c036817b04b6153c001800512262d3c59b86cf16be2b7436f80bb0dc22dc44d08b3f007a182c2e480290905003e0048007001601b40bd825b0a9e000c0028913169e2cdc05c800f0be601ca007cb731196245c56b85d509ce295c0798b3d055a025a005c0110016003c00280030d9e2cdc004800716be2db43238b71007a1b7c370896312262b744d08b4f0a9e066429780bb03ba004c12980c10ac2197c44d87af0a3a0e640fe828f00ba017c56085c10b35004e00b85db004d0046007800500061b3c59b800916be2db43238b710dbe1b844b1891315ba26845a780bb11ca0004008400d801a1572008c0070e2e14bc0cc86d7000a000c05081db06fa03b4008852f033205940bb871b0416004c1c44011837e0dc402e801080270ea4389400f800600145b686470012001c0058913169e1b3c0094009800e001400189c70016244c5a7800f13ba2dc459b86df0dc22cfc36780bb0a9e00240cc85db004d00561d48b84802316c420a400f8006001448980070a5e003c003852f0006153c0028913169e191c0a4897d16e2)) (q (ReplayFast.packedGroup 3 0x2459b8007000a000c489889515362d7c56e80bb012e2dc44d0853d0022001c001800d166e00145af8b710e2e002449d80bb0016096c2a2846b1062003c0008749017e263a000c00504b6151447280010e5e026c5f94011833200f436b821316ba15cc5bb8c91152d0036003800b000a00242a28781050201543dd400b800e000c0048b6d0016003c29781990dae2cdc002891316be2b7405d8b71134200f4006800b000a000c003800916da003c3678b3716be2dc44898add134202ec297819916ba04ec0f3400f800a2c2c48980b1046e2d7414088e5138e225456e818d0f9e27e43fc8ba7127a24fc07181d28017) (ReplayFast.packedGroup 0 0x16d6000c0008b6880072d9c1ff400196de1b74006800b04b6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800080084000004440008000000000000a000a000000410200080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800080084000004440008000000000000a000a000000410200080000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800080084000004440008000000000000a000a000000410200080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 45, 52, 58, 85, 87, 101, 103, 155, 170, 174, 178, 202, 207, 219, 235] 0x800080084000004440008000000000000a000a000000410200080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j3.mp hpred)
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 77 ≠ false
    have hv : Q7.OrbitH7.ext p d 77 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j14.mp hpred)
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 89 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 101 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1) :=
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
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
