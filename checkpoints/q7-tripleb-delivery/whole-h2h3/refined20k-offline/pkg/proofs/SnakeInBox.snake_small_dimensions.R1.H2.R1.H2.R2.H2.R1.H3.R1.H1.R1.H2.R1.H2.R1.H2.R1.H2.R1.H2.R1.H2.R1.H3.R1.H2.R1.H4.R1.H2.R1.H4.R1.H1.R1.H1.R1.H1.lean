import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x153876)) (leaf 0x2023045c8b1)) (.fork (leaf 0x10aa13) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1d639c71863)) (.fork (leaf 0x17627c4d893) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1a233448851)) (.fork (leaf 0xee1cc33837) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1822c456891) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1a23346284d)) (.fork (leaf 0x10616d) (leaf 0x11b806))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1d638c6586b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x13e2444788b) (leaf 0x12b826))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x2023e460881)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1a232463889)) (.fork (leaf 0xf21a433829) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x14227c4c821) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1b235462855)) (.fork (leaf 0x2022043f861) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1ea2f45a835) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1de33c6584f)) (.fork (leaf 0xf61dc39833) (leaf 0xc758730c))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1622bc5382f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1a626c49883) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 58 0 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x188f0a2ac)) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1be27c4d88f) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e635c69893)) (.fork (leaf 0xfe1ec3986b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1de1bc3382f) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1ba36c6585b)) (.fork (leaf 0x14224447889) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x610a212422843084)) (.fork (leaf 0x1722dc4c839) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1d636c668cb)) (.fork (leaf 0x1d61ec3786b) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1e23a472869)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x19226444809) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xcf597242))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1f63d479873)) (.fork (leaf 0x1622bc568a9) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1be35c4f85f)) (.fork (leaf 0x16e27c4b893) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xee19c1b827)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 61 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 30] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x15587a)) (leaf 0x1c632c61883)) (.fork (leaf 0xe619c31823) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1d2394718c5)) (.fork (leaf 0x10f19b) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1b635469893)) (.fork (leaf 0x1021e43b839) (leaf 0x12581a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ba3346284d)) (.fork (leaf 0xde1ac3382f) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1722a453889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b235c64859)) (.fork (leaf 0x19e2bc4788b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x4f01e)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d61bc3686b) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1d239c728a9)) (.fork (leaf 0x1c629451883) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x18622c41803) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1be33c4784f)) (.fork (leaf 0xe618c29833) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1de33c5786f)) (.fork (leaf 0x1de2bc4782f) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1aa2d44c895) (leaf 0x130830))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xba16c0e81b)) (.fork (leaf 0x1822f45d8ad) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x2b7)) (leaf 0x1ae33c638c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1ee3a473867)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ea35469855)) (.fork (leaf 0x1021f43a86d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1be3446784f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1e23bc758cf)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1f636c6585b)) (.fork (leaf 0x1a22c448889) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x18620c21803)) (.fork (leaf 0x17e2f45d89b) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d633c6584b)) (.fork (leaf 0xe21b43584d) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1f63bc758e3)) (.fork (leaf 0x15e2a4538a3) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x15a2444688b) (leaf 0x12a824))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x17e2dc53837) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1a233c64851)) (.fork (leaf 0xf21d42a835) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x104147) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1822c457891) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1b22644b889) (leaf 0x106605262))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1fe2fc5d8af) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(start h 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 95 [93, 87, 127] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x154878)) (leaf 0x1a631461883)) (.fork (leaf 0xe61ac33863) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1b62ec4d893) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ae35469893)) (.fork (leaf 0x104177) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1e22c456831) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1da3446688d)) (.fork (leaf 0xe21bc3384f) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c23646b8c9)) (.fork (leaf 0x19e27c4888f) (leaf 0xf15db256))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x85)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1d232462889)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1822844f821) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea3746a855)) (.fork (leaf 0x20220438841) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1de33c6384f)) (.fork (leaf 0x1e61dc39853) (leaf 0x120890))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x17e2bc5382f) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ba3546685d)) (.fork (leaf 0x1aa2644a893) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xea1541a815)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 59 0 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x18c7112ae)) (leaf 0x1ae324638c3)) (.fork (leaf 0xee19c23827) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ba35469895)) (.fork (leaf 0x1f61ec3985b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1e62ec59893) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1a233c6388f)) (.fork (leaf 0x1021c43786d) (leaf 0x11e88c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1da394668ad)) (.fork (leaf 0x1da2f4568a5) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1be36c4d85b)) (.fork (leaf 0x16224446889) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1d633c658c3)) (.fork (leaf 0x1d61ac3182b) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1d239464869)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x13623c45883) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1a233c66891)) (.fork (leaf 0xfa1d439855) (leaf 0xd159b244))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1622bc56831) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1d639c728e3)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1622bc1882f)) (.fork (leaf 0x17e2ec5b8af) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 62 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 95 [93, 91, 87] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x185703604)) (leaf 0x1ca354628c3)) (.fork (leaf 0xd219c31827) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x14227c4d81f) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ea3945a875)) (.fork (leaf 0x1e62d4598a3) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xde1ac2782f) (leaf 0x11d80a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1d22a452889) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x1b235464859)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x6a054)) (.fork (leaf 0x1822e45b839) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x19e3346588b)) (.fork (leaf 0x1d61b43584b) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f23a4738c9)) (.fork (leaf 0x15a2a4528a3) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x13224444809) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x17e2e45b897) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xcd593242))) (.fork (.fork (leaf 0x105145) (leaf 0x2023c4748b1)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1ae2644b893) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x7a0d416825)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(prev h 60 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x2bf)) (leaf 0x1ce35c678c7)) (.fork (leaf 0xe21a433849) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1de39c53867)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ba3646a895)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12789e))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x2023e47b8f5)) (.fork (leaf 0x17a2d452895) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x19e32c6388f)) (.fork (leaf 0xea1cc31853) (leaf 0x11f88e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1e23bc678af)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1c23746d8d5)) (.fork (leaf 0x16625449883) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x19222424809)) (.fork (leaf 0x1f62f45d89b) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1da374668cb)) (.fork (leaf 0xda1ac2682d) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x19a2b44888d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x2023fc60881)) (.fork (leaf 0x16e29c4b837) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e2344668c9)) (.fork (leaf 0xf21dc39867) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1e22c457831) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e6394718a3)) (.fork (leaf 0x1722844c889) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xba16c2684b)) (.fork (leaf 0x17e2dc5789f) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(start h 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 95 [91, 87, 79] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17def42a6)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1021842f859) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1e639c718a3)) (.fork (leaf 0x17627c4d88b) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ae354698c3)) (.fork (leaf 0xfe1dc33837) (leaf 0x124898))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1e22c456891) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ba3446688d)) (.fork (leaf 0xe21bc3584f) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x16e2bc53827) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b235c6a899)) (.fork (leaf 0x19e2444788b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x20238460881)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1d232463889)) (.fork (leaf 0x1d21a433849) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1c22844f891) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1b23544a855)) (.fork (leaf 0x2022043c841) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x2023e46c8b9)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1be33c6384f)) (.fork (leaf 0x1e61dc39863) (leaf 0xc8589310))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1622bc4782f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1c23746a8cd)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x7a0d40e815)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 58 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1578fe)) (leaf 0x1ca33462845)) (.fork (leaf 0xee1bc33827) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x720d419815) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1be27c4d81f) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xfe1ec3585b) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1e62dc598a3) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1a233c6584f)) (.fork (leaf 0x10416f) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1da2c45688d) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1a224447889) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x640a813024043084)) (.fork (leaf 0x1822e45a8a9) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1d63346588b)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1f23a4728a9)) (.fork (leaf 0x16a2b4548a5) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ee3646b897)) (.fork (leaf 0x11e23445883) (leaf 0x1298a2))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1ee2e45b837) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1c2344678cd)) (.fork (leaf 0xf21d439855) (leaf 0x122894))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1622bc56891) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x202384688a1)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xde1ac1782b)) (.fork (leaf 0x1822fc5d89f) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x184f022aa)) (leaf 0x1aa334628c3)) (.fork (leaf 0xe61ac31843) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x14227c4d88f) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1e635469893)) (.fork (leaf 0x1021e43a839) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1762d459893) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ba3344684d)) (.fork (leaf 0xfe1bc3584f) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1622a452889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1f23646b859)) (.fork (leaf 0x19e27c4780f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x104159) (leaf 0x5702e)) (.fork (leaf 0x1822e45b8a9) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b633c668cb)) (.fork (leaf 0x1d61b435863) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1c62cc51883) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x18624c41803) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1722dc59837) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1e61cc31833) (leaf 0x121812))) (.fork (.fork (leaf 0x102145) (leaf 0x2023c4778d1)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1be36c6b89f)) (.fork (leaf 0x13e2644b893) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 60 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(filled h 22 (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 91 [92, 89, 27] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x2bb)) (leaf 0x1ce35c638c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1d239c53867)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1021fc3b85f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1722d452835) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1de3446784f)) (.fork (leaf 0xee1d439833) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1e23bc738cf)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1f636c4d85b)) (.fork (leaf 0x12e25449883) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x1322240c809)) (.fork (leaf 0x17a2ec5989b) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1d636c6588b)) (.fork (leaf 0xfa1b43584d) (leaf 0xb4561234))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x19a2b44688b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17e2dc4b837) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1a233c48851)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x123896))) (.fork (.fork (leaf 0xb212423809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1e22c457891) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1d6394718a3)) (.fork (leaf 0x1722644a889) (leaf 0x107607262))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xba15426845)) (.fork (leaf 0x1fe2fc5d89f) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(start h 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 93 [94, 89, 77] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 95 [93, 79, 127] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1816fb2a8)) (leaf 0x1c631c61883)) (.fork (leaf 0xd619c31823) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1b6354698c3)) (.fork (leaf 0x10c177) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16e2d4598a3) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1a23344684d)) (.fork (leaf 0xfe1bc35867) (leaf 0xba56d236))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x15229c52889) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1c23646b859)) (.fork (leaf 0x15e27c4788b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x87)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1d234464889)) (.fork (leaf 0x10a169) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1f23a4738e5)) (.fork (leaf 0x14e29451883) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x12622c41803) (leaf 0x128820))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1de37c6788f)) (.fork (leaf 0xf61cc29833) (leaf 0xca58d240))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1de39c6786f)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x16a25449815) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x13e25c0f817)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 59 6 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(bitC h 51 0 4 (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x2b3)) (leaf 0x1ce33c648c7)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1aa34c62895)) (.fork (leaf 0x102a03) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1de37c688cf)) (.fork (leaf 0x1021c436869) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1da2f45688d) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1f636c6985b)) (.fork (leaf 0x16228448889) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x12620c09803)) (.fork (leaf 0x1f22e45a899) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b633c6588b)) (.fork (leaf 0x1d61ac2582b) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1de3b47586b)) (.fork (leaf 0x1ca2b452825) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ee35c698c7)) (.fork (leaf 0x19626c45883) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17e2dc53897) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c2344678c9)) (.fork (leaf 0xea1cc2a835) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1e638c69873)) (.fork (leaf 0x1e22c4578a9) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ce394718c3)) (.fork (leaf 0x1422644b889) (leaf 0x105e04262))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xea1cc1a833)) (.fork (leaf 0x1fe2fc5d8b7) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(start h 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 95 [93, 91, 127] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1568fc)) (leaf 0x1aa334648c5)) (.fork (leaf 0xde1a433827) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13e26c4b88f) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b635c69853)) (.fork (leaf 0xfa1ec3985b) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1762dc598a3) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfe1bc3382f) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1d22c454889) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1be3746d85b)) (.fork (leaf 0x11218f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x79072)) (.fork (leaf 0x1722dc54839) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b6334658c3)) (.fork (leaf 0xde1ac3182b) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x19224444809) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1f63cc758bb)) (.fork (leaf 0x17e2e45b837) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xce595242))) (.fork (.fork (leaf 0x109145) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1be35c6785f)) (.fork (leaf 0x1ae27c4c897) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x7e0dc17827)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ce35c63847)) (.fork (leaf 0x1d21c434867) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1822844f899) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x2022043f879) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x17a2d452835) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1be33c6584f)) (.fork (leaf 0x1e61d439833) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1622bc5388f) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x13625c49883) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xba1340e80d)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ba344668c5)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xb6565234))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1f63ac718cb)) (.fork (leaf 0x16e2bc538a3) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x2023f460881)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1c234466891)) (.fork (leaf 0xfe1dc39867) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1e22c4568a9) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1d639c718c3)) (.fork (leaf 0x1b22e44c889) (leaf 0x10960b264))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xf61ac2d84b)) (.fork (leaf 0x2023045f8b1) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 96 [95, 88, 128] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1538f6)) (leaf 0x202304588a1)) (.fork (leaf 0x10c15f) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1e639c718c3)) (.fork (leaf 0x1b627c4d893) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1ee1dc39867) (leaf 0x124818))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1822c456831) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1da374688cd)) (.fork (leaf 0xe21bc35867) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x15e2444788b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x2023c460881)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1b232463889)) (.fork (leaf 0x1d21e434867) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1822844f891) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ea3646a895)) (.fork (leaf 0x2022043c871) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x2023e4748b9)) (.fork (leaf 0x16a2944a835) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x19e32c4784f)) (.fork (leaf 0xee1cc31853) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1de2c45788f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1a62cc49883) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xde13c1780f)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 58 1 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x15787e)) (leaf 0x1ca354668c5)) (.fork (leaf 0xee1bc33847) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x720d419825) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x13e26c4781f) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e635c69853)) (.fork (leaf 0xfe1ec3985b) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1762dc59833) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1622b45288d) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1f63746d85b)) (.fork (leaf 0x16224447889) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x2402803004003004)) (.fork (leaf 0x1f22e45b839) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1b63346588b)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b235c63897)) (.fork (leaf 0x1922a444809) (leaf 0x129822))) (.fork (.fork (leaf 0xe615429813) (leaf 0x110a1f)) (.fork (leaf 0x1722dc53837) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1a233c668c9)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x122814))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1822c4578ad) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x2023846e8d9)) (.fork (leaf 0x1ae27c4b893) (leaf 0x103e00260))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x620bc1682b)) (.fork (leaf 0x1822fc5d8af) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 95 [96, 93, 87] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1558fa)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1c61cc33863) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1d2394718a5)) (.fork (leaf 0x14227c4d897) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1e6354698c3)) (.fork (leaf 0x1021e43a869) (leaf 0x12589a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1762d4598a3) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1da3746684d)) (.fork (leaf 0x1de1bc35867) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1d22a453889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f23646b899)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x5602c)) (.fork (leaf 0x1722dc5a839) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x19e334658c3)) (.fork (leaf 0xda1ac3182b) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1d239c72869)) (.fork (leaf 0x1c629c51883) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x14624c41803) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1722dc598a7) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1de33c4784f)) (.fork (leaf 0x1e61cc31853) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x2023c4778e9)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1308b0))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xbe16c0f81b)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 60 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x2b9)) (leaf 0x1ce33c638c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1d239c638a7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1aa34c4a855)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1ee39c5b877)) (.fork (leaf 0x17a2e45a835) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1de3446788f)) (.fork (leaf 0xf61dc3a873) (leaf 0xc4581300))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1e23bc758af)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1b632c4d85b)) (.fork (leaf 0x340580a012223846010) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x12222408809)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1d636c658c3)) (.fork (leaf 0xe21b43582d) (leaf 0x11a804))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1de3ac718cb)) (.fork (leaf 0x16e2a4538a3) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x19a2444688b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1c234467891)) (.fork (leaf 0xfa1d42a835) (leaf 0x123816))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1822c457831) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1d6394718c3)) (.fork (leaf 0x1422644a889) (leaf 0x106e06262))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x20230440841)) (.fork (leaf 0x17e2ec5783f) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(start h 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 95 [93, 87, 31] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1548f8)) (leaf 0x19631c61883)) (.fork (leaf 0xd619c31843) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e63ac71863)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1ae35469853)) (.fork (leaf 0x106a0b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1da3446684d)) (.fork (leaf 0xe21bc3382f) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1111a7) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c23646b899)) (.fork (leaf 0x19e2bc4888f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x7)) (.fork (leaf 0x1822e45b8b5) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1b234464889)) (.fork (leaf 0x102169) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1c22844f821) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ba3544a855)) (.fork (leaf 0x20220430841) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1fa3ec758db)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x19e31c4784f)) (.fork (leaf 0x1e61dc39833) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1de39c678af)) (.fork (leaf 0x15e29c4782f) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1aa2d44a893) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x7e0dc0f817)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 59 1 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x18ff1862e)) (leaf 0x1ae33c648c7)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1be27c4781f) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ba35469855)) (.fork (leaf 0x1f61ec3585b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16a2cc52895) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1a233c6384f)) (.fork (leaf 0x1021c437869) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1da3946686d)) (.fork (leaf 0x15a2944682d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1b634c6585b)) (.fork (leaf 0x1a224446889) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x11620c05803)) (.fork (leaf 0x1722d454839) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1d636c678cb)) (.fork (leaf 0x1d61ec3582b) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1d239454869)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1be35c69897)) (.fork (leaf 0x19623c45883) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1ee2dc59837) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1a233c66851)) (.fork (leaf 0xfa1d439835) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1f63cc69873)) (.fork (leaf 0x1822c4578a9) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1e639c728e3)) (.fork (leaf 0x13225c4a889) (leaf 0x105603262))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x720dc1a833)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(prev h 63 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x15687c)) (leaf 0x1ca31461845)) (.fork (leaf 0xee1bc34867) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x14227c4781f) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b635c69893)) (.fork (leaf 0xfa1ec3986b) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1e62d459893) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfe1bc3384f) (leaf 0x11d88a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1722c454889) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1b23544c859)) (.fork (leaf 0x11018f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x73066)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x19e3346584b)) (.fork (leaf 0xde1ac3184b) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1f23a4738a9)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1be3646b8d3)) (.fork (leaf 0x15224444809) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1f63cc758db)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x107145) (leaf 0x2023c4688b1)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1be35c6789f)) (.fork (leaf 0x16e27c4c897) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x15a29416825)) (.fork (leaf 0x17a2ec5683d) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 94 [93, 86, 30] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x63e)) (leaf 0x1ae33c63847)) (.fork (leaf 0xe21a433829) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ce31c53867)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ba3646a855)) (.fork (leaf 0x2022043f87d) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1be33c6588f)) (.fork (leaf 0x1e61d439863) (leaf 0xc658523e))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1a625449883) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ba3346584d)) (.fork (leaf 0xfa1b42682d) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x19a2b44680d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x2023f478881)) (.fork (leaf 0x1ee2dc53837) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1a233464851)) (.fork (leaf 0xf21dc39837) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xb212422809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1822c4568a9) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1b22844c889) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xbe16c2784b)) (.fork (leaf 0x1fe2fc5b8af) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(finish h)⟩,(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 95 [91, 87, 127] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17e6f52a6)) (leaf 0x18e31461883)) (.fork (leaf 0x1021842f821) (leaf 0x20238440861))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1622b448831) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ba3446684d)) (.fork (leaf 0xe21bc3582f) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1ce2dc53827) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b235c6a859)) (.fork (leaf 0x15e27c4888f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x5)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1b232462889)) (.fork (leaf 0x1d21a433829) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x14227c48821) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ea3746a895)) (.fork (leaf 0x20220438861) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1de33c6388f)) (.fork (leaf 0xee1cc29833) (leaf 0x120810))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1de3ac678af)) (.fork (leaf 0x17e2bc5388f) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x16a2644a893) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xba1540e815)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 58 7 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x18bf102ae)) (leaf 0x1ca35462845)) (.fork (leaf 0x1ce1dc37867) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x13e25c4781f) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ea3746a8d3)) (.fork (leaf 0xf61cc3585b) (leaf 0x12689c))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1e62ec598a3) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1de344678c7)) (.fork (leaf 0x108a0f) (leaf 0x11e80c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x17a2b45288d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1f637c6d85b)) (.fork (leaf 0x14224446889) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1822e45a899) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1b633c658c3)) (.fork (leaf 0x1d61ac3184b) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1f23a472869)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be35c698c7)) (.fork (leaf 0x13623445883) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x2023f47d8bd)) (.fork (leaf 0x16e2cc53897) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e2344678cd)) (.fork (leaf 0xf21d439835) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1e22c4578ad) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x131832))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1622b41882d)) (.fork (leaf 0x1822fc5b8af) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 62 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 95 [96, 91, 87] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1857032aa)) (leaf 0x1ca334628c3)) (.fork (leaf 0xe61ac31823) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1be2844f89b) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b635c698c3)) (.fork (leaf 0x1021e42c839) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfe1bc3582f) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1722a452889) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x10112b) (leaf 0x1b235c4c859)) (.fork (leaf 0x19e2bc4780f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x10c159) (leaf 0x5a034)) (.fork (leaf 0x1822e45b899) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1d633c668cb)) (.fork (leaf 0x1d61ec3686b) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1e23a4738a9)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x18628c41803) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x121892))) (.fork (.fork (leaf 0x103145) (leaf 0x2023c4748d1)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1be36c6789f)) (.fork (leaf 0x16e2644b893) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x14227c1081f)) (.fork (leaf 0x17a2ec5a83d) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 60 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 0 (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 5 (by decide)),(filled h 25 (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 94 [93, 90, 30] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x2bd)) (leaf 0x1ae31c61847)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1de39c63867)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1021fc2f83f) (leaf 0x12781e))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x112a23)) (.fork (leaf 0x1722d44a835) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1a233c4784f)) (.fork (leaf 0x1e61dc3a873) (leaf 0x11f80e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1e23bc738af)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x13625449883) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x15222414809)) (.fork (leaf 0x1f62f45d8b3) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x19a32c6288d)) (.fork (leaf 0xfa1b43582d) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1f63bc758cb)) (.fork (leaf 0x16e2bc548a7) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x19a2344580d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x2023fc78881)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1c2344668c9)) (.fork (leaf 0x102175) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1622bc48831) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e6394718c3)) (.fork (leaf 0x1b22644a889) (leaf 0x132834))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xde19c27847)) (.fork (leaf 0x17e2ec4f83f) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(start h 6 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 93 [94, 89, 125] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 95 [93, 79, 31] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x181efc2a8)) (leaf 0x1a632c61883)) (.fork (leaf 0xe619c31843) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1021e43b859) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x16e2d459893) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ba3346288d)) (.fork (leaf 0xde1ac3384f) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1622a453889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f23646b8c9)) (.fork (leaf 0x19e27c4788b) (leaf 0x12c828))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x4e01c)) (.fork (leaf 0x1722dc5a899) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1d236464889)) (.fork (leaf 0xde1b43584b) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1d239c728c9)) (.fork (leaf 0x16629451883) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x14622c41803) (leaf 0x1288a0))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1de37c6784f)) (.fork (leaf 0x1e61ec39853) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1fe3bc678af)) (.fork (leaf 0x17e2bc4782f) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1aa25449815) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x4207c0e81b)) (.fork (leaf 0x1822f45d8b5) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 59 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x2b5)) (leaf 0x1ce35c648c7)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1de3a473867)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1aa34c62855)) (.fork (leaf 0x104a07) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17a2e45a895) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1be3446788f)) (.fork (leaf 0x1021c436831) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1e23bc758e7)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1a228448889) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x14620c11803)) (.fork (leaf 0x1722d44c839) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1d633c6588b)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f63b47586b)) (.fork (leaf 0x1ca2d452825) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ae34c63897)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1e2344678c9)) (.fork (leaf 0x1ea1d439835) (leaf 0xd259d338))) (.fork (.fork (leaf 0x101147) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1622bc54831) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ce394718a3)) (.fork (leaf 0x1722644b889) (leaf 0x105e04406))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xee1cc1b833)) (.fork (leaf 0x17e2ec5789f) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(start h 2 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 95 [93, 87, 79] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1887092ac)) (leaf 0x1ca334648c5)) (.fork (leaf 0xee1a433827) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13e26c4b81f) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e635c698c3)) (.fork (leaf 0xfa1ec3585b) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1762dc59893) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xde19c2782f) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1d22e454889) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ba36c6985b)) (.fork (leaf 0x12223c46889) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x2102202402803004)) (.fork (leaf 0x1f22e45b899) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d61bc35863) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1e23a4728a9)) (.fork (leaf 0x16a2b4528a3) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1be3646b897)) (.fork (leaf 0x15226444809) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1722dc53897) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xced96242))) (.fork (.fork (leaf 0x10c145) (leaf 0x1ee3d479873)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xde19c17827)) (.fork (leaf 0x17a2d45683d) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 61 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 94 [90, 86, 30] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x19231c62889)) (.fork (leaf 0xf21a433849) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1c22844f899) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1b235462895)) (.fork (leaf 0x2022043f871) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x2023e47a8d9)) (.fork (leaf 0x17a2d44a835) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1de33c6588f)) (.fork (leaf 0xf61dc39853) (leaf 0xc758723e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1de3ac738af)) (.fork (leaf 0x1de2c4578a7) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x16625c49883) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1f62ec5989b) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1a23346288d)) (.fork (leaf 0x10216d) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x10f18d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x2023e478881)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1e234466891)) (.fork (leaf 0xfe1dc39837) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1622b454831) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1d639c718a3)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x10960b414))) (.fork (.fork (leaf 0x10815f) (leaf 0x1a233c2884f)) (.fork (leaf 0x2023045e8a1) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 96 [94, 80, 128] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x27f408f42659bae37b2131ce2104ee388a130cc1b0c7109764bd8c2112e9096e4ab8b9884b320e4565820c84ab25ec611897884a7198432b42519fc604c47f2424f814202a431d4211814e0842126caf3187a2be211fcf0b1e4108f67bc812f1ef508ee802823a826704cc807423b8266403211bca4d14962ea211ac4e117da135a119ca43173508c631a8c190c6d08be3338122844f2cbc113422d91be307446e422b9132312c44b4133a01204cc80542278d061df2112c67d023d088e05780cf0245088647288e7175102c60588122842303fc091420d91ae312c46a420990ae2a22102c7211739080e26d8b9c8403048c0f2882b11b907f62e98b9883a70c440e940f592e203d44bb41fb82da10aa0f8c681023d07be37d870103ad07b65ca867f0da507ae41a897083cf25e4624897683cb23a4471812283c715e4474889c83c310240efc50109ad075e4c081d683bb26fc4dc8ba883b70f741e181d986ca0d9c08e41d7930a048a0eacb9514da1b5a0e9c30b023907465ca86dd18621b5a0e7c5010a061e0a0e6c9051212047a0e2c34f06a204820e1d02b207505760ae8e828383057474041b982ba39fa0dbc15d1cf906d60ae8e7a827304e46cd41b3827236620d8c1391b2d06be09c8d94835b04e46c94145828a36320d5c1451b15069e0a28d88834b05146c341a3828a36120a5c14b1add06860a58d6c833f052c6b5419b829635a20ccc14b1acd065e0ba8d0c832b05d4685418582ea34220c1c1751a0d06060ad8cea82cb059466d417f82ca33620b5c16b199905e60b58cca828f32f40bc8147195d05f60bc8caa82f72e2c1764177970e0b420aacb8702a9011e5c3804682e320e451e416f8c8619145d4405f80be017431787f91729058640f8a4f10a1057673b80011cf1052e6b181291ac905166c08d8302871a145ca816f0d0e2e6a0a0cd7117b635ca09ccd8f025a3642005c00b1a9234da005c17b028605d468781731a0205c4678816519c205840a081450296057409c800b207240dc638400b801631fa09cc139191905760ae8c968297052c6524145828a32d20a0c141198905860b08cd2828705d40b9815b02ca05ac6918d251a26343467e8cff19ea33b466d8ccd02ee051c0a18cad195e32a464e8079193505de65e8cb902ed05ee6938d3482f305e464c8125193505e60a18c9c82ef18745c841759a0604ac682417382b605c4677415b82e605d40ad8147028632fc6608cb9195a32bc6548c9d00ee326a0bac16b199d05ce0b28cdc82e305c40b5816119a105c60b28cde82d7331c0018cc882cb33540938cd682c305040ad8cc2828305140a08cb2828b052c0a28ca2829705740a58c9482bb05740b09037206a31ba0b0c00b18f9057609c8c8a82b705040a38cb0828305140a08ca0828b052c0a28c928297052c0ad9035206631b20adc00b18f5052e09c8c88828f05040a18c9e828305140a08c90828b05140a39033206231aa0a3c00b18f1051609c8c86828705046478143028a40bc8168c66828b002c63a41438272320a0a0c141028640c48178c688287002c63b4141990a04e65c58c8080172e1c63940098012305400541378012304c00541338012304400541318012303c005412f8012301c005400780122fcc0054005800a2ee4003412d800a2edc003412b800a2ed40034003800a2ecc003400180022ec4001412980022ebc001412780022eb4001412580022eac0014123971a2e245d2412197162e1c5d1411f97122e345d0411d970e2e2c5cf411b80162e14004411980162e0c004411780162e04004411580162de4004411396d6002a088cb670015043e5a1800a821b2cf4005410b95b6002a084cad90015041e56b800a820b2b54005410395a6002a080c9e5001503fe427800681fb213400340fb9096001a07cc849000d03de422800681eb210c00340f39082001a072c83f000d038e407800281c3203400140df9016000a06ec8070005036e3ff800a81b31a7c00340d78d3a001a06ac69b000d034634c8006819f1a5c00340c78d2a001a062c693000d030e348800681831a3c00340bd8d1a001a05dc655000502e63298002816f194400140b58c9e000a059c64d000502c62fd8006815f17e400340ad8bee001a055c5f5000d02a62f98006814f17c400340a58bde001a051c5ed000d02862f58006813f170c001409d8b7e000a04dc5bd0005025e2db8002812b16d400140938b62001a047c5af000d02362d68006811716ac00340878b52001a042c5a7000d020e2d2800680ff168c003407d8b42001a03dc59f000d01e62b3800280ef15940014073800e158c0024071800e1584002406f800e157c002406d800e1574002406b800e156c0024069800e156400240678006155c00040658006155400040638006154c000406180061544000405b8006153c0004059800615340004057895a0022029c2fd0009014617b800480970b04000404582ee001201fc0bd000900f605c8004806302dc002402f816a0012016c0b3000900ae0578004805302ac002402780fe0002012c06f0009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x39440c141b587aa06d41798e4f05ee397a179c2f31cd90f5671c83d19c4a0f3e70783cd9bf60efe6f583bd9baa0eee6e081ad833236b20d1cd5302f9066617483bb035a068c6ba8d5103310eee6ce8d9e85d334ec170cd151a5105e665481788387329c0bc41978386065c1709020832f065c81441c383860ba4170901e85d3065c813425184a23f841748fd684a309447f542f585ea3f7c1748fd485eb09447f442db85b63f741748fd285b709447f342d385a60bac7bb42d3847a3e0a0e0c1c105d63dd20e0c23d1f0106e60dc82eb1ee106e611e8f7c836f06dc0dc82d71d4106e61788eae836f0bb475e41b1836206dc16b8e9e836f0bc475641b185da3aea0d7c1af03620b5c74e41b185e23aaa0d7c2ed1d71069e0d381af05ae3a6a0d7c2f11d51069e1768eb682bb05740d382f71ccd069e1798e74834b07040d282f71cc906961798e72833706e40cd82f71cc5066e1798e70830706dc0c182f71cc1060e1798e6e82ff05fc0d8816b1af2069a0bfcd9d1b4505f60be81af034a066c6bb417d9b3a36820bcc18305a60b6c0bf817902fa0bd20a2c66f028a2e5a1dcc043171d0526094819102ce05221dac1270b9217121d8c1270b9e1712040c12701120202104caa104110c863f7832085370a6c4ce83c6875f2e4c54e866d0d6d094e094825282c300140b041e183c22e72195c6ef0416353c6a68641065604d45c74009892a00241f885250a710eb65ce84df180a136a05fc12b017d0eae36b8b948753137c5ce43a789ae2e721d2c4e117390e8e2158b9a87431d2c5cb439f800e20121cec6db17290e6e35c8b9287330004409413182622b721cbca3f17350e565238b9a872700144284391947a2e6a1c7ca45173504de09b8532871b03b45c7438b92a22e62161c00105850e264a98b98870f000c2d9412f825e279a1c2c1290291090e1218b96870704b435040e781ce2e3a078c0f1171d03a60748b8e81d703ac5c740ef81de2e3a019c125006507a60f48b94870310b45cd437f886a2e6a1bec43317350dee2188b9a838f071c5c94075800601d20dec1bd17250de60948656848309045cb424b84962e5a124c249172d091e1238b9686ef1ad45c943758d6e2e4a1b9c6b117250dc65798b9c86df00245ba436d95de2e721b5c747172d0d8e57c8b9c86c32bd45ce435f95e22e721aec4d917390d6e31a8b9086b3049c2e243578c722e421a9c62f17210d4631b8b90869f18c45c8419f8c662e420c2caa9054a2872021c0430af62e4a0b5c19f030a35646938b8f1a6e34f4695816b1a2203346894185830a34da0dfc1bf17250d361f089bd07890d2e38381d6868737443748dd285eb0bd465d4185830a3502172c2e51ffd0d061728ffc85b70b6c67342d385a633da19fcb9907c2208c4ab433d9fb22b047ed43399dce0d4c77443379c421e4c71143359e72261c79d43319c421e64711432f972a1fbc2c386dc86571bdc1078123000a048217bce5d05ee396a194ce2f1c422fc471143279dce23ac774432587822f441e543238fde1f02190c6070f810c6e0b68432862b16545c8430b953a0b22183c98312fe2ea2180c9071216077e0ef8b9c85ff2e3c0788bbd01d90bf624c818b08dd0bee43282f98aea226217bc7f7172108d61fa8b91032b179c3174181846a2e720bacb950d0609d20b9cb93028a0a440df415b810a023c44b4153885e2e6a0a5c1250add05160a9866d1725050642b8a9b114104e6488890d023d034e77383571dd1002e0a082f7027205140b28d7f029606540c0800b02b605cc0ba8d5f1ac2349c17c8d111a9a338c0698b8e85f333ac67f82f91a26353c67a861317210be66868cfb1a1634846988d371a8906060c08d1b1a4e34ba0cacd27032a34c46a3800b1ac10bde6ce8da6828336ec6dc82f71b5205046d542f782ca35ec0d581b3034336746d2416583420bdc0c28d4702ca065469942f79aba06146a08d36830b05946938d2e82d7051c68b4165828e060468e4147830a0bdc17c816502d60bd40a342f985b633a217bc2d319f10bd65c88cb70b2a32e2179ce69000e39aa178cea3000a3a92176ceb110b63aca175cb911eda27847b742e99fa22aac7e742e59ff60a947fc42e1a03604dc80e4197a04600248124195830234840cb82d302e633f20c0c19505c20b6c0c042e185a633ea16dcce305b6338c5c7809919c90b6e5cb8ce503f90b5e74a883b1d2d0b56335874685a733cc2f48cf485a320844ab42cd938e27145d442cb95622a5c54542c9951a313c54342c78e9a2e5a160ca9d15150afe42b8a9b15150af65c885db0c6202bc3c142bb972a1b5c060809302450ae65108c4314450ade4a68b98856b1d145cb40c1972a09d406086d685672e543fc867d04e90ac626e8b9c855b1fbc31742ab93e627d408f42a98d662e4a152cb19160e2e5c2778b9c842b084c10a811c852b1f6c14a8b92854721a4437811e8543105c20a811c853f11cc23b8ba6853727845c8428f91f62404091428b9732254c6218954850f2e4431980a30c5d0a0e4a78b98842325ec1088970850309cc090427f85321f0a13ecfb314a63ed213dc9991336048a13ccb99024617240eb895484ef2a6c42f8a86848b2e5c1228bc5049109d63698b9484df10d45ef842e84db1c143808ba884d71b6c60c86d8806b00d45c7426793fe)) (q (ReplayFast.packedGroup 6 0x3b6c75f8ec68aab374428c87031725154e29487c08aa3214c42c811e8a9b14a45ae8b9c87d7294c2238b9a80bf017c019400b897a0fac2a88dbd0a9e1534005455182fe002a2a7c5191b5114e67c284131f0d12f66b881451ae50cf619e8b9b1fb612f429c417982f22e3a2a6c16b02c9152e247846e8a930d0c6d5404f891e0e8a01ac04f006a00ca2a3ca6b14d2048a260c4c1172915165948b350749150e07d80f312f5150601b803280ff01fc046834e8a7f197c1b9407980f201dc1a9453d86b601f41a940ff81ee03fa026c035009a00ca29dc49108dd14e65638b948a6f2b1c2c988d48a6b0b9c161403b807600ca299c63f0c7a2ea2270c4e111410d561aa81208a630294057834e8a5f1b8409144cd92e213344bd80a7024514b62f38970815302a4050834e840f37441038dd28a5738843ce8e22828f349c0a34523820e2ea20e1c04301d105e60e1804302f114867638eda8a3f374437f8dd28a3b3ecc5358fb4804b0e3401280e88a3337440fc8dd2895f23a4257451783ae09740f3882f0bba048a28acb950cf20e3c06b839c82a72e6c0a98bf706f9126e2bc849b0959144e4c285dd12ed14467ca8fa689c7138c5ca450f93be273c5d4450d9bf23802285c8e90959142671087a11c4509ee79c827b1e75141e129811e81871e0c061877c8a07096c056828289ff27c427bc8231536034227ac815073112862508b9489e70c64189811c89e3236462288da89df162446c44ed9d0a209474344e99ec210bc7b144e592f6029c4b8437186c231941b844e38d062afc0ba807f0739138660b889e89bf208c0a044dd81b604445d444db9a9e353426cc1350276048226bc2ab057d13567988f4689a73d1c7ac44d180ba113a267c08500f60d3a266c82b12f603ec46f44a38946132e0eb897689930794091882b11bd128e61185df0945021e1b9808706e9131655481e289832afc0ba44bf90722af446f44bd9fb212847ed44bb8106023c1a744b79062205c4f98398896b1e3c09144b3878e2fec1e144b19c023852257c4a9188a12ba256c579095912be2c58ac711b512b655084ab913630fc44e44a98b162b1c46c40ff81fe25e2253c59304b102c65c885e712ee03d4058835a894b15d408f449d9722276c24e44a383ae048c415897a893b2e442f3859306a5034650e80d11449126e04982a8892f19dc3c68784892b03640628784833f0d5c610819e89272a6c246c8230117226404588a08917178c1ac4489904619ac0c242c786d602ac1634487910621f451244858192032c08e44838192032c21c447f8296047a23dcac306dd11d609f813d174d11b610d8219085911ae0c6811c88cf2ea411b8aa51441119635686a70571118e35186a5143911862ba814a842b047410a845a8827282c5ce841314022e6a22fc14f08bb05a41c2443f971e032421f445b829e061c1c24459814a02bc1ad44019732208c20040f9944603e450e445793da27bc08f44558fa61f320a4c11d042a0522229ca4f14a2048a1dac5d50769114654e8a9088670c340658432889f00dc06581890065112e10f821d023910fe5c78291011203a221dc167070910e6208840f023906f60de8be3037d09be1378b9a886b2e4c148814f037d0d7e5ce8b0313e20d7a219c039032600ca218c60106b110be4e48b98885b0c7418f811c885727dc4fc811e885320c41cc4401973226f414143e7851209021f1cf931f4906e67c48f6503710f6e79f8f5087b33c5479743d79e2a3ca21eaceed1e050f460c18ed6879f3b0c76b42f39d863b72176c2f305d90f367138e3a877f389c72043bd9bfa384217bcdfd1c2d06b60d68dec833306646e442f19b5e372216bc1991b8506d66d78dc2834f069c1ed8f2a834f069c1ec8f16834f069c1eb8f04834f069c17b8eee834f060c1788ed883070b5c0c181a7036a3a3216bc2d71d89060e1de818307aa394a1dec3bb07a238f21ddc2e9079e38a2174c2af079a384a157c2af077e37fa157c1ad077a37ba0d6c1a3077637620d1c199035a37120ccc1a3033236c20acc2af02b10b7620082dc8093100402442d98a160b62170c52d08fd05f6296844a828f051c69e817d05d235520d1c14703460b8469f42e587c60b92128c25107cd109e1f183e6884b3ebc7e044239f623efa210cfaf1f7d107e7c78f9e883b3e3c7ce441b9eba0b4a20ccf351e99102e79b8f4a880f3cd47a544059e163c8a201cee31df10ffe7728ef887fb3b9477d43fb836e3b3a0aece4702b90fe6724815c87ef387c71943f59c3a38ca1f9ce1f1c690fbe6fa8e088017002c6f243eb8016378a0a3c3eb028e34621f5cd151a59065e8098196836740440cb41aba026405a0d0d011202d05960b28dcc82ff05946e5400b82ca002c6e7416b82fe36ca0b2c3eb034206cc0d5816b02ca35f21f5c17f1b6d0fa60bf8db4832f40540cb4133a00e04ca172cff705c90f9e7fa82e486833fcc1a043e59fe20d02128cfcd04a10f8e7e5825085eb3f2417a42eb9f8e0bd216dcfc505b50b4e7b582d283833da40e0423d9ece08f41758f72847b08f47bf43db9e260f6678083d79dd60bde76a82f185ae3b020dbce93036d06c674881b0835f3a3c0d742ed9d16069a16bc1b505da0bc474482d71d310bc61788ea685db0bb475a415d9cb205720d2ce570349066e72a819a85e7) (ReplayFast.packedGroup 6 0x482111c36b04460e8232ccde70e4637a232bc9dd064918ae7d38f430c5519562c18faa83bb077412d4653949e2892235c18f08d5027e417809e8ca30f340c1464f8836193668880cd1a2519262c989db11c119162508ede813f027c04e89748c87217c432811e8c832a6c512463f8e261c5408f463d973226f412d463981320e2a31bc1d712ba259429e438f957e27a45454233846631241c74635828a2872319c19103260762318c3ed07a60f120c6c18f031a0762317cb9d08121662316c19b1c5638fa315c23d1f29066e276819a830713b40c141a589da06921fcc4ed07f10576276815c87a313b41e845b993ea16e2286ce2f06520cdc286462993ea0c2a313c44507d60482312caab0571188e6e887071ba51886415898104a9187e5ca85930fde030230ecee711ea3ba2247c3eb091d16ae04385ab06e912764c280a112f10e5e24e87f9172104de27581368723250c49f8a1a86ab2e6c1c88c5d072d034e7738ee901a60d521cdc39b182e0dd230dc7d10fb22ea229cc0050245123e2228538808b2e6c027848f008a0dfa30cc5e306a5175e2c685d6809f013c5cd4617973605b41d1461382860e8a147cee7051e3ba2308cb9b093e07ea276ce4d0532392a0b2c4ed02ca183c6e3416582ca377a307cdd11ba636fc5f48dbc853b0a7455e8b9a8c1b19ac41186039436317450e45ff8c82191c09141c79726010c14881c68bfb179c2cb45fb8bce14f2171c2e3058517e65c987d308c107ee5cd850103f507de3008605023d07ce0fb81f3174d02fe4b88c5312e500c64d8885b078500a60168031005202fa2fbcf311f563d1c0e085828beb36ac1788b931bb6377428c8dbd036917ce11e83351e8517c65c986e10cce0dd22f7c9d50bdb27741e245eb97361a0c55f83908baf2e543fc81748adf15d444e453f9c420a1471143f78fd61f021f9c3f707e638847118e1917e23832086ca1d021a288220fc2a516062c5c2cc8b9687d315045c981250066047c021853e85a70fa420f41af85a6107a0cdc19b035d05fe0bf8dde89db05946f0441f8ade107a0dbc56f1f3506c60d884ed036e3b422eac1b11d9912860d88eca853b2b44250429985320a745c7429997261f7c5cb8299171d16fe00a85be8b4701942d145158a2a2e6a2dbc0650b6d05c60b88b9a89eb214c27a44b790be12da22fc7150b9610c222ec18708bd0c6e5cd850106351036206845c87130e245cc45d38a520a9457082b082ef20940bb42cf904a2e1c16745558aaa374a178c2ed05e1173e4118a9b11310d8659483608b9b2e74150835c8b8f2c0c5ce45c588122e6a0e0cf590381170e2c982748b8324242f181e68b7f10e429a45bd920e2ca44bb45bb920e2e722dcc66306f116de0308905106a168a1b8c3711739138e41784e3024516d61dc8372819b03345c7441d87d210722d9c1a3035a099428c8dbc80570cd45cc4029805200ac12345b1971e024417f45af93d22af422845719e8608f62b88f55047900fe5308fb4806300c401f8246805b00b401e82468a5f1b94297434b9ba2374c28f834a8b5b1c7c38e811e8b57035c09145a98042007c26d8b8e8b4f1fac5c84295852a1f1461c87c289a73cc426981c08b4b233c76945a3855620641cc43db9dce2ffc77441b987b606e2124c59311b105c655e8170848719ac54e8a1c805f090c01782488503383419b8e151c5509c613882808b432e3c020829101cd167e3338a1c8b3b2e5437086770739166e5598ac5060d16665ce8501042e0eb22cbc53d018602c2198ce211c460cc43d18ba8865338c41948e0d1c2908c61188b908b2b14ac28481228393053c0e445859eb23eac0e085838ade3e620dfcb93031a06fa1d1cb9b09220e8a2c0cb9b09220df2222c44514a62e6a2a1c543045911760c8845c8aff051450d457d8e422ca457d457b8fd61df204cc099171d06fe5c98479037d14e62a38003024113a650f8c2b144906fe02081be897b20d41cc420b906a082a107cb97029e0a44121420b906e0e8a07dc3271de1022e450808b01f6048a0afcdd11ba6082c1078120829b05340af838488c32e4c3358a9d06e5106e0a38d36867b18142c7846082d712f46df8b95172636ac28c816b1b8e376a172c33d05c90fa6274841a837314e427481b885b70cf416d423d89d208f2176c4bd07d1060e27682ec82f312f4276817903063b720d7c4ed035d0eee25e8179077639020d8c4ed03610fee27683fa82ff12f40bf4577897a05aa0ccc179097a06620b2c4bd02c90f460bc84bd09da0f42174c4bd02f20ba20d3c17909da12f40d342d782f212f416b457382f212f41dd8e3a835b12f40bc81ac834712f40bc81a2828f12f40bc8146855f12f40bc82af1c2d0fbe00583ee884f0cf42134251867a094217ac33d05e90bae19e82ea883f14e420f441d8a7210720e0c4e903810b4e2748f5f05a515c629c8f8a8adf14e47c644f5906613d21c4c38b187e0e222b6cb93073630ac154456b94fe1f0a2b4cb8f07ba00e407441fd9c420a24711409983fa02645cb456786120c3c08e4565973a1c84594836c8ac7177c4ba4561828a19ac1254211824620a4108455f9f66151c7da455d82f212f40d18265035a0d0c6df455b93a226da077c099050503ae5c780eb178a03ba2acc5810ae2052a2abcb97012209cc12543398672))) (q (q (ReplayFast.packedGroup 6 0x23f445147178e2e1f4c3b646978c861a5a3b7c61b0ad91d1e6fb8e010e8e2e5a294c52916ba2e723b6c7c3184a1f223b4ce2b03491d9e3ce853905091d960598a1c8e6f128439b4763819e0ae23b0ca9b10ae2a2a3afc9f505561d065c887eb0e811d7677a84048eb7194419b81828baf175c5ca47599046226237ac82311450ca6769832706511b4e36980f0851f104c15f40d381a604ac14742819c020a0229bc8310a6d1a462f3897687f7075c37a830686270c4c1fd432b8b2a000c3484197972234dc19541338266065a3abc977188a25d228acb610c0e145224bc7e90e16125a159cb951722164c1cb82b303ed1d562f08352894f276c25346a3962e1a8a3a9c337077d1a8e2e886a28ea3140c045825a8e9f26142e483888e9b2a8c5258a248e97175476f46f38de60a3a24bc6770f1a125a3a4c1e50992162c2784175972a1fa42c681748e8f0bdc381421d843a078210fc21f03c11cc640c84bc83670a94581835c834306840d9468397361a0c3984355905e0d5224bc7871846125a3a2c0d714351d0e1d880e88ddb353c2ff8d4c8dd71bac3768ba88e832e442f389db00f21ada39fc58d05551cf6605835c8e7727cc2144739828e06d239bcedf0e6b3bd4346473383b2077a354c04107ba03a223acd4f08ea3532339c4f90d5119764fa871d0cba19cc1bc45f39f220f8a1ecc3d90be51cc65cd8b2f10720d52338cdf91c022e5c17b86708e5f3ccc7a3412f859a04ba344cb2d06dd060e6fc82e9172e194433f818288f72cb423d467b930a25e2273c4f909ce0eb2315c62b1f6d123e7d9848f1f6914d62c383aa87f70d9429a43f9819a1c8c33d41b187f206c20aec15d036106ae0ae83fa826704cc0d541a182660682202c68908091cb63448f1e8d1b1a2478e417f82fe1a320b2c1650d19069672281a48d173774345472b8e461f0a076c29901d91ae635c8b928853241421444fb89f62e7232fcaab0cbd1c3623c8aab104608aa2d1c0610b4516fe00885be8b731c342dc423384662e6a0adc08502b50cf642c833c8d031c744f7868104a505560a2815482f720ec0bd46a584ce1a92394c56703b51c9e4de855a8c3b353c6a6861d09b5138e5cd8b2f09c51c960a287148af7179c2bd471b973608cc05982b8886b087410f856687df1fac29e41879726061c21a41898312061c08e418387de060a38cce3705251c1e7928f2c8777075c22987070245066e1dd819a8e2b2a6c4118a1c8e27114c1ca451593aa1ac2271c51509c51a9632186a5023d1c4613282f68e1f17fc07545eb97362cbc41a89fd0bd51c1e4178821072505ae0b5868a86432d8419045f58bea1a2a347cef30d1d1c0e19b8e2a865709941958dd28db3353c6a686d909b51bee38583f68df30c5422743f783ee0fda379c12d01a50cae6d5832b17250f361e68182871f2a6c1c7461d800a17fa0dbc1b71f550f3616d83cc8ae73b9c774861d0ae51bc66d58b93172a36fc28c86d681f703ec347413f9a9e04fc6a645a78b4e1bbe06687c08ce319c41318e2a8b6703f42d9432b84ca13b41958dd08dd3390c0d246e79f66189c7da441b883606d2370cddb0d151b765448c5f15091b6e778868e8db304b42ff46d7836a099236ac21904360472369c043008222621a0c2651c050b6e13283bc84770b6c1a0823a8d9f3b2476d46cd9e5a1b26778868f1e311b1e41186408d8b1a4400285948ce3380c33846c38336380c71f86719c1a0a0470a86708d833cb42b842939c7e066a09bc293026d1afe4f48abd057d1af67d980bb1f691ae6370866706ed1ade0fb811f0b1e052a35ac5dd03cd1ace19483d68d6326f443089b68d5f047c22fc5e308bd1ab6152833e8d57208c54d8b17143913ee27d86a989ce0ea2194c3cf06511a9640a84bc89c72e6c5978b9509c617aa351c9850711036e06d810085ab2e5c58b82d48d4338843c98e228d3f2e444ed85e706b5069e0d3833503711a760a283728d3727744ea83248d3320bc12e4563930a158a34bc9e908a115266de8549172916e633e85b88a930b5c2a44429903210a234ac5e3017d1526132854909d90dbe4ef836e8d27208432945b381ee16ca348ce21050a388a32cc9d5136d01f603e808d07551936095812287a30f4419445b391b6306c46f457391e2048a291c8390ae5040608085228ae7276c2aec5e7165e02fa1f2c3e50475106e326841a89db196432685b287ab1964326855c86530ca41ea41798cb2193427681788777193432c83ba880b0ca4202423f865208fa0ccc64d03310f46326865907a10ba6326865905d1069e19486590c9a13b40d342d78c9a0b5a1f7c64d0cb215ca0d6c64d0cb206b20d1c64d0345051e326814684cb196413242af8cb21934157436b8cb20fba005c659001637d4705413386d604ca11dc36b04751a3e1948f068d1b19646f9468b8cb237c2344c3291e110986130835a874b2e741d28bef06b91a1e59880be8d0b2e6c33c8a51046512d63c684b48a6f276c29b467f84c6383233dc7eb0f8102ee313812b0a8d02d605a80bb143919d60a28a1f18be15fa338ce2d1bf20ef21dfc3bf033519be02180e68cdb0514206465f854a208c51244558fd61c2c22a465b904618f21edc3db1da50dae8008b3520050ca65cc8efd12163bfa144ce1b0651056e0ad808f189a227a142c289050a) (ReplayFast.packedGroup 6 0xdec3128087166a144c2a341078bce1fac291853d0b2e16d45cd410180be1aba06dc815097a0e6202fcb8f10462a8402f8b97162e19ac53f8a1c80bf29fc55081cf00be276c2f387eb1046148c5cd86110b3220ec12a89710959017e0e784b70d26073c0f5821f0fd62a8422e821f0fd60c5c2948b5714fe2d34541836515421f443db805f104627744e785bf069a032c24286d5025210340a28a21143a04344a382cd0916041c2b7811e80bf148c2f3836510462a8402f80cb090a165c29e86d50b69017e18b8aa10c66179c3c880db06ca208c094866103b21214086844f00be0ee4255889906ee042c16640db86ca208c33985e709160ec414c88230b2e0d6c58f810108ca070c06d83e109c1040641184ab113204044a384868ce7047c092855905f61b540ec834d081a05a41f4867288bb05dc3e585ad024a15d40ec840d08ba1a72349c523173516fe4118899114211943538107021a2ea22dac40d02d20fa659a87ac843f0c5c3198aa1019a1ee410f84b703ed087e094866103b2017422785b5006507ae18b85291542073c192818113ba2cd441185290fd6179c05f883b043e184434081eb0f2d087e41185290f4a1c8c3df81b30a7a1ea4058421d862e16fc10e821f090a047422683e8845f114c5118693045d073e0e78b970cd62c5c54e882314fe28720e7c1cf06d21abc5c746bb8b56288a357c5e70a52060459a831707ba0c941e189dd019a02fc4658194839f29fc0e7460d8af602e43cf41cf86d214a40c08905039e0cf42d641cf839e1a043cf41cf966a179c2948369062e2e3c19289dd017e20ec3f58b9b0c22073c2bd80c302860da418b8045173616fc2f387eb1046241424c8529153a0c944ee80bf10761e643cf837b0366249c094866104361b5424282b9089a00d4541849301751416554860c805309c4014812086a30d44612834e86c32e74390836088872e6c0b6858083ff07fc090443d8ab21e3a1b8c443087a2e9a154c97f03ae15e415442f9847a1b347a142a790c60be2004c505054e0022022c045173a241c5948045173a1c84581837083d707ac0fb467393ba165a25ec4bd107618421f4c05d07d1139e0e686ae88ab1c2c3f587ca808b2e440228b97162e2a74412866b143a29fc4128a9d008a2e5c3358b17143a27d44f981f708a911c6238872a89031f34238c605055511360c9877488831bf41834437881219ca16ec21908b9058e27c8163088210da022c04517210aa613682a885b31dfc61c8780807f00fc7d940478772011a167c21b01010af613781d7024a079c2e085dd08a60eec15c8661023e229425e426f8cce294451040ff81fe13a415c82a50cce0eb40918b3501e903fe07f81230cce16aa022c045171d05de39187ca829b0fc41e2404593b612642918b9b0812149c18b82bd0c6611bc1b48365153a179c3f58705104a01143b9878508e2076410c8169081a053427381450f561eb459a8501017e25dc41d81d706f61e4c029844902ee0b7422640458a462e6c20482bd06ca0da454e85e70fd61c1441282cf05b21204022826f0c5e184441d8255017e12b43b589f514fe27cc1fb426f8a4e2e6c2048369153a179c3f582df166a2cb458f83a9054a13ac137883b04aa25fc25689f513e607dc31b86671436297c06b80d9018a186c3c386130d7509be24c8b9b0812149c18b863308de0e8c137816900ae0764268847c8f5b0ea41d18581054a20ec2bf8255130a151a3d5c4cf00fe0dda3d1c5ad07ed184e2ba85ac895b0a940c2859f0cc2075c31b84bb095a217c0fb42df973610242f380bf12ee184c2f387eb0e3a1c7c3d381d70cce0b7a309c1590c250b7e3c982b90f1a0a5e17d82aa82b3179c4bb80bf0fd6073c2cb80c30c0218140eb82ab0af212ec3d3889700ce24dc3cc4045857a0d9416782d909020b7c0ac84990a462e6c2048527062e18cc2378a9d0bce1fac412872317da086410b84c703b2121402e8035089e00cc1dc85f9008a0d143ca4045808a0e8c13781550286014c02b8787050a048423e8091052e09023cac34d0455184e05f857b1076184a15ec523173610243ca83170a4e179c3828181064a2cd44ee80bf057a0f7425980cd1196065215ec795062e149c3828523173610240c08b350bce0c944ee80bf0a022a743f588250f561e542938317064a1c142918b9b0812060459a85e713ba02fc41d850109322a743f588250f5a1c8c2bd814306f61e7c33080b91442287449382bd0af21e8a15ec54711960af23d6c795062e149c48287050a462e6c2048181166a0c944ee8501104a0d743cd87ad0c0a07dc2d680b90af51eb62f380bf119606523d5c9770f4a1c8c38e81b30f4e075c3d4c6670f26286a3d3c579097614f425580df03ed1e964bb8597018603340eb84b30af212ec1f088968f4712ec44b479f867a07323ccca1d09d2198407b81f70a7a1e623cdc1850cc20cf40e6479988b2048a3cbc5e70a7a2cbc28980b108a6199c50d82a503660e943918596805302440144795920614523c9c0c501b21dfa233c7d1021a119a3c8c31506a51e3e2a3878d926e075c3338a1a8f171c8c3f587c08f0b11e417e477d8cc228720cac7eb03291dde03780730cce16ac50d4775832204723b9c05d08651c164838b5d160604be4f8857c811b1c14136808d01260c1c09747718af2)) (q (ReplayFast.packedGroup 6 0x64e235847908dd064606184ca80130c5c004415990aa1c9a085c1cd0d49017e4818658808b02441f34009972200245cb804500be1c5a082c81908c501165c78045020904264ea810e820b00245cb845f162e19ac3e9805f10462aa450e87eb0e161202022cb9d0a4e0da4482890900122e5c58b866b0fa6017c02288231552141450e8b9b0826087423883a70e162cd43064103973a2ca41b1400980122e74581805f120e0d8207fca9d13d2082a049c23f080d00260048b8e80bb19844f78a1c801300245c840358fd600d2004c0090812148c5cd40098012017c42b85ae8013149c0048499020a1dcc1ee805f008a2e6c18986d500ba064c04981910bc611bc19981ba812701145cd83130126149c3c2849915521dcc1ee805f054a2c0c5858b110366107c1d4863303b22cd42378129081a190c0a280ff0bce1fac09480cd0c0a07dc1e282ab13ba042c31285130f561ed408440ff82b20aac07f87d10205024e1088527019a024c094840d03ee05144f987148423064c094840d028a190c38a82ab0aea163c0a541bb8c021fac38f827f0dde1d0a0c9c527090a024a0acc5750b1e052a081c5e70fd6114431281030f26143c087c53d0161042624a8210820b2aa441180090ee60f74293805f12120da4483890318a60f0c19280cd07f203244ee82a10b9a06cc0c08b35020a1dcc1ee852712060da41e180c905420114189848502520cf40e64105973627a40c286410cc2190c0e686970ab228ac11785dd12e500265c7800900be2e74581890706c1002629380091722017648185148013017c0048b9d1606241c1b040358e3e1f02004c0090a462e42019c4850785002600489f100122e6c204805f093200cc308831b042e20ec1808a81172227d44f98aa9104607dc1fb871f0ed616b414b825d0ac610f2019cb9b0812017c022831300122e4401a803303761fac5408a7513e627d434481f700ba0d9c0828b910fd62e6c2048aa91046017c24c8169081a05140848b911552208c59a89db05bd04261d6837d054a19d45358a6114ce1d4416687d10f9a184c1b94105823a04942d687c080bb2e445cd84091552208c15440358daa1e2c0928601055500ce5c88009173610241b4890503022cd4019833d0b5900ce3068b908013017c0048b03120e15f2004c0451736102418980331736102455488230932107c004862f0636085c50e84e909d612240f081450c660d9c21d8149090a00d4318862706e20a342ab4033851606ec0828b9b08122aa4411849902b2064c02e80cb006a11bc01983b902120eb4152865f0b3e043c4ee83c5069a0cfc44b88e903ad043e41181850cc22e443f585e71736102455482df095a095441d87a7021d056614581bb020a2e6c204882302b22cd40c083ad03b219b40c2415997222aa441189db05bd043e05d837e8213064c065805d00660ee45c88aa910462cd416f89dd0f2904165c887eb0bce01145cd84090626208c02f84990e46086c36a83f90eda1f04226805d006a1f643e8860100660ee4082872317222aa441184c7166a195c0ac4105820a2c2c58f84e9021e1e0a082cb9113b62e443f585e717361024554882305be2cb408286430cc21eac15c8377021202ec18382b506fd0416554882308a21d6444e810505990ad641d825483772e440228b9b08120c4c554882305fa06ec26886d5081a0764154c181064a2cd44ee82de85172e443f585e7008a2e6c20483131552017c24c8369120a06041928b3513ba02fc41d82a90e46086c36a83f90af60fdc226805d006a050c059844f06f60a2c15c42a997220d74411879a85171eac05d426f8b960b5211bc51f0c46048a119c49d130a0a2a10fc7d30cd60dd2105c66714a20ae20f5c9031616260c32d41cf8a5e1b7a0e1c9ed0e61041e3728376820324dc49e84e080bf017c5ae8b9c80bf2d8402f40db93060aa206bc695023d017e5c88b5d00be2e3a03bc1d70d32048a02fc05f082e10542948485012601dc02f409f962e1412049c3170ee6076a03bc8231552105420b848508122e6c20983170a522a0c2348b4d16ae16dc03b836903b2049402e844f00660ee42558899138a0d344ee82bd011e024c041856d06a21ee43d987b70bc6047c3e5866108cd01de2048b9b150616dc53c84131552208c1378415082e121418b8529064a12cc4ee83e109260bec0eb80770d02073202fc05f171d021e2d6857a80ef2e6c0f385c10bba047c229871a80bf021c5cb87d300be0c5c2948785153a19ac53f8373172e2c5c15c8a1d01f220642d585dd058e17443dd87bf0c7e0ad403b80af06ad021e02f877307ba0c5c2948785039e126408083650c660d9c0ec86d508de04a45418b4d14fe29e45378b570386041c0a48145010e05145ab8a6f14fe2d3454187d103d5021e08583af06e6021c06b81d71046036c38a818503d615d444a841f075a1f9408f8b9b166a1f2c04f8278820f0404319805f0ee607641b286d5093214a418b8a7f14de2a0c2378785039e03fc294877306ca29bc36a81d90f721edc41189db020d07ae4118715030a043420f83ad17362cd45288a4b046e0b344e787710a2d070e15c8145081a0e140a1823281ff0f74085882313b6179c3f585230a7a2e6c07f840d02d20fa4289410b825203340fb83c50b4616dc4ee883b173610340b481450416) (q (ReplayFast.packedGroup 6 0x9861308b908427178438f843082cf084c0b3436f96ae0dba0e1c905038514fe335845310462c5c513452d90aa156a277cb930fa613ba103c3f3040e057215fcac7057d11062208b948a57051c176452596ba27c41854471881211c228bce0d066e15a227ac2350789136e0bf8df9001638141f940f3801203ca23ecb950fde11f2174c2e90eb510be6a7864b1a990e6e1cd8b92871b10bc1c644cd84422ea455a88de822b1f8c08a44b587ba0c341e2449d888a1332107cb970432083a0f6c1ed1729125e18681da83db2afc0f6446f863204721f7cb9103ee0fba126cb9d120e2ca4126414d862e14940a64429972216343f7819e81c727b421480e309e9093e12782b6888b14b446a43ff90aa1d221fecfb31f6a29a42228dd11ba60f8427486bd17261bdc1e7c51917290e7e068875086af248c5ce43558db61a3c1ed83ce8237194408cc3e10c461b1208bcb9b05ce184208ac11b0232045c08a86e30c360e7a190c30d0a4e11ba17ec87b110e236217dc07f0b0e1b7a16ec409150d005e2c987f9002d0a065658b9a84bf2e546de83430b3d081e15e86e8836b240c5cc419784ca12ca0b5c3570779058e55f8a90827f104416e413d89122e62011c3fd07fe0f6c76f400f9b562e4469b81470bea12745c7800f172e37e410b8e011c6e383470a82931c5614ac29f861d1a4e0f52007c00f1a6e051c2fa849d0de22e441cb8ac70c02181426b401b8cfa021a007cd37028e17d424e86f11b56065c2938d37028e17d41908b93003612743788b8f02d636ac0da8b910bce1fbc3918d4f1a9a191c0078023000a187425a8677092e1e245f7825f165e0bec103400f8b522e4409086d909b604b46a78d4d027a2e44323813f0b561fbc007872309320c6417e828103b2000419285b913ba0fc40fb8195053e1b44365835505ce058a26dc593158e276c2c041b59a4e0f520cbcdbd036a349c0cb43219a6e051c2fa849d0de22e443918320803734dc0a385f5093a2e3c6d5801b003a136c69383d486ab2e6c59783550a2d0b8e41c82e28b5f193c0da40178bce276c31d400f801e005c14045ab863a0c7c14045819056215c46a438f90ae1d22134cb3504d105ae1c7816b093a193c378438f871e2e6c204841310ae16021c7c38f08120ad21c7c857071d168e5cb8df9042e380471b8e0d1c2a0a4c3628e2a85031c6436a844b0501167e6e386e08b2f2e440fb8755023d160654d8ac7151515f62b383dd0065127624e82171c6e1b0a24ec7471c6e0a4a12dcb9904b6272424e456f973a2d7412e456d8fd61f2a2b4ce191c5d158e52f8a6517510a5e15582968ab3177c4bb44ff960613fa220cac7088113a631184e8810b021435b455793d2114c091881f0c8115260eb86b5024509a60a182690af514c65ae8b9c8a5b020c46f410997221fac2f38108825f2d740974517824612d42ef878881871fac2f380c28a2b1ccc5ce416782ce116a0fcc1f90dfe2e4a287c24704960a94392419f833e2e421b7cb2b0fea2aec1b744418b862e520f7c1ef088114365548a1a860b10241824505972e1f4c13744ef8cd60dca188cb9113b6065201dc18f062200ea0e8cb950b0e1b940e84245972e085c12244ed9722179c4ea87eb0c0e0d6a274c51f0c9a057a268cb910b26276c3fc85e7069d0a065cb8df70501132e41580be8653075c415890306510c1623c83050a95131e05c876483a711e40e98470897b105c0ec44b78f761efc1a944ad91d213ba07cc66b153a03e224ec38b013203a224ac00908ba2e4a245c59104b11226434873a890f2e7439e82b08903079433085510de911fe3f487ca88fb2e542c98acb03d911c60c5853a86af193c1ab43d587aa13b45c9446780e201bc3768b9088cb047c2c6847e82ff05fc6e881650aee36ac6d48be71ba5118e555847c83bb07745cc40db81b62e4a145c9f30ebd0236380808c83370a2c0cd402980522e5a1b0c9350f190aa61b08b8e835b06b4154445f8eee2e4a103c207173505664818158886f10dc5ce4195832a2e42147c409051d1176182878488a31aa45c7444d8e9e2e6221ec6a3173110ee32d8b98849b09345ce41eb83d62e621a8c35117210c6618c84d087d31e843b34313881e0c4a1f3c90908bd0a6e132829a87c3007400c815e877f008c00f815e87431d0408f4287850e14c43dc87bf07410ee654d82c88763010c07441bd837a2e4a1d7c723054a2b941ae43a38e462cd457483a684bb09745ce4399965e14b21c2cb0b16222ea21bac82303090d5e2a4835686e32a7411742ad9722163430282ac81e7062c5c940e581ca03cc44e436d862a07a21b1c9030a290d862428569023909be1378b9686af36f45ca8b931b520d0c36b434d966a2ca41d342e395961922162c2c505c50ca64e88254860f07f40af42fb80a2160216fc7e30fe20c1a0eec30703b90b5614882710052054412242c785561df215ece011c36143215acb9b15961a0a157c2a30d6d0aa632782ed1b8e1b8470182af0e06066a14bca9d150d029e05080a707110a362a8842885170ba43a9427f9d7e0ca2132c3e1171d081e20483a283ff2754348415f9ba2374c0af8b9306862e5410381fe84bb1c841b6421d90721a1a0cdc64f05da371c37081b504ca19c46fc8b9705d2066c33f83be842317cc7dc420b8af215b20ddc53f0c39) (ReplayFast.packedGroup 6 0x160a2cdc2070b05153e388854f05ed0c1623583048757166c1d545ab9f7616aa108cfa31f2e3e9c7de82110c55125620484948c9f193c08f447b96ae11ea0ccc199078d11ee4ec847a89e3215c4738ab109e1195e01585708c9f19f412945e1891e01a413e41639536058a2efc53503ad165e4fa8a86851b1c1c2a641f58cba0a320f4c5971721031e063874480ab2e540fa805503d1046e6fc8da91c1a0ef45c98b970236060a2c6c3170a950b16162811c834737e46d482af1c022e4c17b81a3172e18b40fe8df9172e17843168509010515ee39182170af510ae42b842a847b15c411e8f950c563e9c1f183270b1906963b485df03490936581824c81f703ec78c45ab8b5618aa13ecdf907fa157c16d85090ca108f67dd827d04790f4676983d08847108c212827d1f450f1e17683c68c9b34dc6938198895b276c256439b9f860e6a0b7c16f0245192632482ae85d73f0c175464787ba12ca315c2f50c8d17ee16d85fb0b8516ae35e802b0c5511867c8851084872e4c12185ab08c1142e42b850a8c8f0944323423d9f463ef47d3823c88f71fb423d438f958e0e3a325ca3b017d0e6641c83988c93153c2cf464786b2068229ccf2d0a721b220ccc1470a9e06621cdc3e51f76191c0d041ef9726036c33281ef0735191e17583588b073b4c193840287c70f8c7dc44238b06108a2a6cf331e911066798841887eb3cc47a443d587aa0fd21b5c36b07e90fce1ea83f28017002c1f9442786d60fca1f2cfef084d09467f7825086b33fbc1f2409981320d621fdc97f07f50e261c48b9885ef10c417b432980da0ca2018c54d00610bfe17f81c488630abc218464193b6087224dcaa1093506660cc86e08c771dec3bc875686432e444ed8b9907ce0c842448857032a0e84302866305561aaa205c23f08150cee1a2833b079113265c885e706a112b625684c889570c6408b408f811e133c2554117973610e408b811c82c320b4471816083a700fc21a816f03a5189675f8ed3064e1cda223cfb31f6a1474223861c879b38341e640838a3e188c041427793e609da215cac70db90716769874b085501d60e280750241165e3f5859681f73b2476d80fa87a30c9c1e846139c461e74710453980d201ac2b9442b864e1cd2126c42b0499020e29c815e80f7020c03d889683a73ecc7da803f0abe299c29941cb8812074a0e4c1cb039112de25b8b908c230efc30e45f18922102408244ed826a13b2190c5f113ea2e641908b908713172c48483888be32e6458b87150cc62e44190c4890be104160c58320810b0aac0824033810a00ca07ccb93153a19ac07c86ba87732e4c6d4851f077104e609c86b08bab0c540a186cb03d10d561aa8f18872b371c2ea4171973620e455e8395018a05c21b8c9e906e1183e78887348b031b6c2c0460d95360aac54342ff8e960bfa178cec705e117c62c784e686830d0438844e597361394389458d8d6606e2178c55b05e10c2676381c10ab60c22026c0cb00990ce64838afa865f2e54372832e847b08f47ca42ff8e6a0ce42c640a98152098c316420b97262aa42f8852f0416048a078cb8f05fe03c41c680430eb1173e32185ce876f0edc7a745fb8b52057a03ac1f500aa01d228bc5171bf20af229fcec70a7d17d65c9852f024615e41bb45f384ca0f121ccc9db07310bce76482f28bc70c341ee85d08ba72e6c1c08c0b06f5174629380328b6b2e444ea8607096f1fac2fd44359f66299c7da432188f20c821e3c2af04be36aa1dcc73905b50c3e6de85b486133d1c79882f18e6a16341ed8eda8157230445a88a08143028405582d8855f0bc4370868b0c1e16ba111c5e70b7d03a6042854d01d22e5c5c8822313ea27cc37d4223861a02142a683b881d30c340748b930ace02142a6812710b60a2c18540e98ace0f74020843e810b0c24242856707ba0abc5c98041010a022414880e8815317d45cb408597320c0c18781d90bc62e6c28084350be62d741ee8309090a2d841e389dd074e104c2e98567024e216c5c88b97010a2e442448b970b1e047c3318714810b179c25b8351010a2e5c0348071015217441114085810a19a438a408589121c5410086630109088e3d982228beb0cdc31645f38bc62e6c2808435061e076418685f3172e2e644838b09025d17ce1d3841315360b22157c30d0a4a10d42f18b9b0a02159c18781d9024e0ac41d38413173204f41578661054a1c52157cb91055e15d408f45e3861a27a455e87608bc31c4431682930bbf098c2db423d847a00ac7a145d58dc2153c0a345c385b6153c1de45c18bba19ea1c5cb99162e0e2a1fdc9830dd60fea277cb93155213ba10fc21f172516fe4ed80be8b73208c50d44ef8aea13ba1ffc9d107fd0e0e3ce83828b6f383416d428d851a047a0a3c1470dc21a2c30787388b6b14ac6e3868b04be36ac39c45ab8aea0aaa1e7c431068236ac1a183cf1b51081e1b58206833314ac0cc458d9dee1a322c0cef70e59101677b840480471754011455b8baa3b82250c4a1004514fe2508ee0834b38b40d242939c5a0a4a0bfc17f1c09002e0bf800a82cb0594702446582ca381a1eac16500150bde1ea82f6877b0f541de443187aa380a178c64f05e10bb632782ec828f051c17842fb955214fa143c2fb172102a60548286835b07dc232419b835a066a194c0730651))))) (q (q (q (ReplayFast.packedGroup 6 0x2e5c0c5804108f2149c0c3817303b206cc301409586ba0e9c5c882a5166a0dc42ee80be8077026c5cd803b1726029201dc09b17360294190803b173a026c5cd85270b8a2e6404a8909120a242c18080a3074d025601d8095173a2e5c55485271732208c04e84770b8a0a9404b887b112a221c1168831014e261422685590c720e9c1b280ad05320dcc330811f0b222b1c17e40ad855204a408f8591158e0bf2053c22d10562aa435c84a90245025e5548b9910460f741688503050603bc297820b05320e5c066809707621ae42408376814b2e742f888570a6d028e59a8224813b0a9416a8b99120626f40ac80ad05a22d3c5ac83410261026e2538b90807700ec5ce8415082e130c2f183f480772e742048b9b1596105420b84850826149c2e282811072096418a858b01360da425e84e5173200ec58e8b2b03ae2e4c0b081e70246029c05180a504662c4408a887b138a133204dcb9d0bc60ac41ff81b5015902565ce8527075a0d742e28ac7173a2e641b48b3510ae12bc2a180950a021fa4251809b0e3e17940c8409b8cee01bc5ce87e90136164413a81cf07c5026e5cc82ab03e9025642b8b99166a2e6c41c84bf091608740b8897b1102221c47382670136025404e8a7f0ad61f04141811305bd17164ed8b908ab32cd42ac44a59722176c25287828957059c25545bd9e4a0cd4360452d8bfa2e4219ccb990e422ca45818b5d13e20ce222ccb910bb611643c1422b955208aa084cb910c0e042227fc9dd13a20c92115c5790455059e1908167172d12960578260892f07dc30c811e88ef2e3c00680130192125a1fac2d517322d840ac41099722030c08443bb955207941fa83ba873b00d41d042d197322604168423384662e6216ac6071721035616a8b96819f2e543f486770f260b6406a80cf073a29b450d4453831e032c2a0413788ee04da200cb61080110ee59785c506991006200890317311006200852d137a2e62200c607172100a600c801f004200a216ec41305b909765ce89f104b90fee0bf8395057902b61528401015a10ea1edc5e703ae16f21dcc0bb05710a4e1d8889c84a30c846fc8d37061e12c412882930a320ee21eac2930c5a06ec1de42c79e1e1ba4769832708c105ae69b816a82b724244118a9b124e0cf4163407980b601e203dc15b00f61322135cb910bce0fbc2d68190806300c4356848683ff242448280d18c92016c32180d080cf0da448184b28037019c00d40d1894a06b2063c831044503162f381ff0bda25da05ec0c701a229d413580c5017a286a112cb910bce0f54156822483e32cbc0f8808687ab2e442f382ad010d0a06209840905021a121d4c58f0b590e7e27f84f7054a107c1d48b350bce19dc3c987630efd0e0e229852f024619e41c1437b8cc207321afc9bd032d0d063e8820a834b37e46d4857717260d0c2cf81a50b5e0d020d2cdf902fe36a42bb8b930686167c15e8b970b5e069219bc9c507090aee47188b1115622dc12a8985057509765ce8b2904b90c1e0a28a9d14390bd6134837a8567059415e8569060e167a110c26504422e62128cd37172237e45cb80a90c5a0b5c0ddc61303750886411839e83d72d741af41dd87aa0fcc19b8df902c9067e32a819e83430bfc1ed8734833f094428881a08263208c481885513a207ac31e822103ba25fc1fd8ab9154604c42b1874880fb2e445ca858700fa067a10fcb95158e122415941a185ea0682042cb93162e17e454e8085043d16de205872f083a0704210865507ca01240d0c3590267068429481328b572e44303810880f301e42e74537972a2b1c5c88537056516062e085468a9f3c3c37481b10b06024c0e284d5038206bc16d86511f22153a118c23102df14cc0b745439056150a29acb950dca14d22b8c41d1e1e0bfc36786c90335153e78786e9038a03ec0cd454d972a1fe42ce85de8a731af42d543f58af21bd213dcf0f05e214847878b9909aa0fd429c827a89d31ce40544107972615e4083449d866a1cba202c627143505ae16b816a877334dc6d48739077205ae69b8b9105b618440b543e38be22e4a0b1c64302c5046631681190151002e0bf800a81530d0405485b705250f1e5ca8abf0bad0b960e081b705c90c2632a862d06110e6e27483d086ab3b4c31583270ae105c60b8849c84d709ac5ca42f385e60d5207dced301f50a3632285210b021064146841d1e22108419a854c851b1b24202828d078d0b960d7839a847710942a782eb05ca068411d8f9107c51926155864885eb3edc17a44059e4a1012324c5ad0c9d0b1e16381cc8ae3024c23043c7883a10841e3439b884a0e6a230c4310e6a13540e081af0d9e1b247968571036e10941f284610341170e32a80488ab72e546df855a88c30d6423082ea8ab714640c1454d89aa0f1e1f281c103421954024835883373cb42a681c10caa108c1f281a106b20bac32b851082f3066c1748ec902f10e561768649078d0c3e187852b07290bae7de82ea85eb3ef417a42519f760942024cfbb05d5011e02480468a9f3e5c7d344319d92156a11dcfc304750f967e183e485cb3f0c17244198eba1062202c405083108fe11f8418880f1d74203428988620a221d8c3b1171d00ce1ee803282c727a40b1424d849a2e7224dc49b172505ae2e1816a879f06646df82d7079e153c5ca462b8362) (ReplayFast.packedGroup 6 0x7040cd86550d92012429086bd098a003a033c9db064e3b4c7878b99172e07f46fc8e0d06d60d8c71b8f4f0d7e3e8c79285a9005604ac061838f1b7e05fc2b48d270dd20e5431584b1012618b40fa865100cd0b7e5cc882315362e3c148809103ee0b3c09a835a81930764064811c80532e5c10b802885a7349c0334045808a2e5a116c5210d920bfc11642d19b7e0e52134c61f05c619042ee81e4846b08d427a8101064903864ee855c81672e442f382ad0fd2006c05f81cd01c209aa053c4ed0b6101565c9818b093e04fc1908b97153617c409b811506321004293831703b20c9405380ff0a8a27741f683f117221c8c36a84f904d215ec3f5800105ce0c4c0f985d5104a08d406686010c0a07dc5cc81970556089405982d100f601541dc42d18e46127c1908b97064a2e444ee85e70af6192c088426d8fd6179c13642cf871a1b4a163c9db17210aee24b8b908563101c20c83350c1d0a0e6d48b93055e16bc14140d381a600ac17c4207840e0c9c20142a98b0a0122151c5f700910a365b08159173106fe4c18b1f0ead053e5c98291029e06fa0bbc7eb02ed04de5c783df026d03265c780c9059d077e0ef8b90850712c408c41df8a462e62042c06100ca02120b8c17103bd0a064de85f284db2cd42808782844312ac5c741cb9b7e0fea0b5c3dd0441019e0b58b8e8067019c2dd4015827e072a009c013002a0d9c019401b80b6006a119c43b046500ee01d8b8e826f146c09b425d863e114a074c0e9171d096610b833909f5094e2238b8e849b120c5c7421186d20d5a0f3cb9113b61c3c1a841619192232c13a4153916a0aea097c6290dba12240fb80350545023604689cd04d9044617a837e820304041b28205173200440f54101825e009e0088b9107320ecc0b083b7004e004408080cd171e12145cd8fa3019610e40888b910bce1fac0948b991046276c188821f0912232c2c78169027e047c2df89791726084c59a86371286079c0a9410197362e3c69b8b9117320cd42428f251c6e3c3c06683b700223afc1088027171e032c5cd84391722179c2428b99019a00441cb89db06222e5425b8621119622dc4618169093e04fc2df85c112f22e4c59a812302022a841be8a6b0cce16e2108ced3072e276c1888327172a36fc0bf8267096e163c190813f061e06ac6fc8da908060af439c80930dd2189426a81c105a62e6c09f8b93064237e45cc89db0c423e8c0948f0f0912047c2d683b5046e157c05484210a421b242de8f91033d079e3338a6b0a1904460948b8f00760e5c5ca813f172636a471b8d37072e36fc187817f064237e415e86e90e722e444ed84b7173218842ca847b0622163c13383351e4a3c3c4118489023e16b46938035076a15b40888123046e1f4433380a90422079c7068183083e10bc2b1850c83271bcc099c4210e6a077c26a81330382170c12c41758fa61152024c42103be01240b8c259026504fe190813f172d05860978365171e121410c8b97064104be008853104b903d610c81d880230da41ab400d8022179c1b4800d17262e640048b950a2603d405f89770a5e23242a640d79f2216f40cf404b93ba269c1e24011973205c40068b9300122e543f485310aca29d45c8859d13b614d4129400d9732242c006804b061a2e443f5801106ce0c1425e8b9b08a60c6418a84c08023104c06b856e801b11745ca84011722179c5cc890b00220034093847713b60ab4126400d801a11745ca87e9061a2e4423c811d08d6064c094854b053a2e6c2f5817513d2047c27185c904250046485836502c204ba006c40107ba0c34006801108a6032c0c983470789099e6df832109b505fe6df83211bf205fa12cc33906b100ee19c803a84a70f6c5ce419f8672067a11ec339058d08ce5948b9c845b0ce42db41eb83d62e7210ec3390ae1084619c854e841b0ce429c420386720b920fac33908c1079e19c835483c30ce410841df86720f920e7c3390519066e19c819a83930ce411e41b58a4a2e720c3c3390a2904be0978b9c83030ce42434173867210da0b8c907173905865818b9c82630ce4317412d86720e9208ac3390b31044e19c81de81ff0ce40c040ed86720eb2071c339074d035e5948b9c815b27c45ce40a786720d72052c3390405028e19c81e0813326140eb8547025a112204ac71f013203b42b6405d8b1e16b425280c3024500ee5ce805d0076171404a8b9906d22e4c42b84bf110e215c41c80ff04660eea01dcb9d0a4e01742e2809517260c3401d8b950c662a845cc836506d20c845cb83f508ee0f745cd84090a761224199882301462e642448b9d173610245c98129081a2e4419e80a5054a107c04b83ac814b04a45cc882309120c1c53f81f7067a00d408f40a3823a12140928433062a026c5c88489054a107c1d68b350c4216b426480c30e1d026e2d681e9098e27d41294097966a1fac135405d812a2e4c5ce852707ea11dc18683dd07860f2c5c880cd0196277419e82a1173217341d382a5166a208c55480971552208c59a8b91067a277402e883901c6035a04bcb9b03c212dc2f387eb0446132c3d48831024616b422c4095973a00ec5ca85f1173611e40c58abd06422e5c14880410a4e0fd423b85c51072083418a843305422e640828857104612fc222888b012e02540ec81c908b5025e2f88b9b0642)) (q (ReplayFast.packedGroup 6 0x38dc0a5802f1732208c3918031042e38340148da90aee007c01e8df902ca15a43748219043600d45b08f4f0a521afc7d18b93153a00640cb84f30782277403d8d37028e168c07240459da6142c193855f055e168c0e7403d806a2d345ab8b99104600a45c98a9d0fa62c5c12181ef071100c60148b93010a2e62017c02f09122e62017c0350a522e6441180291726060415280310052007c5c98a9d17322e3c048802f0532011471b80291b5215dc01a85291a4e0abc2328b93005e1f4c6fc82bd0dd20a645c7809116c23d3c35f8fa3029616a45cc803d1a6e143c0d1841301ca044c706404590ae03c2018cb970fa613bc31f826f048500be01180350a523c3c71b8ebf005236a42bb8181054a0abc23283f30356007c7928b611e9e2d345ab86bf1f462e64411814b17262a747c8802b0256117c06d802f0a5206045cc8823171e29f4018886506f60612018c339006100be24d855f024600bc20981131c1a145c37484a1026a024c6fc841d09620c24024402f854a2e644118a9d030a1b1c33080fd01ee227427085750536073412a401f9732208c0148b931a4e017c39180851a4e017c391802300522e3c5c8824d01962f4406680350a522e4c00f8019012203fc10c8bed02ee0a643d987d30bce09b4022815502ae011c01780e6810b2e5c28287d3025d017e71b80291b5215dc69b814708ca16a414486e917220934066803516c23d3c29486bf1f46052c5c981131c1a05d40d180e4807f16a417b8d36806b00d40148b9304ee18a419e87a2806b008c71b8ebf005236a42bb8d39028e11941f981ab006a3d3c35f8fa31f222e4c2d4802b02562e6428583270abe349c14483210dd2068c79284a10a7e0ac420e80490caa070426a82f11e1d00d60118b99104600a45c98a9d02f226f443082a70b2e04e44ea8b908047008c294802917260c2c4f9862917221e8c0fb803510de0a2a011cd3700be00fc71b802280bf00a45c9812b173202143e984ef162e03e45c889f509cd00fe0148da90aee051c2328df9057a38dc374402380461afc7d1402380522e4c54e8b99171e041c0118f4f16c20c844818b9703320a540538b910b6a040412683f90b4e21ac4ea87eb0bce0e8c089805f01621e4c1b0897680470c840a580e51e1e349c6fc86bf1c1a2e5c1398217171e02447c88f25005600a46d48577028e11941f9815d0046024c20e8b930b5204ac00c8b9901763e44792802b005236a42bb814708ca0fcc0ae8023012610745c98a9d0b5204ac311806d1b7e0ba421881a109aa0aa401f843500522e4c2bc806b153a04ac5cc885703ca11ec37a89c7138a02343b740bb8abe012432a81c109aa07140d0843110ae122405d82bf13ea0e845c88601072d02ee5c783dd1732208c7068501172a36fc0b6849f05d2147c11b834b03ca0ca44158393172202ec4ed831b070218841268011067506667a78b6102f300a45c9860b0c1226cc14b41078b5200a41908d27034501b60368b93020e082c14c856082971a840fe8b9681cb3c3c79280291b5216a40158b991046052c0e084d5034210c432881351bf203920a5cf911e4a00ac0148da90aee051c23283f302ba008c049841d17262a742d4812b00322e6432a804908463ecc7da851d07fa1af40b88a690ae615e417585f90a2237e42de86c91a4e05e46df85f514260afa09ac02917262e645c887d307ce04be58b824281cb349c1de4067861604bc3148a7303ee0e72021cb9704822fb4125402f826a0982016c7eb173212240fb869e80532e445cc80290b7608140f5402986422e5c6fc8b8f173200a45e880cd005a208c54d87eb171e0a440488021003e1a7c0178021003e2e3c42b869f062222dc26c866f113900be26c85a0805b34dc29581651e1e3e445c7809103fa179c3f58b9906c638dc7a786bf1f4616a4015812b0042007c769832713b6087c34f83970c9a14f426c82bd040e157c3748d270b420f3c75f862d045900a65cc8b8f172e0244148802917da179c3f5802d007a04d428789f513e607dc130402d971e2e5c0488b9905222a6c42b80f080532e642448a9b00ce14a442b8597173230144118b8f172e0a4401480910bce1fac35f8b9b004200640fb80e500b21b742a982dd053a1c8c0168247005e02941678285166a2f4416c80e70286010c0d4819d029606b41b640e59536019c29488570b2e07dc3f585ad0f81019e42b8b9703fa2e3c14880291c1a37e40338b990336024410786bf1736060410d84f31a6e14ac0b2856906d638dc37481b10d361c8c7878a9b0bce1fac0958021003e06645e880cd049a14f41ad854509b2030c05f80e70b42048c02180e483333e445c78b97052202445cc83631e9e1afc7d18f250b5200ac095801908a2065c75f84930942157c049841d009219540e084d505e2168c693819883372e3c5cb8091041e0764033831902022e542f387eb1732215c4ed8489088219f416f406795362e3c5cb8091041e179c3f58b990256215c4ed847b0912019c108810103b218840df812505be018c2cb865d09ae2d340918ab102de16241a74067864e215c7698f0f1732208c7c88b9703fa37e45c78291005238341b58091041e0d8c71b8f4f0d7e3e8c5cd8f25005600640c087230436019c2a28413081e1d842be8ac71d7e072c0d586e90806189404984d5083a) (q (ReplayFast.packedGroup 6 0x1343f48b8f080211ac318814d0c861634059829f10460e7c003808b03ae271c03f4085972614bc2a68b9315662b1430d820a80ff161c03f83aa80bb1024293805c801b276c006406b8186014c08080110036179c02383170a4e2e6402687e9171e01ac02980470812149c042801b1506217c1fb408580ba2e645c783dd00a6004413285e7018612340eb875680d703142f781d7017e0fbc03f84bb099e161c06f838703aa0034047405d95562a842c6818d1725014e00d85e7008e0c5c2938b99009a1fa45c7869b017e014c29384090e3e0ebc5cc85e7008e0c5c5c785270d3602fc00d804d0fd202cc1568225039a037406f8977019e075c08785ab0b0e01fc06681d502d612ca029c2ad039a09ac0c881090a5a037406f858700fe12ec26780cd03aa191c44e404d97320c845cb80470a4e2e3c0048b9308020c645c88053008e0c5c2938b8f08120a8425e8b9b024e0c9434d8b2f0099014e15a8055027e2fb40ec823300b9013607088350449011e0238b9317322e441cb86050c021224324404780a6077c5cd8b99027e208c42b806b06ce10b4563804d17222604415804680d7077c5cd84090a4e2e641908b9701fe2cd402ecb91072e006c06381f680a72e6410f4051819a0e5a023c8e30b660e4a022c6551bf238342588335172e3c9408c85210d9216f4796819f04fa0722021c0cd17a208d201fcb950fde089c1e385ac80570b4c328402783a2152200ec01d1732087a010cfa30842035a00eca9b06422e5c0ef8b9b0812124401f8027063a0c7c293846d061a2e3c5cc8823008a00ac0d98047019217a42168089090a0d3442d80050042174c0a182d9003a036402182911726078c09181d701421d5c15b815b1721010e2f482d91046017409181d7014202bc15b89c905360a4c05f88a906a100760ef8b9b0812124401f8321172e009c236852700560d3418e831f061a2e3c5cc8823008a06cc02380c90bd200842e9814305b210b4044848510b600742bf80510522010c02983e880bb208c029402186422e5c0ef8b9b0812124401f80270a4e11b45cc8823008a00ac0d98047085a049c42d8021003a189c512828a80a723a424689c9052501461908b971732077c5cd8409092200fc013830d063a0c7c411846d0a4e00ac0d98a1b144a02dc0228047019217a41a6885b1726078c33381d70eae073419e8b90808f2e6c2488021003a10340b481450ba62a6c202402b9732077c5cd8409092200fc013830d063e208c42d81d9153604fc5c981e30055011641d81df17360c845cb85270812124401f802708da0c7c5cc8045027e07641a68223172101161908b971732077c5cd8409092200fc013830d104620ec236885b0a4e2e4c54e81e31722088c015834c807f07ec028831a804f011c5c78321172e2e640028053172600fc1b280271722179c015806b0a1616241ee803b03ce00e407a403f8642014c5c98b9703be2e6c2488409171e2e64022852701fe2cd45c884ff153a00143f580c7007e088c41d80c70fd6179c010801d07ba2724411833d045616b4043819102220734313866101720ae201fc3c3019a12dc02e819480570c845cb81df008e2e3c5cc84891722179c4ed8365004e01147a780050a4e00ac1ee803b01ea04942198039062a01ea015cf25003a00ac71b83211bf236a42bb8165055e0af43748f0f1c1a12c45cb86c50c5a071426a859b012607040d78ed31f460c9c75f85210d923cb47c8803e80f707a402fc65d03cd014e010801d0dce38340238ed306422e5c0ef8b9b1e4a10247d18f0f171e2e646fc80451e9e00ac19380050a4e38dc09b88230be211c442b8f911d7e11cc02680ff00a613e427e84c508ea1b141b582ed03560594201856901261ba420e8625084213540e0819f0b7a1b24290862d09621932029cb9103be2e6c204852706422e5c07f84fd09f22cd45c784ff173212442448857153611c409f85f1026e011c02282231076014c3f585e7091211ec411818b06422e5c4e483d309be1c34249829f03e6239c47288a71152071c00383850c6a15fc4fa879303ee12b40eb824e80a717441e182c3019a014c0ca83a9022101360ef8b9b091211ec0c58857153604fc1908b97171e08441b2802703b204942a0803717220c544ed85e709e213240f481bf0cba27d40f3816f162205aa023c321172e077c5cd8409171e2e642938317001212545c98319027e076427f80ff17222cd42f380bf119622ac18884df019a0d7a022c2d5051900fe00e8655084a083201ec33f01d500d669b8b910ca206ec08d4031882a12640048105172500a62b38028805f00bc5b0860b0c120aac54d82c8805f2d840ac8b98805310e41624023881e10e40c4804c803f0cd4205401980522e4c0da80190d7e2e6a00cc02917262a745cc8823006a2d5c5a680190422007c3e98b170486172c0f7838a803f38dc0148da90aee37e40b2802f057a1ba4011802917262e64285803516c23d3c7c88f2500463c3c0158ebf1c6e00a46d485771bf2059421381ab0942024c20e86bf1f46052c095855f009219540e084d505e218b400f402f9b520aba00fcd27007d0066792803516c23d3c29480231c6e1afc7d18b9910463afc0a58f91005236a42bb8b930256006401787230062085c70681dd035600f46fc81650ad21ba425080450046) (ReplayFast.packedGroup 6 0xbc7a78e370b360af404986e9083a071415140099b522e4c1908df91c6e2e4469b830f0e7202a41df851f1a4e18740d140078826000454d82c880071afc000c00908d2077c000800706422e5c10b803b064e3afc5cc83351e1e37e47698f250012149c71b8b9b0262028c18082a51f2218cc0c68b951b7a2e4c6d4809d034a002c1a185771e9e05742c1862504be16bc04984d5015210740e085210d92142c09e80210abe2e4422680d08003000c008800700022e6c2808527081203fc5cb8320800700045cd80070a02102418b8009003a149c5c78321172e085c09880ff17320a94319818d172a2e4c54e800f001a000c1388b91065e050c02785e7107604043bd897113ba01a4411828101de01b2007c32100022e6c2048527000e14045cb8b99001203fc319818d17262a7409882a51722208c05e400d8642001c0008b9b0a02149c2048b9701fe04041908009000e00045cd85010a4e10245cb80ff0c662e5409882a51732075c5c7833f062e2e443f785ef04aa03143bd816080032e44000802b172a2e4c00780110fde2e64006806f00e2276c013400d80022e4c0158b950fde07445cc800d054a0dc2006c00100562e545c9800f002200243f781d1001a001c5cb8217173200d45c78245003601dc59a8030801b2e641f3843d0019003e5cc802b00022e545c98b9100121fbc0e88527000e027c5cb821708d22a744f481b301fe08bc2ee8640801b2e4c277845705f50006004846900562e545c887ef000200540f640018a4e0024015818d172a2afc003812d054a010c0008b910fde07dc03e800f00562e54004818d17221fbc2938317157e010c00081f700fa001c09682a51732063c00640438a4e00245cc8007031a00ac5c88b95157e063c22580e308d6049c5ca826908fa154201ac035172e05145cc8b1710462a6c301403593d200d201fc5770b3e38dc2d780a8806b001c10b8b99001205142938035014604c40c68375172500d601582b5172900c623480ec805700240798b98803701cc33383828013001c00e8527171e2e640ef8b9b0812140400d83210886185c0b68b97042e096409880ff06020a94275836706ca00240ef8b9b0812149c003850100360c845cb80ff06ca0d9c09882a51732085c1808617107605b4221885b061a0c7c0a48215058e2e4454d88230afe2e4c2628580801314ec55580570012059c11082910be2085424282c702f62e4412e803705de179c18a817d0fd60d445cc882310ae096c04780988013001c1908b97042e00745c98009007605ec23182e105dd009669383e1030604046d482910049006e5cc821e802b164c5ca400f973224244f484f7089a155a006ca9b104627a41b78b8f09ee1b1c329874d0aae29342ee800d06de016c2148163169a14ca006c10b025202d419181d9169a1a6c11840078062001c5ca8321172e102400a8bed171e006c02a8b99000e2e5419a8f0f06422e5c7928e3704ce003475f81ab1bf238340e586e90942024c1fa8f4f1f22107400a801b001e0bc426a81c103be3e8c32a84231b56149c00e8dbf00561464193840917da3b4c29086c90b7a07840dc83d7006a09fa018c1df1735006e2938007172a0c845cb8015003a36fc0068b9907ea3d3c19a8f0f03be3e8c71b8df903961ba479282671d7e06ac25080931f221074193840917da2e3c004850b1da6189469384d5072a070432a8423008a2e444ed85e700361b6416b8d3680573c941908df9172e383471b8b931b5200c4004850b038a3b4c269802a806b16bc6fc8b9717220b6c4ed85e70ca2006c19540319c6e0a0a015c3271d7e3e4432a8423055e16bc022401597222e642938031000e0c846fc8e0d1b7e34dc18784b1002a077c7698e3704ce003475f81ab064e100c5cb8f2517323c3c0e586e90c4a08fc19a84d507ea3d3c0e081af1f223e8c32a8423003a149c5c7832b0db218b429086c90b7a07840cf81b90a3a0f5c015827e8063179c4ed8621099600441194015800e2e545cc83f5001a149c5c7831700122e4c18c8823002a077c5cd813f03b22e4427f834d0fd6179c05f88cb1156010c1af8140802b001c5ca8b8f173200245c9831907ea149c1908b97062e003420b8409082a12f41508b9b090a032419281271722215c0e1835f0fd617a44ee807903e100365cc8007172a3c941908df9172e05fc6df8e0d003a149c71b8b8f066a003401d81df07ea17145f6821b1e1e2e6c7d18f4f002a10245c88d37172636a42f3852b061e1ce469382b30b3612c42fd81190dd2024c01a81c501f613540e081af0b7a06dc21281e103720f5c00d832b0db20e6a00dc621099600442a2400d861a0c845cb8527171e00240188b93029e1214200831903b5001e023804d1732001c59a8b2f06422e5c5cd84090a4e03fc0808011062e1fa45c783f5158e00340a1804f068a12d41e2826502a6137a006c7e904ea164c5c84007800e2e5c1904007800e01345c885e7173617ac01f40079722014c008801b0bce011c2938409173201343f48b8f00d61c8c38f800d00ba001c1328643092601fc204852714ea0e7c0eb875680ff01fc060873f073d01fe0eb8756800f011c0298b8f0a4e01ac391800d00ba05cc38f804d02020d941b38011062e2e640628985130225fc4c18085173226142938047062e17bc00d85e70812)))) (q (q (ReplayFast.packedGroup 6 0x3c01f853e802300045cc8b57169a14a40028f0f1e4a0cd471b8ebf0026099c0d5817f172a0c846fc800d057a1ba425080930912215c00a8dbf10462a6c35f8fa3000600bc7a78063025227d433084d70596234c46480ab138a002c6d485af01520bc426a80110b7a0bcc5c885ad04460de4198877b0799002e5cc8003171e0c640ec835f019a0c42002c00117320024244801500262e544118a9b000600646e88dd30a32057c2aa81f917260014311808306961c240058b57002e018c4fa866109ae02ac08682cc802f208c0e6811f04f20cdc226400b90ae2e6410486290c1a169446481cd0bb225e2004ce37002605fc1908df900360af43748f911e1e004c1908df91c6e3afc13381ab00022e6419a8f250d7e3e8c0178f4f09421914049841d001e002c037800905a202a42338d27002d006e6df8394802f36fc16b8d36802b2194030805900b60e82009c001057e27d45cc8489172207dc1cb4011800200bc7a781c1035e06dc7c885110035003e00086bf1f46000c0178f4f0032123c0c9400b800200bc7a783fd064e04ca004cebf0a423c9400086bf1f4600bc7a78f0f04f6161400086bf1f46000c0178f4f0092006c7d98fb50a3a14441f580d280072e44000800b0d7e3e8c7878009064237e471b800f1b5615dc0b2859b17320cd400185170dd2189420583271d7e1fac00a8b4d0a5211ec5c98ed3005e3d3c69b8011001e2e4c0008b990006087c28c8d3700161afc7d18f0f00120c846fc8e371b5615dc0b2859b066a145c374862508162a6c42b83271d7e179c4ed87eb002a2d34294848908f638342588b971da600bc7a78b8f0c0a18040fb8d2709ae19741ea8ac70a4236fc364849d038206bc0098ac71b7e2ac41938ebf064237e47698b990c2a22cc6a784df0ab6271413f833107b2069c0db823a8027132404781d30402080c233850907a20f62008c3970d3e004c0e985210d9212742de82028017179c4ed80150a5200045cc8489171e0c845cb800f172600bc1ee8041001603340fb843f025219742b3872907860044310821f0df2079a005c0150a522e6419a800f1b562e4c00483211bf238dc69b8397002636fc39c800a802b2e440008b990912215c54d80170b2e07da005c3211bf2003c6d5857702ca00245cc8f911e4a148c7d180150015005e3f58b9909121f0438e871f0741003e000800f0a52001a007cd27172200045cc847b0912276c2f3801d158e164c0078021002e215c19e81ff09e209242d681bf11ca137423f401d9722000c5cc85231736007c1908df905da059400e80091c1a38dc5c78b951b7e34dc12882d704a63e4400540218c0a1804324401f803a2e6419a8f251e1e00241908df91c6e0bb40b2859b0006145c3748b971c1a12c408c81c5081600040178f4f09aa07040d7801500923e4432a401d80423e8a00acf0f00120c846fc8e3702ca166c00185170dd207142058e0d000200bc7a780190bc208f2004cb91000200245cc87eb072a36fc56385930912276c2f38857058227d40fb8352801336ac157400380021afc00a801d1b7e2e541908df91c6e2e3c00f800900022e644118a9b10ae0c845cb8b9b1f2200bc7a783351e1e3c9400a817f1bf238dc244801d0b36024c20e8003083e3e8c15e86e91b7e2e5410b80190b5e2e446d48dab13b6059c19e85ad00462e6418081cd0a5218a2011c023173212244c2844d0c760aac2834023891e012432a81c109aa189407480230a52165c3d1402382ce2e3c0c386f90135002605485190011008600086be803f0c845cd8f91000200bc7a78b99066a3c3c792801502fe37e471b801d0b36024c20e8fa3057a1ba400c800b07fa1b9c24781c509aa070432a801b0a2216f478780fb00022e644c28b8f08ce0c845cb8003083e085c00a8dbf1da638dc19388230d92148475f83dd1a4e34dc0c18dab000e14a408983010c72009200ecdbf0729006e21282eb02e100565c780510fd20c845cb821700021afc5cd8b99000600542948301022a04f41528ac717220e5c26889db03ee18042f386050c4204a433e865d0c92061c14381d70bfe2e4c01b803c802b00042154013972a36fc28c84e8801f0c2c31486dd13e621bc3d14007973212240338b9080070c845cb800317363e44000802f1e9e2e647698411000e03a41938e371d7e104c3b08ac704ce06ac2018f0f1bf205fc00682bd0dd2189400f841d1f46098c00c8d271e4a0cd426a81c10caa0124212848f02e2119c17585110b7a1b24290862d079e34da006cdbf0729001e20980010ec22b1c6df83950642000c5cd8f91000200bc7a78b991da6001c1938e371d7e104c3b08ac704ce06ac2018f0f1bf205fc15e86e90c4a007c20e8dbf172a3e8c00c8f25066a13540e08655009210941fe86e702e20bac28885bd0d921484054800d049a104c5cb821717322e3c148802306ce022404082570a1d00366d4841a800f104c00082bf00022e641908003171e00bc0038529066a3c947c88fa31e1e37e47698f4f003238dc6df817f001a2e540008b9906422e5c0018b9b171e00bc00385290912093420881db007204941ee83c30972004c02582170046113c5c880d5062a00142f3807a801b36a40048d37061e166c15e800b01261ba41fe848f064e119c10e8d2705d1002e0008b99066a3c9478783211bf2) (ReplayFast.packedGroup 4 0x40178003171e00141ee84b306062e64244836506ce00cc5c885ef06422e5c15d8129023a00e45c885e70c42017a004c001005e000c5c7800507ba12cc5cd800b17260c0c1e2834506922e642448033172217bc20989f5055600b40fb871f0bca084c3108009022202542ff88cb14d6199c1c8825480170d941b38003171e04fc237400580022e642448a9b10ae00142cb8009000600045cc8489002a2a6c42b80050b2e047c0e688cb11a222dc12a84df1272084c5c84009972207dc1884005800200540098b951732208c54d86bf1736000c2948005172604fc004806309ae234c055800a8013000435f8b9b00262e540028b93027e2e3c001831903b214a45cc8489002a0c845cb81cd023e049c2798439022e13fc5c8809701fd00160008b99091200540098b951b7e1afc5cd8e37171e349c00881cd023e001400a8b990022002424480030b4a234c0f440058ec20a3c0028e0d04a200045cc8f0f1e4a0cd471b8ebf0026099c0d5817f064237e400682bd0dd21284049802f1e9e14fc17884d5038206bc7c88f0f00022e6419a86bf1f46003c32a844d0092283c7da4005824e00147878f2500022e6419a8e371d7e004c13381ab02fe2e541908df9001a0af437484a1012636fc35f8b9b000600bc7a7841f04423e442268da9083a)) (q (ReplayFast.packedGroup 3 0x2e443f583030bce001c06681010a520c944ee8b9907ba08d4005824d069a232c05f400b80021afc5cd400997220024031805900ca1e8a004ca9b10ae00042cb800900c20e82004cb990912047a003c009000214a4001800506062e3c1ee802f180a0f244ee800b17362e641908b971722179c0068001000d00365c9829108a2087c1908b97171e02245c98291000a0104000800300322e6418c813f087200a408e8313065a06f4114823902a202940908075166a04ec05f88cb06a1002e00086be801300040018b8f000a00bc1ee8b9109661afc54d8b9b001e002c5c9833d00121d8446987eb0019003e10f8b98801b) (q (ReplayFast.packedGroup 2 0x60008530801300040814007800216ea002c0010159000e2e3800197222e640008523173500065c780070002000c08080050e462e443f580cd060600242a9869a8013001c0008b91049a0fe4000800317322e442f38007019a06541908b9717da04042948545119602fa000c001001200bc0018b8f000a) (ReplayFast.packedGroup 0 0x200145cc8003000e0022001c0031731))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8200080a000088004001000000000000010085000000400000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8200080a000088004001000000000000010085000000400000040000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8200080a000088004001000000000000010085000000400000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 58, 84, 86, 91, 100, 156, 170, 183, 187, 205, 207, 215, 229, 235] 0x8200080a000088004001000000000000010085000000400000040000000 hsat ?_ (by rfl)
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
    exact (j14.mp hpred)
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
    exact (j13.mp hpred)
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
    exact (j12.mp hpred)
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
