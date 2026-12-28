import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1ae17c2b853) (leaf 0xc758723e))) (.fork (.fork (leaf 0x820c416811) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1021e434859) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x640a813024043084)) (.fork (leaf 0x1d22e454889) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1da3446684d)) (.fork (leaf 0xfe17c2b84f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x19e2bc4788b) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xe21bc3382f) (leaf 0x13683c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1622bc568ab)) (.fork (leaf 0x1e22c456831) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ce33c63847)) (.fork (leaf 0x1b617c2d84b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e23bc738af)) (.fork (leaf 0x2022043f879) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1c23646b859)) (.fork (leaf 0xde1ac3184b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x7e0ec1b833)) (.fork (leaf 0x17e2bc5388f) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1a233c66851)) (.fork (leaf 0x1ca1d434865) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x3c43a8730e41c630851062)) (.fork (leaf 0x1e61cc31853) (leaf 0x125643274))) (.fork (.fork (leaf 0xea15429815) (leaf 0xb6d66234)) (leaf 0x1f22e45a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(low h 113 [114, 115, 117, 97, 81, 49] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ca354648c5)) (.fork (leaf 0xc21642b849) (leaf 0xced96242))) (.fork (.fork (leaf 0x105133) (leaf 0x1f23a4728a9)) (.fork (leaf 0xf61ac2d83b) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1b235c63857)) (.fork (leaf 0x1d21c434865) (leaf 0x1318b2))) (.fork (.fork (leaf 0xd214424809) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1be344678c7)) (.fork (leaf 0xd619431823) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ea3945a875)) (.fork (leaf 0x16a2644a893) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1021c437831) (leaf 0x1388c0))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1f63cc6d8d3)) (leaf 0x1ea2f45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x19e3346588b)) (.fork (leaf 0xc21742681d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ea3cc59873)) (.fork (leaf 0x15226444809) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ba36c6989b)) (.fork (leaf 0xe21b43584d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xda1ac32863)) (.fork (leaf 0x1e22c4578ad) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ce1bc34867) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x20238460881)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xf21dc33837) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xbfd782ee)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(bitC h 24 0 2 (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 4 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f23a4738c9)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1d21c434867) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x104147) (leaf 0x1322240c809)) (.fork (leaf 0x1762b45582b) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1da3344684d)) (.fork (leaf 0x1021842e851) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x10613d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1a22c448889) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfe1bc3382f) (leaf 0x13783e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1be35c678c7)) (leaf 0x1e62ec59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1b232462889)) (.fork (leaf 0xc21742d855) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x114a27)) (.fork (leaf 0x14622c41803) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1f23646a899)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x10de14266))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xde1ac2784b)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1a233c48851)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023fc7e881)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xea1cc32855) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xbbd702de)) (leaf 0x1762cc5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 3 3 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ae33c648c7)) (.fork (leaf 0xc21642a849) (leaf 0xd259d338))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1da394668ad)) (.fork (leaf 0x1021f43d85d) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ee35c63857)) (.fork (leaf 0xf61bc3686b) (leaf 0x132834))) (.fork (.fork (leaf 0xd613425843) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622bc5388f) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xe61ac31843) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1722644b889) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1ce394718c3)) (.fork (leaf 0x1e61d439853) (leaf 0x12163b272))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xb2d5e2ba)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x19a32c4684d)) (.fork (leaf 0xc217c2b81f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f63cc59873)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b634c6585b)) (.fork (leaf 0xda1ac2682d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1da3345688d)) (.fork (leaf 0x1e22c457831) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1b635c698c3)) (.fork (leaf 0x1ce1bc33827) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x102145) (leaf 0x5b036)) (.fork (leaf 0x15229c52889) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ee39c63867)) (.fork (leaf 0xfe1dc2b837) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xc357f2fc)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 0 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(filled h 26 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1a631461883)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x120810))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1d239c728a9)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1ba3544a855)) (.fork (leaf 0xd219c32829) (leaf 0x130830))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x12620c09803)) (.fork (leaf 0x15e2b45588b) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x19a3144684d)) (.fork (leaf 0xfe17c2781f) (leaf 0x128820))) (.fork (.fork (leaf 0x17a1041e82d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x14224446889) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1de1bc35867) (leaf 0x11762744c))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1ea3cc5a8b3)) (leaf 0x1762d459833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1a232463889)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1de39c6786f)) (.fork (leaf 0x2022043c861) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c23646a899)) (.fork (leaf 0xf61ac3184b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x10314b) (leaf 0xbe15c27847)) (.fork (leaf 0x1de2bc5382f) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1c234467891)) (.fork (leaf 0x1ca1d432845) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xa611421803) (leaf 0x110a1f)) (.fork (leaf 0x1c629c51883) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1da39471865)) (.fork (leaf 0xf21d439865) (leaf 0x126e46274))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xb8d6a236)) (leaf 0x1f62f45d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 94] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 2 4 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0x1b21642b849) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1e23b4728cd)) (.fork (leaf 0x102a03) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1d21a432849) (leaf 0x106605262))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1be33c4784f)) (.fork (leaf 0xd619c31843) (leaf 0x12a824))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ae2644b893) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x2023846f8d1)) (.fork (leaf 0x1e61dc3a873) (leaf 0x11f637270))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xb0d5a2b2)) (leaf 0x3d05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b633c6588b)) (.fork (leaf 0xfa1742681d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x13623445883) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1be36c6985b)) (.fork (leaf 0xda1ac3282d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x2023c440871)) (.fork (leaf 0x1622bc54831) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1b635469893)) (.fork (leaf 0x1ce19c31847) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x87)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ce38c63867)) (.fork (leaf 0xee1cc33837) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11e80c)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 0 2 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ca334628c3)) (.fork (leaf 0xb215c2a849) (leaf 0x121892))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239c54869)) (.fork (leaf 0xf61cc3585b) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d21a433849) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xd212423809) (leaf 0xba1340e80d)) (.fork (leaf 0x17a2c4568a5) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xce19431843) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x13625c49883) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x10416f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1be36c678cb)) (leaf 0x17a2e45a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1d236464889)) (.fork (leaf 0xba16c2681d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x18628c41803) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1101d9)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x1348b8))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xee1cc2b853)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1e234466851)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023f478881)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xf21dc39867) (leaf 0x13c848))) (.fork (.fork (leaf 0xba15422815) (leaf 0xbdd742e6)) (leaf 0x1f62ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x19e31c61847)) (.fork (leaf 0x1b61742d853) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1da3345686d)) (.fork (leaf 0x1021fc3d85f) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xda1ac3184b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xde1ac1782b)) (.fork (leaf 0x1622bc4782f) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1a233c668c9)) (.fork (leaf 0xea1b434865) (leaf 0x12b826))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1722844c889) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e6394718a3)) (.fork (leaf 0x1e61ec39863) (leaf 0x12363f272))) (.fork (.fork (leaf 0xba15429845) (leaf 0xb4d62234)) (leaf 0x1f22e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1da374688cd)) (.fork (leaf 0xbe16c2b81f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x19a2b44888d) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b632c4d85b)) (.fork (leaf 0xda1942682d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1822c456891) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e635c69893)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xae12423843) (leaf 0x73066)) (.fork (leaf 0x1722a452889) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x106a0b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x11f80e)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ae15c29817) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1021e42c839) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ea3646a895)) (.fork (leaf 0xf21a433865) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x15e2b4558a3) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1ba3346288d)) (.fork (leaf 0xfe17c2b81f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x12223c46889) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xde1ac3384f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1762d459893) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1101c7)) (.fork (leaf 0x1b616c2984b) (leaf 0x124818))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x2022043e879) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1f23646b859)) (.fork (leaf 0xf61bc3582b) (leaf 0x1338b6))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x20230440841)) (.fork (leaf 0x17e2bc5382f) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e2344678c9)) (.fork (leaf 0x1ca1a432845) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x14e29451883) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1d2394718c5)) (.fork (leaf 0x1e61cc29833) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xb7d68236)) (leaf 0x17a2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 2 2 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1aa33462845)) (.fork (leaf 0x1b21842c857) (leaf 0x122814))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1d239464869)) (.fork (leaf 0x1f61ec3583b) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ee3646b857)) (.fork (leaf 0xf21a432829) (leaf 0x105e04262))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xee15c1b817)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1be3446788f)) (.fork (leaf 0xe619431823) (leaf 0xeadce252))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1021c434831) (leaf 0x11e635270))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ea3cc728e3)) (leaf 0x3d05e0b816a2904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b63346588b)) (.fork (leaf 0xfa1742a81d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f63dc79873)) (.fork (leaf 0x1922a444809) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xfa1b435865) (leaf 0x11161b268))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xde1ac33863)) (.fork (leaf 0x1822c4578a9) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1b6354698c3)) (.fork (leaf 0x1ce1a433847) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xca15426845) (leaf 0x85)) (.fork (leaf 0x1ca2d452825) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1d239c638a7)) (.fork (leaf 0xfe1dc39837) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xc0d7a2f2)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 4 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1aa324628c3)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1f23a473869)) (.fork (leaf 0xfe1ec3585b) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf21a433829) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xa212423809) (leaf 0x19222424809)) (.fork (leaf 0x1762bc5588b) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xd619c32863) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x12e25449883) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ba36c6685d)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1a233c668cb)) (leaf 0x1722d4598a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1b234464889)) (.fork (leaf 0xba16c2a84d) (leaf 0x12589a))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14624c41803) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1b23544c859)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x10e615428))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1a233c2884f)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1c234466851)) (.fork (leaf 0x390360680ca18822024) (leaf 0x12d82a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023fc70881)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfa1d432855) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xbcd722e2)) (leaf 0x1f62ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1b21642a849) (leaf 0x123816))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1da3945686d)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xde1b43582b) (leaf 0x10960b264))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xee19c1b827)) (.fork (leaf 0x17e2c45788f) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xea19431825) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1722644a889) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ce39471863)) (.fork (leaf 0x1e61ec3b873) (leaf 0x12263d272))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x11a804)) (leaf 0x1822e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1a23346288d)) (.fork (leaf 0xbe16c2b84f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1e638c59873)) (.fork (leaf 0x19a2444688b) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b634c4d85b)) (.fork (leaf 0xfa1b43284d) (leaf 0x11462126a))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1ea3545a895)) (.fork (leaf 0x1e22c4568a9) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b635c69893)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x105145) (leaf 0x6a054)) (.fork (leaf 0x1722a453889) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13e84c))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xc4581300)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(filled h 41 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1c631c61883)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x104131) (leaf 0x1e23a4738c9)) (.fork (leaf 0xfa1ec3983b) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xe21a433849) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x18620c21803)) (.fork (leaf 0x1762b4558a3) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1da3746684d)) (.fork (leaf 0x1021842f851) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1a224446889) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfe1bc3582f) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1ba354668c5)) (leaf 0x1e62d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1d232463889)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fe3bc678af)) (.fork (leaf 0x20220438841) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1f23646a8c9)) (.fork (leaf 0xd618c2582b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0xee19c2b847)) (.fork (leaf 0x17e2bc4782f) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e234467891)) (.fork (leaf 0x1ca19422825) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1d239452865)) (.fork (leaf 0xfa1d439865) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xb9d6c236)) (leaf 0x17e2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 2 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x19e324638c3)) (.fork (leaf 0x1b21e42c857) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1e23b4668ad)) (.fork (leaf 0x10617b) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1be35c4b857)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x107607262))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xda19416825)) (.fork (leaf 0x1622bc5588f) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1c61ac33863) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x114197) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1e61ec3a873) (leaf 0x139842))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xb1d5c2b6)) (leaf 0x3d05e0b816a2c852034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x19a32c6288d)) (.fork (leaf 0x10615d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1f63cc718b3)) (.fork (leaf 0x15623c45883) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be36c4d85b)) (.fork (leaf 0xfa1b43584d) (leaf 0x1358ba))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x2023f44087d)) (.fork (leaf 0x1e22c457891) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1e6354698c3)) (.fork (leaf 0xde19c23827) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x5602c)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee3bc738a7)) (.fork (leaf 0xfe1dc33857) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xc2d7e23c)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(bitC h 60 0 2 (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 0 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 5 3 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1aa334648c5)) (.fork (leaf 0xb215c2a819) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e23a472869)) (.fork (leaf 0xf61cc2d83b) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1be3646b857)) (.fork (leaf 0xe21a432849) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xd212422809) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17a2b44682d) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe61ac32863) (leaf 0x1298a2))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16626c49883) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1021c437869) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1be36c6b8d3)) (leaf 0x1ea2e45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x19e334658c3)) (.fork (leaf 0x1ba1742d81d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x15224444809) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be3746d89b)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x110619268))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x20238440861)) (.fork (leaf 0x1822c4578ad) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xde1a433847) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x2023c470881)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xf21dc39837) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x11d88a)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ae31c61847)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x10f1ed)) (.fork (leaf 0x1021fc3783f) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1b235c6a899)) (.fork (leaf 0xf61b43582b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1622b41882d)) (.fork (leaf 0x1de2fc578ab) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e2344678cd)) (.fork (leaf 0x1ca1b434865) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1e639c718c3)) (.fork (leaf 0x1e61ec39833) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xb5d64234)) (leaf 0x1f22e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ba3446684d)) (.fork (leaf 0xbe16c2781f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x15e2444788b) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xe21bc3584f) (leaf 0x11562326a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1e22c456891) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1e636c69893)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x610a212422843084)) (.fork (leaf 0x1722c454889) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1021e43a859) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xc658523e)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 6 3 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2023045e8b1)) (.fork (leaf 0x1ae1dc2b853) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021e434839) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1b235462895)) (.fork (leaf 0xe21a433865) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1a23344684d)) (.fork (leaf 0xbe15c2781f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x19e2bc4780f) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfe1bc35867) (leaf 0x1368bc))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1762d4598a3) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1e23bc678af)) (.fork (leaf 0x2022043f841) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b235c64859)) (.fork (leaf 0xf61bc3584b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xee1cc1b833)) (.fork (leaf 0x1de2fc578a7) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1c2344678c9)) (.fork (leaf 0xd219422825) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1131e3)) (.fork (leaf 0x1e61cc31833) (leaf 0x125643484))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x11b806)) (leaf 0x17e2f45d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(bitC h 48 1 3 (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ca354668c5)) (.fork (leaf 0xc21642b819) (leaf 0xcf597242))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1f23a472869)) (.fork (leaf 0x1f61ec3585b) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ee3646b897)) (.fork (leaf 0xf21a432849) (leaf 0x105603262))) (.fork (.fork (leaf 0xd216424809) (leaf 0xbe15c0f817)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1a233c6384f)) (.fork (leaf 0x1c61ac32863) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ea3545a875)) (.fork (leaf 0x1aa2d44a893) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1021c434851) (leaf 0x11de34270))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1d239c728e3)) (leaf 0x1ea2f45a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b6334658c3)) (.fork (leaf 0xba1542681d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1f63dc798e3)) (.fork (leaf 0x19226444809) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ba36c6589b)) (.fork (leaf 0xe21b43582d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xea1cc32863)) (.fork (leaf 0x1622bc56831) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ae35469893)) (.fork (leaf 0x1ce1dc34867) (leaf 0x12e82c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x5)) (.fork (leaf 0x16a2b452825) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ee3a473867)) (.fork (leaf 0xf21dc2b837) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xc05792f0)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 4 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x19a324628c3)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f23a4738a9)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf21a433849) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x15222414809)) (.fork (leaf 0x1762bc558a3) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1021842c821) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x340580a012223846010) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xde19c2782f) (leaf 0x1378be))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1de39c678c7)) (leaf 0x17a2e45a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1d232462889)) (.fork (leaf 0xc21742d81d) (leaf 0x12581a))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x2023c4768e9)) (.fork (leaf 0x18622c41803) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1f23646a859)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x10de14426))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1a233464851)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x2023fc78881)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xf21d432855) (leaf 0x12964b276))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xbc5712e0)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 3 4 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ce33c648c7)) (.fork (leaf 0xf21642a849) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1da3946686d)) (.fork (leaf 0x1021f43d83d) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ee35c4b857)) (.fork (leaf 0xde1b43584b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xde19c17827)) (.fork (leaf 0x1622bc5382f) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe61ac31823) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1b22644b889) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ce394718a3)) (.fork (leaf 0x1e61d439833) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xb355f2bc)) (leaf 0x1822e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ba344668c5)) (.fork (leaf 0xc217c2781f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1e638c69873)) (.fork (leaf 0x15a2444688b) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f636c6985b)) (.fork (leaf 0xe21b43282d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1de33c5788f)) (.fork (leaf 0x1822c4568a9) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ce19c23827) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x103145) (leaf 0x5d03a)) (.fork (leaf 0x1622a453889) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ee39c53867)) (.fork (leaf 0xee19c2b837) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xc3d802fe)) (leaf 0x17a2ec5a83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(filled h 28 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1c631461883)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x120890))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1d239c72869)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1aa3144a855)) (.fork (leaf 0x1d21a433865) (leaf 0x1308b0))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x14620c11803)) (.fork (leaf 0x15e2b45582b) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1da3746688d)) (.fork (leaf 0x1021842f85d) (leaf 0x1288a0))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16224446889) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfe1bc3584f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1f63cc5d8b3)) (leaf 0x1e62d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1b232463889)) (.fork (leaf 0x1b616c2581b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1de39c5786f)) (.fork (leaf 0x2022043c841) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1c23646a859)) (.fork (leaf 0xf61ac3182b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x10c14b) (leaf 0xde19c27847)) (.fork (leaf 0x1de2fc5788f) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1c234467851)) (.fork (leaf 0x1ca1d432825) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1662ac51883) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ca38c62865)) (.fork (leaf 0xf21d439855) (leaf 0x13b846))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xb956b236)) (leaf 0x17e2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(bitC h 36 0 5 (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 2 5 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x10f1c5)) (.fork (leaf 0xf21642b819) (leaf 0xd159b244))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1e23b4728ad)) (.fork (leaf 0x104a07) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1d21a432829) (leaf 0x106e06262))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xd619c31823) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x2023846c8d1)) (.fork (leaf 0xf61d439853) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xb155b2b4)) (leaf 0x3d05e0b816a2c84a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1b633c6584b)) (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1ee3cc59873)) (.fork (leaf 0x13623c45883) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1da1b435865) (leaf 0x13583a))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x2023e440879)) (.fork (leaf 0x1822c457831) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b635469853)) (.fork (leaf 0x1ce1dc37867) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x4e01c)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ce38c53867)) (.fork (leaf 0xee1cc2b837) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11e88c)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 0 3 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ca354628c3)) (.fork (leaf 0xf21642b855) (leaf 0xcd593242))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e23a4728a9)) (.fork (leaf 0xf61cc3583b) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1be3646b897)) (.fork (leaf 0x1d21a433829) (leaf 0x103e00260))) (.fork (.fork (leaf 0xb212422809) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17a2b45288d) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xce19431823) (leaf 0x129822))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1a625c49883) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ba3546685d)) (.fork (leaf 0x1021c43786d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1ba36c6a8d3)) (leaf 0x1ea2f45c8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfa1742d81d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ee3d479873)) (.fork (leaf 0x13224444809) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f637c6e8db)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1b235c2c857)) (.fork (leaf 0x1622bc568a9) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1a233448851)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xca13422843) (leaf 0x2023e478881)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xf21dc39857) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x11d80a)) (leaf 0x1f62ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1b61742d84b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x1021fc3d83f) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf61b43584b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1de2c45782f) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1c2344678cd)) (.fork (leaf 0xda1a432825) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1b22e44c889) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1e639471863)) (.fork (leaf 0x1e61ec39853) (leaf 0x13a844))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xb5563234)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ba3446688d)) (.fork (leaf 0xfe17c2d84f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x19a2b44680d) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f636c4d85b)) (.fork (leaf 0xe21bc35867) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1da394568a5)) (.fork (leaf 0x1822c456831) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1e636c698c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xce12423843) (leaf 0x2102202402803004)) (.fork (leaf 0x1d22a452889) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1021e43a869) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x11f88e)) (leaf 0x17a2d45683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x18e31461883)) (.fork (leaf 0x1ae17c2b847) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d239c728c9)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1ba35462895)) (.fork (leaf 0xd219c32849) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x11620c05803)) (.fork (leaf 0x1762bc568ab) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1ba3346284d)) (.fork (leaf 0x1be17c2b81f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1a224447889) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xde1ac3382f) (leaf 0x11762726c))) (.fork (.fork (leaf 0xe214427849) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x19231c62889)) (.fork (leaf 0x1b61ec2d853) (leaf 0x124898))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1de39c678af)) (.fork (leaf 0x2022043e841) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b235c4c859)) (.fork (leaf 0xde1ac2582b) (leaf 0x10c611266))) (.fork (.fork (leaf 0x10114b) (leaf 0xea1942a845)) (.fork (leaf 0x15e29c4782f) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1a233c64851)) (.fork (leaf 0x1ca1a432825) (leaf 0x12c828))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1c629451883) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1d239471865)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x126645274))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xb8569236)) (leaf 0x17a2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 2 3 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ca33462845)) (.fork (leaf 0xf21642b849) (leaf 0x122894))) (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1d239454869)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b235c4b857)) (.fork (leaf 0x1d21e434865) (leaf 0x105e04406))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x4207c0e81b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1be3446784f)) (.fork (leaf 0xe61ac33863) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x2023846f8dd)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1ee3cc738e3)) (leaf 0x3d05e0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1b633c658c3)) (.fork (leaf 0x1ba1742a81d) (leaf 0x12689c))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x11e23445883) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be36c6989b)) (.fork (leaf 0xda1ac3284d) (leaf 0x11161b434))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xf61cc35863)) (.fork (leaf 0x1e22c4578a9) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ce1a433827) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x7)) (.fork (leaf 0x15e2a4538a3) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de39c71867)) (.fork (leaf 0xee1cc33857) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xc157b2f4)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 59] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 4 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1aa334628c3)) (.fork (leaf 0xc21642b855) (leaf 0x121812))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d239c64869)) (.fork (leaf 0xfe1ec3583b) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1d21e434867) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xb212423809) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1762bc5582b) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe619c32863) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x13625449883) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1c23746a8cd)) (.fork (leaf 0x10116f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1ba36c668cb)) (leaf 0x1722d459895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1d234464889)) (.fork (leaf 0xba16c2a81d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x18624c41803) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x134838))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xb215c2a853)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1e234466891)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xca12422843) (leaf 0x2023fc60881)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ea1d432855) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xbd5732e4)) (leaf 0x1762ac4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(prev h 3 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1b617c2e85b) (leaf 0x123896))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf61b435863) (leaf 0x10960b414))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xda1ac1682b)) (.fork (leaf 0x1de2fc588af) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1ca19431825) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1b22644a889) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1e6394718c3)) (.fork (leaf 0xee1cc31833) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xb215429815) (leaf 0xb4561234)) (leaf 0x1822e45a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1a23346284d)) (.fork (leaf 0xfe17c2d857) (leaf 0x12789e))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1e634c59873)) (.fork (leaf 0x19a2b44688b) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f636c6585b)) (.fork (leaf 0xfa1b43282d) (leaf 0x114621440))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1622b454831) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1e635c698c3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12f82e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x72064)) (.fork (leaf 0x1622a452889) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xc4d82302)) (leaf 0x1822f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1a632c61883)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xca58d240))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e23a473869)) (.fork (leaf 0xfa1ec3585b) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe21a433829) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x101147) (leaf 0x12222408809)) (.fork (leaf 0x1762b45588b) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ba3344684d)) (.fork (leaf 0x1021842e859) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1a228448889) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xde1ac2782f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1da394668c5)) (leaf 0x1e62ec598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1a232462889)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1de33c5786f)) (.fork (leaf 0x12622c41803) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b235464859)) (.fork (leaf 0xf61ac2582b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xda1ac2684b)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e234467851)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xfa1d439855) (leaf 0x128649276))) (.fork (.fork (leaf 0xb215422815) (leaf 0xba56d236)) (leaf 0x1f62fc5d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 2 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ce324638c3)) (.fork (leaf 0x1b21642b819) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1021f43d875) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ee35c63897)) (.fork (leaf 0x102169) (leaf 0x10760740c))) (.fork (.fork (leaf 0xb613425843) (leaf 0x15a29416825)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xe619c31823) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x13225c4a889) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1e639c728e3)) (.fork (leaf 0xea1cc29833) (leaf 0x1398c2))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xb255d2b8)) (leaf 0x2f05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1da3346584d)) (.fork (leaf 0xc217c2d81f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1f63cc71873)) (.fork (leaf 0x15626c45883) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1b634c6589b)) (.fork (leaf 0xfa1b43582d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x2023fc4087f)) (.fork (leaf 0x1622bc48831) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e635469893)) (.fork (leaf 0x1ce1bc33847) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x5a034)) (.fork (leaf 0x1ce2bc53827) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee39c638a7)) (.fork (leaf 0xfe1dc33837) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc357f23c)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 0 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 5 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ca334648c5)) (.fork (leaf 0x1b21642b855) (leaf 0xce595242))) (.fork (.fork (leaf 0x2642c83903a0680cc11012) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1f61ec3983b) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b235c63897)) (.fork (leaf 0xe21a432829) (leaf 0x131832))) (.fork (.fork (leaf 0xb214424809) (leaf 0xba1540e815)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xd619431843) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1021c437851) (leaf 0x138840))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ee3cc6b8d3)) (leaf 0x17a2d452895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b633c668cb)) (.fork (leaf 0xc21742a81d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x19224444809) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1be3746d85b)) (.fork (leaf 0xe21b435865) (leaf 0x110619430))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xd219c32863)) (.fork (leaf 0x1622bc56891) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1ae354698c3)) (.fork (leaf 0xde1a433827) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023c460881)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xf21dc33857) (leaf 0x12c651278))) (.fork (.fork (leaf 0xea15422815) (leaf 0xbf57723a)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 25 [26, 29, 17, 9, 57, 89] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 4 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1b617c2d853) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e23bc738cf)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1b235c6a859)) (.fork (leaf 0xf61bc35863) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1622bc1882f)) (.fork (leaf 0x15e2ac4782f) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1a233c66891)) (.fork (leaf 0xea1a432825) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1e639c718a3)) (.fork (leaf 0xe618c29833) (leaf 0x124e42274))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xb6565234)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1da3446688d)) (.fork (leaf 0xfe17c2d81f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x19e2bc4888f) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xe21bc3582f) (leaf 0x115623444))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1de39c578a7)) (.fork (leaf 0x1622b448831) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1e636c69853)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2402803004003004)) (.fork (leaf 0x1d22c454889) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1021e43a839) (leaf 0x133e604be))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xc6d8623e)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 6 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9c4579445b89f62d3427e445991e626844c3445391f60aba21cc2c70c0d09ee57982a304f510d613d8af2865b12542ab4327865a0c9c155442f81062bd2216caf709a21364053850705650ede19a83b6885301f457a442585761e2c36a86cc880b05b427a44038dda1d3a1fec14f07e3107420c82b287c72ae45478a3715950f860048abf148a2aac56743dd95162a941e643db95de22ec45e87a70f5e2a3c5458b050f6a0f5e3d983c287ab1fdc3fc8b0487a322bc5c988b2879b2a045d08a7c878b26f44df82ae878722fc45c82b4877b19e445f8898876f0cc415543b58dda26fc36643b38eb22dfc3a943b18232046c15943a187620ebc155423f95e208fc59a823a873b0e841ce82aa875b2bac23183ab80fa03c21d1caeb08c6020c0784383874a0e8c155437d86fa0e0c15943a99eee3e1a177c2ef1b710e9e1778db687230bbc6da438f85de36ca1c3c2ef1b61082e1058cd286ef082c66843738416333a1b8c20b19990dbe1058cca859b0b34662436d859a330a1b5c2cd19810da61668cbe86cf0b3465e42cf859e329a1b1c2cf19490d6e1678ca286b30b3c6504357859e327a1aac315189d0d2618a8c4c868f0c54625433b862a3122197c2eb18590bd617a8c1c86530bd460d42f785ee303a18bc2f718190b865ff831705c22fc2191c31717d90c36573830c85db2b8c176405595ce0152190c97f1732260a18fcaf9155e20fc4fa431d8136120c085431b91e626844be43198eb22dcc3ab4311903e281c42d42f39b9621046e642ef9b5a00046d7402f821600bc08842e980fa01e2169c39508320be420842cf99360aec64e42cd997232ec0b7c6ef15e205bc57c42cb99522cbc655420b998e0afc664400b801631dc643400b8632082c18a8c510626310c1888c3305ea308c16782cd05a60ba417782cb00163e147c18bb28017002c5e042cb85962f3a177c2ef17b10ba61748be685a70b4c5fb42cd859a301a167c2f31829082e18a831305d60bd417b8c6318ca314c62a8c4f187e310461a8c2f183a303c18d82e1059e2fbc5f88beb17be082c5ee431b97fe04145fc431998ce31d218bc31717b60adc5ee4317859e2f7a18acc45057a311a189c2eb062230c2175c313062a0bac17082cf1802300c5fd8bef17e22fac5ef81f917b90c5617b8c1086270bd460f431186220bdc1798c1286230bd461042f79812000c60542f5982e0ae460c42f3859a0bac60242cd85a60b345fa42d385d20b4c5f242e985de0ba45eb42ef85de0bcc7c18f8117610bce0058bbe85df0b2c5e642eb859a0b845f942cd85a60b345f142d385d20b4c5ea42e985d20bac7c08f7f175d0bae0058bbc85d30b2c5e542e1859a0b3c5f042cd85a60b345e942d385a60b847bf8f7d17590b860058bba85a70b2c5e442cf859a2f4416782d31ef63de45d442d380162eda167c2cb17890b3616682cf1efa3dec5d542cf80162ee2166cbc705972b9c5e1400b95c62ed2004c00916de002a164c00916da002a163c00916d6002a162c00916d2002a160c00916ba002a003c009168a002a002c005162a001a15fc0051626001a15ec0051622001a001c005161e001a000c001161a000a15dc0011616000a15cc0011612000a15bc001160e000a15acae915ca2c02159cae715c62bfa157cae515d22bf2155cae315ce2bea150c00b15c2002214ac00b15ba0022149cacd00150a4655b800a851f2acc005428594a6002a13fc9a9001509de4d3800a84d3214c0034263909a001a12ec80d0005096e405800284b3202400142579006002a12ac701000d094e364800284831b1c001422b8d8a000a110c6b5000d087e3588006841b1a6c001420b8cd2000a0fcc6670005078600386650009077e003865f00090776003865d0009076e003865b0009076600186590001070e0018657000106ee0018655000106be0018653000106b60018651000106ae001864f000106a600486490015068e00486470015065600486450015060e0048643001506060048641001505fe31e800882fb18ec004417b8c7200220bcc62f001105de2fe800882eb17ec00441738b4a00220b8c5a3001105662d0800882af167c00441558b3a00220a9c48d00110536191800482830c84002413f863e001209ec31d000904ee18d800482730c640024137862e001209ac31500090496189800482470b3c00040ed859a0002073c2cb00010396163800081ab0b1400040c9857a0022063c2bb001102c615c8008815f0ad400440ad83060012055c181000902a60bf8004814f05f400240a582f60012051c179000902860bb8004813f05d4002408d82e60012045c171000902260a08000810f04fc0004085827a000203fc13b000101de09a800080eb02c40024073815e0012038c0ad000901be055800480d702a40024069814e0012033c0a500090196051800480c701d4000406180e2000202fc06b00090176034800480b7019c002405980c6001201ac061000900ce02f800480630174002402f80b60012016c059000900ae0198000805300bc000402780520002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x14be297811288d711ac57b44f3937e13ca059c2bd016513d627a8af88db71eac57746d78f522bba003c00710090f9e1f38af48da7000440846cf858a2952366c9d315ed1b2e4fb8af88d9327fc57c46c793f22be2362c9f515f118d6164863481eb03d457546bd8fc62bca35dc7df15e50f864d283e08d73000416844d189a22bda35bc2bb02850f961f28af487d30fa457a43eb87d62bd21f7c3ef15e90fb61f68af48d6b0afc38146b3857201e2077c0ef15d503e607c8aea81e303c457540f381e62baa07bc0f715d51ac615b8036864b001419246af89b22bda267c4cf15ed135626a8af689a7134c57b44d789ae2bda27bc4f715f113fe27f8af889fb13f457c44fb89f62be22d3c2c50b4d01b6001806c8d5b0aec366423984722bc211dc23b15e108de11b8af08587001c161423d847a2bc2355c9d715ed1aa64ec8af68d4f0b2456546a580122b3a351c7e515e51a7e3d38aee84f309e4579469d85721a7a31fc7e715e5144e3f08af28a1b1f74579435b801218fa1a3c50d0a262c0a17bc35b05ee324c6458c8902422baa17bc34715d6319c63582f718a602f462a469b853e09f22cbce6d0b2e39ba34ccaf30fbe2e143f14697866e0cf415540cd81a20334155469592fa2e5c4c146638ab2155c5638b530cc51a4e154804f02151a4668487631a151a3e25082aa8d1b002430b863e88d3017c01984688ce30adc43086810ce11a2e2ac8b530aad195e32b8bfc892312447a5468989223d221a3c347190119263248c288c83190461c468795e2026c1548234870b38741c28e1e8d0b15a42c484950ab119ee44d804715d519ce3b78207056a19be00282b28cdb364c1538d908cd7359c6a28d4c8cd338744608e1e8ccf2bac0788b2701dd19965588aaf15f20c1427f466390d625f22c4ca490b122be2330c30909fd197e0b684fc8cbb0b9457a465b95e208f411a84fd00ca180232cc99f12f9187622b846708a60c8227cc16b15e10d265478a8b16090cbe57b8a9915ea0b9426843158ab22d3c2a8431395e2026c2f98234854f20041538af2843b087410d82aa85d713e457c42cf8b261872166c2b70ce10b2e57787af16fa1eaa105caef15261b643d340fd821e2c8c08a40d78836105c581400b8596196410582cd05ea32dc1678349065e002c1758313062a325c64c8c6701fa314c6448c2501ae2baa07ecc2d1882196c6298c8901fa30d232dcc4f187a31346308c7118ee320a197c32f18ba319c637434998ce0d246388c850016326232cc19919c10b2e67a8cf30cb20b2c672465985ea32cc1b6837706c7066466f42f586c619641a38c8505ea0d246394659992a0d1c63b8c7e868f0bd46338c6e85ef0b8462c42f585c20cbc62f42e1868e196432d82f505ee195c170465b8c9230aa32cc6411875195e5fc868317f519566cf80071b41194e6ec80051bb519466f3886b1bd1193e75484871d4d19363268af71e3e28cc78e464d9e3a15ac78f449189223d1c3058f448923124457b464b9ece0b247b443559ede00247b84349865e31841aa8641062630fa197c3490c961924197464b8c8230f2324cc25184e10bc575419999aa066466b42f39b9a0bcc57c830b1b9508d611a8af08c8f114c157886712f9191657b84950859190e5778a930dc21e9a320cc35013a30da31ece171c5638b470e8e1f1c222d54704463b857a0aca31cc303066e0b4231bc7ad15dd148677e85211dfd18ce46482b48a172be424b850b09f118c631787b508ed18be3dc87bd078518b604982b28c57355c6ac87c115dd189e2048137081d187618484f48c1b064c2b881c88c172a8457746078fe62bac02280f28c0b05ac11a460395ee15a424f84d08c03141c28482b28bff02fc06182aa8bfb12cc25882aa8bf70fc420b841b015207342fcc5630ade2c0a2f6c8d311b60ad22f2c5d1093a171a2f0c9d115ed177677e8a0b1dfd176e4c28b77130d17360a7846a867f0cfc2ab45c995ee14240a784d48b8315645a885528b7f2bdc284814f09ad16de57c83010a0e13fc59984f88b632bc40b285af849608da2d5c99f134a2c122d2cac311fa1afc4be45a39aae09446ac45a1811a0aca229c8fd08a5167e43182ae807300e4575459b91f6166a2cecf4d0bee3d3a2cdc86312fd12462488af48b332be42c285568b2f251c4a182b489cf2be441984e7141a284458245959a1e34922c8c83f148e11822c5c4a70aeb161c2a8426384c60ad22b6cf31058a3cca139cb4104e5158614f81148abb39b420f8e6e8a833bf477f8a1714320ad229ac2a9022914be590810e8a5b390472a42c19d6a0b0475b45179ea2145a293caf9106e096c275448d891a3d6a28bc48d1eb113262648af48a2328145018b0489e71c14376842489e32afc56744ef95562a9458244eb93f62be2173c2e7104e2bda273caf913ee2e9c4fd44df858a2c0a26ec7830d9913261f58b4707d9131645e847289771d743b08b0489270b1424944b99dfa142c77f44938abe140c2bd85a689233d142eb8f46891f22d45b988b2891b3d541638f5689171e443c782ae891322f451688968903217c22c447b95e6084c1384477917622f4582447590822be2239caa7155a2c12236c835115511ae26a8b4709ad091e6ab82471ab111a60b6858703c911864568b95115509d613a8af288bb2be41e2831e84e3) (ReplayFast.packedGroup 6 0x18ce31987bb0f7e2092319c7b70f7e1f043dd86331609209646682b4904708e4598823a90430abc40582cc903b086410b87a49037179c2fa8a78902f0c2c4988408902b1fbc38387e88fa317443e8481383922cb40e7481195ea0b8c20c83ee901f16242c288aa901b1c5c0c9850c90171c5438982ae90131c5c2a94807831e0aaa402c4790176113a401c70f0e1a0aba400c67705991fee24d849905551fe615a83c3106622d23facaf70d521aac40f86df056909a635582690bc11f9e4c689930a211f964d889b3055d1f8e40c86d28fc3175c2e88a7e83eb17ac2fb8a7883e307c40fa83f08fbf281c50482b48fbb128c24a84a715ee1f665498a7a8fab206432e408381062baa3e8c5d714f51f3e2a98b390ab51a3e24f868e8f970b6435c47c9860e1ae23dec14f03991ee610c821705551ed616e86b88f67079c0f583f08f630a0414686bc8f5f059c35b47ad83ce07ac15947ab8ba2171a3d4c887111a1782305c29d0502061c13e45d78c16175c57b4043808607ac0e541a1807a068435847a788ce2bd23d2c34106860aaa3d1c9b713720aba3ccc9b7106a1b4a390ce7b1cfa15747308e431c991c7e57987070fde1a8a38ecaf30e2a1b0428645df95f214142ef84fe87c7264c16487f907c51c6e57580f9163e03ca388caf90be605ac27a470b810203d2324cf010c911c1676c8ef28e073b6477643919d923a741c847019ce63a1a19dc33b1cc51bfe7248e628dfb392472e46fb9c4638e237cc2f31c1919ce6fc8e0c8cab37e470946518caa1942336cd5d1ae1194e6ae8d768c9f34d46a4464d9a6a353a193c3271a4902fe05f8d008c9733a46804629817e33ea2b6cce919f513762b684dd0e423b2a2b6c64f1db5137626e83910e3e3a7a26ec3870e3a3a221c3c36b0e3639d21b5c33b0e22397a19dc33b0e16392a19dc33b0e0a38ea19dc33b0cda389219dc2f30ca6383a179c2f306760dac1c38dc285e70bcc6fd433b89ba0cec3818d8889bb0dbc3808d7286df0d9c37f8d5e86cf0d9c37e8d4a86cf0d9c37d8d3686cf0c9c37c8d26864f0ba41b78d1085d302fc1b38cfc83330ae4009838305d102fe1ab819919d500de007800d056e0144193803680f30ae405f807d042201e2191c76903fe19ca158c71313660aec37686d909b9015e158805685e318a417842e185c231ec191864d19210d5e17083570c9631f2248c56d09211c9e39384908e5f15b439747978e4e1cba3cacefb1e191e4e77c8f0c8f233bec78547819df23c2a3beced11dcd1dee7688ee48ef33a4c32047759cd63a023b9ce691d011db67358e7e8ecf39a473f47659c82395a3b0ce191c5d1d7670d8e2e8eb3386c7184753871e3812177cd7d05dd1d466bf82ee8e9735546b4473d9a5a350239bcd2f1a85002e0058d1c8e6b002c68d42e18e6a0b8462d473598ae31b21aacf5f06a90dde7ae835486db3d7c7b143639eba3d8a17ac2f51a090ca617a8d0280170bd40058d0685ef0ca467642f58e6a0d8c1bb836d05ee0bd465a4735865233c2399c32919dd0d567b08354891b3d4c24644919e861242397cf4109211a2679f86888e533cf4344456d9e3615b2393cf190ad9195e78b86568e4b3c5432b46499e261922391cf110c91193e3908ec68c833a9432043a79d460e9a160cea10582193c75742c185823af2390c71f0e423a6c3278eaa8e430b0475c471f9d0a1c76738871b9cb61c46723870b9c6e1c16710866d9c16194e1798df6871f37241c743739b8e0dca1b8cdc506e119466e0836a85e70e1c32886531b7e0bcc6e746538ca63772328c6511bd50bbe6c782ee86d336341b443599b160d6232acd8706750e1e38183870caa36143368d948cab19546d147039ade1c066ad86ff9a8e1bf669986fb9a461be6686836f99f20d9e0cc8ce686af323c19141998c9a06641b78367195a32341ab419983323362326cc790c97315c634431797d60c5a1d4cbe9062d0d561d483550c963db21aac3551ee90ea61d4864d0c963daa326c3551ee515b62b68f2f0c9a3c922b6c56d1e71195e32b8f2d0c9a3c8a32bc56d1e6d19263248f2b0c9a3c82324c56d1e691906320864f1d6519061608ec0874f0e9c3278eb0874f0b0475f43918722193c756439185823aea1c7c38f07220bcc6eb43918ca637921c7c6511be50dce1b9838f05e637521c7c6531bc50dce3288df086e30dc41b982f31ba50dce3298de086e319446f7436b86d60dc41798dd086e3194c6ef436b8ca237b2177c2ef06d619b46ce436b8caa36aa1b4c3a706d219b46cd43698caa36a21acc39106b219b46cc43598caa369a19dc38f067619b46cb433b8caa3692194c32906e60bdc658836a8653066466e432386460dc41b48359195d0c8e0cc8cda862f0cec320864906520c5c19186568dcb1b9457744ad808e2baa251c4ad15f2128c4da8af68def3c9c2c48f28833b26e436c878b0d59050e15d819d02ce050a32ec00110ce20dc40844d995262bdc54c865d09b1198657c85e70cc118e600086388deb0aec24d814902851bce15c80b5012a01e2197ca93065d1bc615c809900f10b6e57b85090b990b4600082db09320b42278c2b900fa0e6403c419b8576066c0b48142801300242784311800a0c42377ca93136e29ea1dac2bb07691bae2078b4d08211b8e02d803102291b762098b230819))) (q (q (ReplayFast.packedGroup 6 0x27424ffc56300ee0a2606b82010512073c01f8aea93fb158c1e5808315e62bac4e286990d8627ec01f89d701e60a1c06b443183d21eb421984310bf126ee4dd8aee93ab16e42de89fd0c362bcc56386090c2616b42dc89d5031e2bbc575803f1382080410280d693ab2bcc4e783cf0106063c4e284d10c8600d434c86c313a927f60c789f50d6e0fc40ae8af093f7063c35b83f113f3057457849f78e3a0aba4e9caaf13a527d60a283f093cf26bc4eccaaf150900d602d80350395275e08d8aea93ab2bac041803f0e360a1c4e281cb040a035a4e9caf9129e2bc24e2caef029605244e249d195d61fcc01f80f2939f1e1c57749c58d3e2a4c57b49c382a2072a4e0c7ef0fe607224ddc7870c8526d60af818f0d6d136e0a7850909b505460a886e515ed26ce21783ea935b1b0422949ab933a00bc31382b2935319a471349a78bd217dc54049a3822214bc047804d0c01085610a8af0933b0464048811080d303c403480f2840f342468581ff040e0aca4cdc4831333026c204499785ca2bda4c8c1c7014607224c7c10301fe1baa4c5c11d023e2c0a3e5c395060e1f2a4c2c14d0565260e04c84f092f7189430d8a7a92ef06440e3446788ae119c42f85da86af241c1ab48eb948e100c475846092d70a9c11e491f95ea0f945ab83e6886f26542438437130d245e35182a70625235e3518b770c7d21863d187e2907b0b9c43086d28def290c45e886c8c5318a437b88d68c532bdc37b8ef70f2a24dc41e4327923a245a18bc91d19ee2bac18b8c670c52165448a832690b31bdc42c482f8dee20f2393c6f70e4d1de641787788723247c41783908c931bdc32447238dee1c8a26ec91d123e20bc48d885709ba3bca160c82f05811cce48e87328ca3215c32842f3923a215c48d82f31c250dc642b837086df247448d836f1aed0dce42b83728ea7215c3a94329923a0ca217bc91d05ed02fe48d891d017d0bd648e82f48df3246c48e88570df10d9e48e891b06cd0dae48d8857123a0daa4adc91b123a18a24acc91b123a0dbc6b84957923a246c19342e9923a246c1744357923a246c1ab42e1923a246c170473d80161cf239bc00b0e6d0cee48e885712360cea3cbc6f70f2d124637b84908e5f1bdc39746578dee195a392c6f70e491df648f877c8ef7247c3bd43a7905e0e9a320c82f1d2a19024aac91f1d99254e48f8ece85cf0b9c57a45ef8bde160c23f82ad0c2a0d6a4a8caeb023600fc07c494f82d61ada4a6c3070811252e0e380590399115657a82e508aa0e4c1f34949892a2be20d2c1a5034e0aaa4a3c5571676156a4a2c66b1a6234e23ddc7bf0f760ad24a1c2810326071a23aca490aa10c2e1858474928303dc58b80f4927f02ec088493d95ea0e4c1f884c88857291c4554423884610ac581493b95ea115c26448cd95ea39142ae88cc92732bc42f9816d046d09e6579819f053a09e249bcf071e1217747758ef0926b154c5b2855487032bcc140819308690dfe1bf8381160524b643489a1131124ae2b8818b0aad249e3c38af1042a0a7421a4925870a38446fa8dfc91a71bdc77b88d30f2a1cbc3928923891a248639485171231218642e8861055d146e505851b15f11cd63f78aee8017247439a800b19ee07ba005c3290015247e76184a31d892476654891d195232ac0a8491d95ee1b94655491b862e2baa42bc85715e920be4178aea92333d941aa491785ee0bd242dcaf301720a8c42d417f95f213d4175817f0a09030e57580c3050200ec07849158d223392489caf9061224462c284f4921f29cc53486c4859f0b3c57c490d944e289415a47bd83ce1ef2485c8a310220aca484c30108321b72483cc8b02423222482c457089d240e40c85e0920303ac07183e691ff0144477c03b0d6123b641f8a008ad728cc2b58af6846313ec11884fe91d720dc15748e98c02116a473caf30502064c13a48e58326238e2b4855291c302ac159484f909e227246fc589115d23762f485c691b701f4379455f8abe2c0a423caf3053a211a3adc75b0569235e77b8795107a234e7838f0909723ba477848d195f2058c284845a887314142e98438919f175431a48cd9c9a232e7308e7691932bbc36b8b790db50b8663382e0918f131c27e48b395262bba1d4c04701e10c5e1d48047062d22b66fe8e108eef34243bb8d0a914f061c45048a581ea00d407848a395ea020420e84c883df34240f78d0a91430acc3d6803f1025227e57c82eb169613f244ccedd1de1225604d810a91270d8c1bb48919a121dbc685488d8226189c1d84889854609d214bc297054a141243cc20f04220aaa438c08f016521b64578b911161216e5798281030e09d242ccaf91dd612e43c08ef51e0e20f242bcdbb05ce36f242ac2dd055520be74b87a71d311416282882e90a7355c3dd8d5890a30ec4079484f96e2226a099c03f056504b66458c89025a04cc159484d8d5a0aba425ce651cf501ee03d86b2909339ec7474847833e09c2422c8311169210e77a8f06907b1e5c392848d0e520d8c28b8376905f140c581482d9062123a2c0c58115f120ae69c8d4c905321cc24745818a06160427e46758cea0b322e0c5690b81209657885f302da1a1a069c0d3053e042a2ebc5d715e9088634f82210c6d1fd646788cb16091f7e57b87df0fe9031643c88730d51030606080c50555) (ReplayFast.packedGroup 6 0x16ec2de85b50b7216b430d861915e62b1c016814b114a29d4459818f0d6e274c34c8aef0ad21fcc4a581cd011a0acc4ea49fb95ee26bc57c89f493f31b0435f82ae93eb063c4a78af093ab2bd4171886093a7063c36086bf078a2be44a78af0916729d430d85bd15de2bcc56388b30d7e0f2a4e7c10b164e043248bc99507d5240e57986c1015d22ce5798ac70fde1a6438386c1078a2be427c8916914b29d45398af3114a1b0435f87a315ee0522452c07702922bdc4d7884115f1218e173886090831a6434a848715e60c844d089950826103c1f5830b063e0c0404e80ef0e6a1c744524839813a1a720a5c5bb0b6a00b430d8af30576052c4d686c10d7e0abc2d685a10d851e7e18586dc8d87219c369883510721b722d0caeb05ce21820a5c14b15d50d9e2078b490819052e361886306ce0b9c0a5436790c6210436182bb06ce114c016861b15e62b1c2dc85b50b7a16ec2d0861b15e62b1c1e58aee8b43063c35b8aef0f0e2a144e98413081e0c2c092809d0d3203e417388a50f3e1b342b485a0829705240a586cc8b4307344a585a0914b0aec229869d15ea0abc11e853c90c700b42d685bb10c32bd41f78b1f07d1210615d861906ce114c30d8af3158e121c34a46c3805a186c5798ac70b5a16e42de85bb14c21b0a363c2e305651b0e57a86c3163e0fa45778a9315ee0b8c1e5853c8d872bd41f78aef15262bdc17183cb0a7b2bdc579818f0ad2052423586b701420acc4a580f90d310d9e01686190c362bcc56385ad0b7216f42dd836714c2297c57a886512fe26541f78aef152602bc57b814905c6063c2b486b708d60284159894b01f21a62217caf5085e0b944598af686cf00b430c861b15e62b1c2dc85b50b7a16ec0c783670292052c57b86cd171e1aaa217caf508c60fba057c1af035602bc57943678d6e05bc0ad88f314d213e457c86c710821b720adc2bb02b62bc2131c99512fd06f657c86c916fe1b1a0adc1ab104e21a44be848702ab026c207410f809a14ba07cc7f315dd03be2178aea810715c404140c7809a0aca057c7ef10061aea041c045038d00b60168af480ff0134089405981362bc2016c61b15e62b1c30486130b5a16e42de808301de056c2a2807f15e61b0415d86bf055e2bac4d68863005a01dc0de815500b21b0c06380af086e229202ccaef0f0e0a1c57989d7129603e438f8059021d05560aa87a301ae15ec3ea8af882ab135c0aa80d6805b1adc4fa8af30d820aec35f82af10c61b0c4d689d7005a2bcc15d89ad0d821afc157886300062bac15d82af15de05240a5828d0f0e2bdc3d1881910c22a4c11086370d9a0954131402d81f2229401684370a5e2bc203fc15b0a8a03bc30d8af3158e182430985b90b7a01fc575803f06cd01fe579890315de2bcc34c83cb0fe601fc29e410f854e0b0a057c9d70d86031c05780f9005a043a4b5ca931509240e3c38aee904f0c6c4d0864790d2191a1b3caf3064e2bbc3c389c10d31056e07780830c362bcc56386090c2616b42dc85b50b7a0d9c2a7815a8fbf1fbc57744319342164211ec9b7086108e6578823d164208e20adc36710d62bbc413832715e61e1c15d815b15d600fc5798787057601dc27c81cb15f20f2c4d686c10d7e1cdc15783c5078e134454986e11032218451887df1509056e35b815b029605244d686c10d7e2bdc1578a930f462a1440c88610d9a0c2c4ef84f4904f27d40de86b68fbf277c4ed47378d86275c4a0453d93ea1ada218c8630fc50f2e57987870fde1a62193c201040a035a0adcaf3064e1af40ad89c086cf155c0c7407f80fe01dc4a581cd011a0fc218fc2a7063d03be04186190c362bcc56386090c2616b42dc85b50b7a16ec29e853101dd0c9e153831f864e2bc214dca47063d0a2657b82af0f46240a10fc2af078a20ec0e0c8630da506f64fc83f081df1f7c2b585630ad20aec57780ef15e601dc06b821f0d860a2457540ef8d6e06f40a581c115e603e457b8aef15261e1c57580ef15de2bdc5498a6914ce178441383e7132a0c82077c0d7025e03bc14d89af150a2bc4229871d054e0c9e04d8234853713d41fc861d0e3a0a9c11a40f98d86275c07c4289850e25420a1c07702862bc210fcaf30f0e1a643f7828882b700fc57540838c32186c5798ac70c12184c2dc85b50b7a16ec4ea853d0a623c3c2b189cf13fa1cd4041843102b62bcc57787f315d600fc0e7807701ae012c14d81e482b727d435b815b07e1020e57989cf13fa1cd41e580830fbe339417b8cf719fe15c42b5856915ee37d415d8af31a3e000c00d801d040e344c69489ff0d6e06f40a58d8115de34c454987eb0fe234e436b8aeb18ce04b45008c5506ae15b42ca821f11e6268434a421f8c9a39642ae821f14e6114c134871d0f7625aa10fcd6b1a3e0c9c17b8cf719fe34646958d131a5234fc69c8d531ace35e41b483731c02315439b874b05de1d4c7698af71c8a3a0c7a68e330d2a087c77584fd1226382442f86690cb226943b08e1518ee14b471583670ece38fc6b187791ca235d43bd8e6506b239ec1b88e8f1bfa0e9c70889531c4e3b8471e8ef5119a1e5474582c112aa3b747788f090e4a124424689190a2e1a243918f031dfe288c50e8b048fbf27d44fd421f95ee2a4c57989af0fbe178410f87bf10321a744b58a0590161432500c6c313ae)) (q (ReplayFast.packedGroup 6 0x1b145d186ca9127254c7748af90c9a35846ba83591bfa38447138e3d1c9a398473b8937071e3bd43ca864f0cda194433986fb0dfa1c0476f8ef11e121c94248848d1126145c34487231e063c142ee8ed50e052956376845c904f2b0c0d681ab0d82209a529caf1053e08ec04f823494a3029c3574a4f9586122c4f34a4b851a1a7a524c29f046924464888af893fb2be40b689fc948b023c4d94a418fd61ff435145ed9c3a17b470f459395f2164c2024a3d83ee29e251dc5d70ba22a0251cc09b08f210224a9cd83051a360217ac95305ea28dc67f42f585ea345a51bcd091a162cfc67b4a359c6a38cc1cd8af48b531e8c42642638bae16a4540413788ae098a092c125026e0fb21d5caeb055603041d542fb85f61ae2202caf90bd2101247fc19711fd28ce5758463008a199a517c14b001928ae57b86cd171e1aaa3c4c78915dd07a60f681e9160513de23c802e859f2be4167859306122d7c27b427599ca192c6898d1503de33dc2b6427395e609cc13a41f787362bd20f9c1f303ee0fc23a5c74b1a8a35424dacaf71526178246cc39b07261a523becaef152608823bdce1d11b2387a32dc65b15f11de63bc877c8c8319043be43718c821dea1acc35906e10ca61948d1692a70bd468c477d92a61df21c7c9531dc50b061608e731d190dce1b98857071e381a4aac3731c0525261b98e0085830b044aa43a79d220e9a146c28d15d5218e01088628e131a5c155868f0e1108fe57885f3012608fc03a840c91af235c579442f8bae10ba0a1c7870ddd041e0a289b4810b02140a14025820e0094080871a91ff02dc47f48f7949e291c4a4855a902f17d440b479991ee1e623eac9b10fa9197e3c38aee83430cd40d0449989320c1c3da419995f217a432f400d801a06620c4c04f03111f2e19884a90f9508f647d823c8b4319dc2d04a27893e0e5416e86388e1b1e0c36a870d0d59192e399864a8e171c2c5754a25811e0442510c29f15e1287e5578a82943b044c595810c943712a425582aa94331e1c53d4a138d720aaa508c4a715f1283655783cc94170edc2b3855294133a3c1d34a0795ee15cc28186ae93ff1b6435640cb8196033c15540bd817a2baa4fac1111636044a4ecc7790ef5062605b818911dd274e2ee8af8939b0ba44ab859503de33da4d9c111163a04524a0ce77126f255474582c09047208c578475b8ebe1d6a096c021003e04b4575491995ee3b4c76e8ef70f2a1e5c24689190a2e1ca449b8724909321241d3417d86ea38220bdc17d02f604421c6ce1d16aa387a1c5c38b071a2c0a380c7010721248676f8ef711a61e5476987970e0a12347848725124122ce1cb8af48b3f21942cf48459342211230fc61f158e2bca0c8c18d03220aaa098c94115d504ae282812b0262180209fc13f056521c66a68d6086af2bac633835690df168c1238b0290c70ec4438413989ea04e427e484191e223d41574839834e003419a803d0c8d1fce5798ac3055e122c35f850c868f047408f83470761157e2b2855e8fbf0e5c2f585e48e130c0c1ca87b48dcb033c35846b389521f2216cc2d906b9191e15585ff0d6116e6243802e8b431c24338453d95e217cc302428f81960a3a187cd570f763562186c28103910bc6323897c85db0f144ec420595d60b740a5871a840308041028b02851f025c359414b816a02dc155402d8c362bcc575814b005a2b1c2d08af3051e1e1c577428f95e60a3c0a48af6851f1a640578aee850b39ec7838e8f1dea0e9c0adc9531dc103e604d8366815f1fbc3f9818f010500b60a58aeb005a0aec30c861b15e62b1c2d685b50b7a16ec4ff85a1108202bc21782bb00ee218c37289cd0f521784437897f08a60c7c38e40af82b6114c57780af031e020c3d880f9170a1aea0a5caeb029600b415d86190c362bcc56385ad0b6a16f42dd89ff0b422104176807710c60bc437289cd15de2a4c2f08285145e0a3c4fa8452851f2bbc5498695150a0a3c4e942f182922bda176c5a10b7216b430d8af3158e27fc0a585bd0a7a1684575814b005a186430d8af3158e16b42dc85b50b7a16ec0ad8aef15e627fc3ef818f0d6e13e44308af3132a26cc57c816f05ce23cc52f80170f3e1b74487812510720d9c1868a45061e1f9c17887eb11660bb23efc2bb08a621944798981090e20e4207453d95ee14f457987df0d3114f62b484d70a5214f457a49f5863e1c724e9caf30d321fac2d549cd899a21824e3c7f1145e1a9a459c9cd0d3d20e604d8af082b7274c2d085bb0b6a186430d8af3158e00b415d815b0b42186430d8af30b7616d42d6802d13fe2bcc563883882b7056c15748398d2a121c19089a1122e103c07788389083168430c861b15e62b1c53985bb0b6a16e42d6802d13fe16f4459807702922bdc4d7884115f122ce2dc85bd13ea2bd42d085bb0b7216b430d8af3158e00b457589ff029616f44e389d5116527d657b89af13ea2be24e9c5a10b7616d42dc85ad0c362bcc563802d15d627fc2de88fb15ea218417386c3136e2bdc4ea88b3916614f22d0c61b15e61afc15d86c1055e16ec2da85ad005a16844d686c3136e2bdc0a4861b15e616e42de89d293ff1e1c57749fd95f2161c27a49fb81de2712452caf90b0e13f228cc51914162be20a5caeb029600b430c861b15e62b1c2d685b90b6a16f42dd88a513f6) (ReplayFast.packedGroup 6 0x134a3d7c2a304f906160c287ae8c77020415945419dfa3bfc2a0852b0a5218ea2f0c813039e05442f049f39aae3564125c24b13e518be0c2862e82ab11e40aa4b8381360aa44e7466f9a8a35845308b83061d093e6ab8d59061e093c125866e969b3bd446987951dba3b542ee8b4c9723355c6ac824f04960df2030c06101e12e361c78ef4971705041594b83912216525c0cef5074e056a5bfc30b113526a64d48b32964f38445b840678822019c5934b7d825e04aa314ce7b1c9a28247308641128218a25bdcd7906d12de677e85191dfd1f263e482aa929b179c15583a1129904fe02f813e96eb344c36a4b73831a1bd25b8ce2716652dbe022830c96db0aa418e4b699ac22da25b5c4870886176a5b4ce111aea0d646fe468782ce1a1a5b1cb411dfd23562ca8d3a8ef71654327441387e2104a344ce1d1c3e1dec46a8b048a2f1a2428b4b5f9bfe38425aece2716663932449c4ef15092126732884911250ad66848d0b040e0af415a462d9cc22502209c413081e0bf43164b5b9aea0d625acc5951a7635325aac30308112d4604d8a52969b3c1c5a5c72512452d2604d8692968b1e040ad8843908620ba5a0c5290a560aca359cefd121a3bfa1d7c3af0d652cfe04889f48343013c05b81a08c5f085c3d743d78c5e0f5a31cc639055500de01e80369663026c4e74b2b854e1432589c487134204441d88073026a102a554c3b113652a66376870c870b0e146fa46fb8ce61bea510cd57162a3562352c7ff0d4909c65798215144209c2478c8f115e1297e35784d50bae2caa524c7b7160928d65548b04942b262c07e4a0f99ee256c4e649f3962a0aca4e6c595122a215a3b4c15d13e50ad63b4876f0569254e6ab8d6092430af415a403980722cc237cc6f90df524760a489429237283c50a8b0490b305440e64639874218e2394c7290a2d015634180548b3b167454c46298b3a0e3c314885914bd224e2ce8a351125215e5898a4913990e462ce8920870f28d45248b1312a60e4442b891b123a0e1c74349198b3a246259cc59d0c51234e2ce88d2862f29245898316905f167441744dd946a2c4c524895309b91bee51a86fa85e72c4c524895305e50dbe5248b1306dd1d9651a87648a5b28d429640bf949202fa37cca4916261be21b5ca35162629244a9836a92b729244ad495994922c4c4ac495794922c4c4ab42e994920ba2170ca4905c1165658985948e7b2c4c39e400b9626002c6968d42867728d45898a4912a60cea246c59d0919145e2ce8516966728d471e4a7d962634aa36acb131a511b2651a8e3e81931b540a88a7d0192071a318c83f0d910f5e31883d708ed2cc602486b0965f052435b4b2b82a21a7a594c15d0d6d248e2ce872f1245243628c82bd121913e627c831e964f10841594b258be627f2329c65306b12c860228b2094332a4c50c4b21829215e40e34b1d860e1032039c07300ba04fa280c08b0a012c6e05580a7039d057e0af89f3828a1ada1c6c38d1c1116762ce8af093d7354c335426593e627ac1e641f3854e099435e41f183e207cc06b4b198ba2175c3e88ba714fd2c561278af08f5f05243d74b139a3e08546904b118ae21f3a4a2cd451aa22512587c05b05652c360ad8ef49617219c43482ae900f065c403466d8cda194203cc099073201e2584c2ab0bfe0e843784b078dfa1c02580c681116110462088b2508252bfe6ab824b1ab12bf61278d311ab234e44384afb95d60204231813095db0a7c0c982810172186c13e4ae9853e02e41c04279842a2e2c579862504f12b9e5248c77120e0ba21abc3571493314c05e8c548f1334ec6a68a60842b08543c48af291e3026c5244785929238520e0c8f103811e0e3c18785055d2b962f9809b08160c2c180830907622b944584977807625da572c68302252b8e57b82b305c610b256ecaeb02362a5a4ccc5f313311b1e36383f115ba0aca570c3090be6266a56fc41d01221baa56ec60106492b6e57987870d312b6604d889a95af0d646b08d7495ab0e541554ad3872e2b32568c0870469226e44d8408959f0b6c566417d813638240be899b11372d5c20544ad895a226a541ca8314f12b361f88909081e02441594a1d80ba2872565c14909a12b263418051116101be1f3806f07dd1bd60b586f486b3254c1ac465192a619421b4c95306d11d464a9875085df254c17746f992a61be2562c47907262b0604d86eb005e0fc255fcaf70ba2125c357403595ee2ac4155814900692ae6184848e90a32bac4c88850956f0d2453d4a8397122a0a16fcaf505660fc416f83ec956b21e45784ab38a7a083c5784ab195ee0aac0a487fb95ee1fec300846a91bf161446f4aa3872a2a8617c86b8953f103c2068487061622d254dc08d0116073254ccee915f20e3c77a86290f2a3b744178ed50bba3c1a330caf90612198405084f48b9f173c31a4a9795d600fc38d4a9587362bd2134c4a70aad0956515826904aa0ad2548c495151b15a42ab4a8982da1402033c41300ce10222fac5e70bea2a0253ec6d5138529de1c9839b064129d656188f314f129c602289428a372a4c57745198a32146c1594a6f88c62bd2536c7bb15dd211e2b881930aa509e657982791652211a3bfcd090efe342a429c85315dd29866b18d310c9d297e7698edc901315c44044a5b90d21a0445546cb95f2)))) (q (q (q (ReplayFast.packedGroup 6 0x2bcc4a983ef07f20fcc1f3883d060e0c2c3c38af510be139c360820a89cf0c8434a8659132626942738a93135e2a145528699148e1fac3f384ef08ee13ac6028a290e61139e0778af30f0e2bdc30184d30ad2054405383f100060c9c01f89e7185e273c3418699148e301411a87eb0476139c1a48a6d0dad1cc639886ce985f0a9c0f9880d901a27024f3cb9713560a9c3d84953932a0c84360820a907b0fec4308aea8c73005c00880150c711b362c78a8c87b32a4c4f342ed86922a12126c787055e0f1417687a11855082e3c3800113f21afc4df8c2e81ab186c5778af50b7616b42da85bd0c322d9c30f824d15de2bd416e8af715260354173861b15e61e1c00085bb0b6a18645b3861f01de0f3c1ec885f15d6020436e89531342209c18d85a5055e1b343d186d9041630c45008518849b217c06a8af3186a107412686bf0b4a0c6c243840901362bc2126c3c705ba2bdc5798787000230dc4058c390a1a0abc3d18c3b063d091641e8245049a2c0a61ec787055e1e8c36c884c93cf23cc4f34c3b82de27fa61ccaeb15e61a64405828d0ce2011c3334c37878e0b7457b8a9301aa0b9c3c380010d8227e436687a30db21cdc28c82b1186130d636e891709011b3657b86c113f21afc3d186d90d9930ce57987870d320f2c146899098630bac0b7884c95fb3bd457e492b8b0e24aa617c2b1185630b60a8860298571bb44264c29962a20f2613c4650aed24762b4891c846b05bc11a4c25803e006404883f1081d0fa603a806b07d1308e1ca83070db902ce20e8091023202ca610c5f30829307e1ab873319fe2dd41b74c1d95f20c1c254886298370c1c4cc4c199e0e248e3928922982f3ba44f18eea982b0dbc1b44b3f82322cfa4accd4512b1246e48d8efc982731dc483895a982312542c385588df737d437d49238e5e248c3948ac706c5303e41b87e2815b02b40508236961f204c4c88b0e94eb2abc53a4c0d83ee10644304c0b87e22182604c2b70d1d301e20784871155233e04680a9046d15de2bb88ce980b22f452188b098070c844c38c0190ce27e236fceeb0dbe2be25ffc48b03e9147628e85231315294652884d08d6302dc3584bfd82da2bc25fdc9af15f12fe63d18bf7891629ea5fac52d0ecd2fce0c587ad03c92fc647f82aa97df0bfc1594bed861613fa452caf902da22925f5c18b15212a360c58a8c97d30a9c46b4be78a3e169a5f2c1ef16e9198657c85e70cc12f8e02982a917ad2f86787872497bf058c452478395f2179c48946bb8fde1e0c35d4bdd9a7221c45ad4bdb8c961a445ba4a45823229125ecc14b021d2f5e2418b3097ab29fc5d38a7a97a704645124bd181760aa404d847913552f3e6b08368970325245c04bcd808e20825e5caeb18ce2b9a5e4c1511285228600d8019003a228255dce2b0d9104b60968b629497204c4e18a4a92e725d44b9850c91cf02e447346fb9c1219a437d48499c1219a43b08e151c561b243b389d91091211e1db884686db2aec3f886a286ab0db41aa4bc78122044a26acaf7029e135405581ca978b086410b8a0a978700a4015852e9783085c37a484994fa21225dfcd4506b12ef61b4837297770c2c41f8a38977307ec1594bb79cee0e9a3d7c0b90f5d280e5148a030d512ed612182c29767255470a46f384321bca5d8c28d12a1173e14585ce968b0ac4157484d90162132527c80b055e054435649fb8a5a29f45a2468795e217ac10b868692a7209c52740f793f603da318c62710a10dde57c8aaf0c610d8e1b183768cdf19bc4a94baf850e1c6a3d7c281030e1eba5d6c2e10ad92e0670a8b4b9c5629f2314ce151c561b243b38628964b2e0478346299c2229f45b88e650c512bf676f8ef11e121c94248836d06aa145c3918f031e0a12e4769870294c30e5c06b840e945f399c73d4a138312284a349c09b13e903360668692840734241018d0a90730a1c282466f9a8a2bc43378afd14c11b7e1c789191dea12e4783879516951ad636f86b48ecb004c00a8a2e8ea30044007883886e71d441b942ef85de0dca3a9c7510ea51236177875286db12341b64363891a0d8a364c6c90ec92c263648e5294fb1b247284329865229f217ac2f514f90da66bd83688dab345436a45f78bee2bc20c6c0b903192bb643c8b08949f23cc5274a9f86ce2a7a138c78704e12a8e1098aec90c72c9457c47378e6e2baa41ec01f10c518be0e181d910790d164358344894b12943174037816e00da0f9c0bd03e5116e16a8aa2820f116c57c40878956041a042c087010912661ca8498973300fc08d81eb009601b2328cb990ca12eae3f584769657148c29283b081a7042c0698b2a927f262c49f410f8236043a0c6c281031919f634188208ceb19f433a491b92363bfa5d4c28d05021aea4acc9590ca12d8e5b18efc97470a9c14f850c97433584329436f9a8a1e221acc36f06b12926376819c8c57355c6ac862b14912e764c5871a968b1d9c73289d91cf628247748af915ee3b4c2ee8b4490871e044214b9b8b2a19325cccd3112b1232e46583a6972f2b741f84b95839a2c5c0e5427584ea1b52599ce291665181e57580450c0e03cc14086a296430ec44fa418d83221a6a0bcc281031a2c820bbc17902ee2c0a5c9c3010db92cb618082b295fb16540028afd040d049e64581271911134e57b86af165a) (ReplayFast.packedGroup 6 0xec407e802900920acc11f84ed04d1003e064861b15e61e1c06a85b50b7a186430f8aeb001e186c57987870c3e1a641468aeb079603240e080d50b7616d42de899515ea0ebc484880710be0dac01d80b710a1003e19088fb11fa2bd440583af001e143457b831f09f205bc15582b7187903260648af48a170a9c37140c995f2070419f802b05ce186c579878701aa16ec2d685b50b7a18243098b670c3e291c5758059075e201c22e856905c6217c00786c1017a1afc1f583c503b20aec38984f318562924155815109ae00ec5ca80c9015605cc06b8a6107621e7c24384e7040b1a0c455400f8056217c171856901aa16f430d8aeb03820ebc4038af30f0e187c34c83cb06d60a34007803b040a0464587445d8c3e186430d802b15d607041738af30f0e035457b8a93056226bc1f586990fe21fac42f8a0306d60adc229865911250fae36086bf05d90dae04b85bb0b5a16d42de86190c3e0ebc4a982ab081e00b42438081130226541f5433b87621c6a176c3c5055e114c32e42b5810204c20e0c2b50c32186c19f8af3104e2684479802b05ce1e1c2d685b516ce187c240885f0d2a264c4c68af5132a169405e81c103b21c4c46b828d0fd6093457c82ed1526082c3d18c3d0db22ab4553847302de11dc514848f13b626d4185850a838302f442f8aeb13420b9c3c389f9043e20d40e0879915f2123c52e8a6715ee15a417185bf076204c4077808115c6280400442ed95d616b45b38af70ad20b8c2df83b10e16190a004c6db07ae293400442b58c32186c575833f15e6209c4d088f300560b9c3c380d50b5a35ac7418b670c3e0a9c3ff86390296120442f86951326263457a8e45132a16943e182b510fa0b942478af7106a2a4c3d18c3d055e08ac3d442b59bea1d9442f87ff0ffa2e1457588f30f0e0bb40ce8af70ad20b8c15a8a5d137e090457c85bf076204c4077869e856b2e143c388f30ffa1ffc42f82ed033a3b5457b81d90cd22bac4838d4518ee319c1ab873305ea002c4d08e09109a10943688ce504ea215c69f89450f121d2c5bd8b5b091a25246fe87610c7a38442968a7d16e23934733877513b21f5454583490f3a11dc37b8a431ab234c424788450cfe1d34787845d107e0ad42cb8cf709723bac19d8e7b06d61e0473b8a090e021cc23eac85f134223cc5428aa708ee24c4247476593f2087c41a81c10f322be42478a5d15ee0f5c2b482e30b7e0ec409880ef0db51cc60ad893715f90bb63a082530dee11cc176463995e218644d088f30c362bcc2dd85ad0b6a16f430f82bb005a300c047823b00ea01ac48b433f95ea186431c88f315d6186c579878701aa16ec2d685b50b7a18243098b670c3e120c1d788070a9e003c016809712a6046404080b3082a0fac184899508be2be41ec8af115ee09142b48b2f0afa08a419f8a25017a25fa10fc8f3043d190e1d880d5005a0acc0a58a968c732bac06a85bb0b6a16f457a8483075e3094016854f8d2e2fc22a1c16117e5140657b856909ab2b2c57b420b95261e8c54240978122025c105402b80562bd2144c119178d05c63c387ef0c8500ae398854f0a8614ec435861b15d603542dd85ad0b6a16f4304861316ce187c3b28027005600a40b88731005200ac01382b70a9e186c5758af30f0e16ec2d685b50b7a18243098b670c3e23ec47e8c0d10c2202c20d8639172e0ec41468be901f905c6575886115e60adc3c384190836105c48789e703b2070c0b888611202046c1d8883d132207f454987e7146207440a7828882e303f4153871f02e2070c26a81fd0f461f543f18b9515f20c2c053850082e30fc4193806d02e2134c3d187d517da1f8a4fbc07d0261279e5758af309ce0ec431c86bf1865139e57987870e3603f414682a709cd1d962dd85ad12a62182398caf50e622bac06a85bb0b5a18243098b670eca279c0cb8aeb016e00e4430883d0faa2be420d8417121e158c2bd855693cf254c430476595d616ec2d6876510c1254e2de83af083a082a487caeb016e00ec581898b175d20f657b84d30ad2134405383f08ecb03542de861b15d60ebc4038af30f0e16b42da86090c262d9c30f841d083600b40a582ab056e00ec01c83f10c721afc34c8c33051a158c5ce463995d62bcc3c3880b0c711cc630d8aeb15e61e1c06a85bb0b5a16d42de86090c262d9c30f88fb11fa2bd4430880b083a106c01683af0296201c15582b7007600e41f886398c720c7c38f86a3051a1c6c4c88563131518e60b780a1187a134a1d7c0970ec9082e01682aa81ab03541058af9075e082c30f8b670c36184c30485b50b5a16ec57780d515ea039c29d85430a9e1cc427a816f09fe028457c8af300020fc41938aeb007e270456d86c1017a1afc56e8c3d050e18e2398c86115d518e650380d689cf2b6c35186bf1015082e30f8b670c32186c2de85b50b5a16ec57780d515ea18e4105886b01ce000457987870e622bcc0b786ed15e227e404d831b063e226c38e848709cd1cc602c8731090e26842044731948e00042d2880b0e620f14275420b8c3e2d9c30c861b0c2618242de85b50b5a16ec57780d50c722bcc3c380010d720c2c183820b11fa291c487816f0dda0c7c4fb47e782a21b840e647318d8219c40fc898110f622ba275c787000230f4616884c89cf114c34a43f9933e2602105caeb0d72)) (q (ReplayFast.packedGroup 6 0x202c4fc848b05761bb40fa86a30f4a1d5c12b8aef10520db42774241981e18bc57b8af50d1e197c3e886b0816320dc5ff8bba806b2bbc435844b08822bcc4b68aeb0162128c35f86c10f462bdc120825d0672123c4608af9089215a401a86130ab2203c341852f0cb60a244eb8af90be60acc30086a502ca13b43638af4806b2bcc3c3886b089611044b68aeb0162128c35f86c10f462bdc120825d09fe2b0c3518af3067221ac4b680b10482097424786bf0d821e8c57b84a315f22bac1a18341088210ec224844508961fbc2b4803515e61afc36087a315ee15a4500878709462be457584f10232180421483ef0c8900d64038559101e1a0c2978289006a2bd2352c30105d5196e16d8af489ff2be42f9809b054e1f0c088810b17a61a0c300880f0462196c27f8165165910a60a8846b15e9090657986bf0d8202c43d18af709462be42f9809b15d625b45618339088210ec222844b10d6202c4fc848b057609043d28aef07de1914247830b082a10a41468a010fde15a427881190c0213ec175854715360fc457a442995f2026c21486a30de20a9c3e1811102162f4c34188df046119165798ac315d62bbc41c8975117622f432284290d461bcc3ff834914fd19165758aef15ee25b44ba8ac3140213c408c864515d601f457a46458de21bcc1188a7f0b121a941a444f195d604c403e8af487df2bcc5618aef10721afc36087a309462be404d896d14ae205c24788bb117222f446088bf15ea2bcc5758aef15ee2be42f9809b158613c41f786a30c6e0a9c53685b10f8604445e982370d8e13b411843ef95ee28043f884730ad22b3a058caf90be62bcc04d8aeb12da25d435f86c115860ce4220843b08921114225886b107a2be42f9844501620c2c41a8a3881632bcc57c85ef01362bac4b689751586110421d8445089621ac31787e315ee2bd4451849515de1e1c3e883ef0d62106c20b87a502d602c4341880f020e142437140b195ee14bc08589d70162157c322483d901627e424582bb0f4a2bbc3ee8829102e123c57a864914322bdc5798ac3091620e43ee8aeb0c9201f45fb84c915162a3c23b82930d460a342b482db172d20e65208af29053082c53c8af715ea08643d5482388ee16ac1e8423195f2180411881070fcf0c040b283b08fab1a0c340848b01a51f0e04d84f68aa3154459b855a8aeb2f5453d8af9094615d23d4c5d707cd02260448ad08d771aec579479d8fde02f456d44fb95f213fc59a84fa8dc72bac28383b10dc60a2c41c478f80962fca3bac2e309a51d963c38a9315011cc64a588e08e172bdc07780810c02297a261caeb008a0cea1e9c3cf07a61aba095c4c3029e12fc430806f130904a60958b7d02521802371ca970e1618020dac1b5036603c2369caf7092a141423546c382321c2a358caf508ae01f41f342d585aa0bea00bc01715f109261d882491315144e2898b870a190a3e03e828e85a30c1c16846a98ae22dba34fcaf315861e1c48186ba8cb32bbc3c38aef0dc21fbc3be464980fa1bca321c0ef137518f63708a930d550bfe5638af2802f0bfc2c94011802e00441d085eb081118e624384791301187e5ba869104e9184e0c9871715e516fe2bd8583131516f657580f5024a0ec22ddc21504260f322cbc30b107e1032273c11f08e20442236c78f0769117657987870e3d0dae381864880832bac020811b01e50cfe0b289aa847f307c5ad4239890e268420741cf81022baa0e0caf9056618045ef417190be2684240883510521b4a06ac9a108d903263cf86d2812f0f4457c408d95e2026c411408b8f0e25aa016c17115dd00ae57a82e31819003e0a582ab009e03f2004caef0c3e186430d8af300560b9c00485690ad6217c5758af70a762cdc2b181c10f0e03542da86090c26003c01689b7137227e457a86950d320dac243828d007602dc358871b023a03fc530402d95ea00242b48af71526035401582e7038215ac30c885f0c3e186c5798aeb001e1e1c54280c90d52278c4da86e10db20544298853b166e16ec2da8b67005a0adc01d80b70072022c11e86c30616107428c84fe81170abc4fc85a50d32121c1468acd1636073c04684fc805b16ec2da861b15e60dac4a986c313f1003e57b861b15e629cc57a89b50db2114c4d682b706d5002630d8af3001e2bac05e80c903820cfc01582e70f0e03542dd85ad0b6a16f45b3861f012e26544b0895d12c62bd41d78909100e002406a85bd0c362bcc0078aeb03822bd41d78807019216ec2da8909012e258405e802b05ce1e1c2d686090c262d9c30f8119023a0ec401682390556035c11f857b03fa143c38f8b95029e022c22e84fc801304c407783cf01021e7c11c802d091e190c15982ab051a2c5c024823f09ce1b4c4c98a5d14ce002211ccaf315d61afc36087870b7e1e8c3618c3d02de08e418f80a501521c7c5ca40978c362bcc0078aeb0d7e03240e080d50b7616f457a83af012e03542de861b15e6003c57581c115ea0ebc40380c90b7616d448486bf017a1b0401582e70f0e18243098b670c3e00ec11f871f06760a3414388d70e26202c1f589ad16162dac31c82db0f461b0c36980d70616165a31cc90907622b3401c8bc315e1025e04b82ab12a60aec37589ad16162daa2cbc57b0a1e13fa19dcaeb13220cea11fc90915d60a9c18f8af102ca) (ReplayFast.packedGroup 6 0x157473b45478a8e2bba0fcc6c10dc619c456188f30d8224b4434883f134221ec0fc8a47116d1b8e0d781ab10151ac63c38aee8d4b1c3c400468595ee125c06e465f92fa261c05e899505690f9e18484830829037657b82b30c021dd206cc0d901ba0f9a32dc5870c93129c2ac46458552014c0f2464395ee15a416d42b595d60ec415a82b28c7b114c0fa463b94322bba318c0ef0e6d173e0a781e7172916f657c83090e2115de4ef89dd08c11536341829f0215151e54989af0b75146e00485e486530ca468482f505ee339459e8d0a8463046411845138a121b8a27fc1ad18550d661ac84f592ae307a11fc957047d13c639a8642898b18f457b44af9362303a245c58717d511b623285ce86db0db4579444b895e085c4a7444995022e7c53d443b8a262bca1d2c3a50c9110a6389846c8167020405943fb8516309a1f7c33d11fd0ce65ed82748667007400c8206858b008c00f82068523039c09184f48513011c078427195f217cc2db425795262bba126c5f10bc607a2120c9bd15f106961f8841082670c2c41b883513322be201ac44b089200d41a1834110f204cc34d828115d50516523868515f104ce1a18341006a21e422581a515d6260c57a40b181ae2bd201ac03515e62b0c05883cb15dd02c657a80b115f217cc775803515e62b0c78783331bea0d0419c844108761124222844b10d633945778adb0fd61fc409980b115f2125457a803515e62b0c1a18341087611142258adb15d60a3445181450a8e063c40383ab130601f401f823101e905165798ac3006a2b6c146844915ea2bac613843b088a228c3f887eb0f0e15a40588af9092a17cc19c844110d615642bd8583028a2a4c1208bc1029205ac0e6894b0c020bac1858301056607ec06b809b081e08e44798989091e29fc4c684c48483112457a8aeb184e10ec222844b0f4a01f426480f5083616fa0a2caeb0ad2125457a834306820b6c0a280130292252c3fd41458f4a0eac03e803f127904ce1468af71da60d5c549827502661e9440384ab02d6026c56e8241003e008c043814516f2081c40e82571e76391470486691ad60bdc17a800b1a6234f43a5848d0ec214b457a855d128a2dec4a48e151c5629f43b68aef18ce2bac579878715860c2c12683fb1cb2399473d83710f0220bc7838ef502b60e9c4668b711c2237f45ad836f15ce1652126c40f047223cc247824d14fd095e38882eb0a6602ac0e6424d91761312120c09b15d62bd41f88c21060218ec2de413395d602c457c85f3006a0ce4220843b088a112c15c8099130601f440e8af30f0e2b0c09988f311f625a451c880b18720c2c28687d5187a1d0c230413395e61e1c3778a1918721e8a058c03515e62b0c19c83430682110421d84450896291c05889bd135e26fc57b824d0d320a3409988f311fa25a42298af5101619c452d8aeb008e0c2c1d5856908222bbc0c78c33172d04ce01a8af3158602c44de824d0d320a344d78af7137e128c1a18341088210ec222844b10d62bbc1e58aeb0ad22bd44518b19102204cc120818f100e184c1d582b901321f545e6413395d605240a781330755090626b8731039902c657980b104821e1c577424191f62bd44358c0f15ee20dc3178af315860d0c22287d10ad22bac12086b109aa1e92058c339148e00d45798ac308821114225886b016223f44b4880b049a25cc3ff87fd01361f5423083d1177622ec45e85f70bd62a041a48aee816302c4575424d8f0e2bba0ffc8bd08ee13bc0de8291150902c601a8af3158607fc12b848b0d3209c415c87a501622e1438b83e115de111456181f505120a343f587f115860ce443583ef01362b0c0fa8339088210ec2248445089621ac4d0899f047209341628c050d0614bc085888d023a0ab40ae81450d6e207450c8af515ee15dc06b43ef9312123c4c688bd049902c613882b90f4a06ec5798ac304ae122c0fa8339148e1104222844b10d61fcc15387ff0ffa2cc404d80b10d06118460289a1133e26ac0ae831f15de207455b4289861620fc51c427195e62b0c12b848b03ea00d434c81ff0672291c2208449088a112c435880b055e143415d87fd0f4a026c05887d508c23014577899f0fe213bc41442578672291c01a8af31586111443587150d022bbc3c3851315b620e43f881f50ffe2eec52d8c05133e09361a4889283ff2bcc561844503fe0c2c41f8a3903ea1e1c57741ff8a72153419c8a47006a2bcc561844108761124222844b03fe1c5433885a114b6011c4d0824d04e22bba126c09b03ea2ea431841ff95e62b0c1a181ff05721a3c2fe8af70a362fda0ffc03515e62b0c24586990672291c220844b10d6202c157850d0dda1ff404d87d515de118460287dd0fe2267c27786c4806b2bcc561833906861104222844b10d61b0435f897512da2bac04d8035078a291c05884610d06042c15382a904ae153429c8241101627e424586a30dda30ac0fa875702a21c645ca8aef03fe0934446425795e6112c220896d067200d4523844515861b044ba86bf078a02c423086830a5e275c04d810b054e2bac1a0843b10d6095c31787e315ea2bcc57b8aef0f0e11743e883e70d62240426980e1100e2c6c485425795e6112c220809b12da0ce401a8a47088a2b0c36089750d7e0f1405884610d06042c15482a710d6123c45e88bb0892))) (q (q (ReplayFast.packedGroup 6 0x2bc457585f30dea242415583b104ad009e1fd802701ca0e5429c402785b62bdc575828110d6009c16d8af710d60d2c1cc8a9515ee2bac385834508be0eec269829700ad009e29c8b4705c601541fe82b5004e0984048807a8a732bac3858aef05b60fc443083ed0bae0f9456789090dba121c21b82b30e32114c15e80b307862c54368863687cb17cc578402795d621ac1d882b30e362b7c013843707370aac15d845286970b8c1dc82b4868b2bac061c0c302620464558405785b60fc41fe83e5086e267202ac2db15ee2bac5a382e305ca0ff41d880910e3603f44d9802700aa0d1402b834a84af009c38d423d95ee125416d83f1184617cc57841238a661b0435f87d30fb6064c3d1839b0246064c299839b047a186c324423d8dd20b2c5758281017a009c38d811916f21f6c3eb80850d7e1b040c987c70fa631dc1708cf70e6633fc30f8e8318ce241c60989cd0a6614e41f786691c1237d41cd87a3047a152412b8a9514322bba12bcaef0d821afc3d18aeb0fa61f5c3ed8a930bea1e243be423d8aba396467b8329001634fc3a58d3b1aa619ac3a987611c8a14b43b38f3b1e1e064c60a85591292125470a8ed31c56276453e8e651cf628240ad88431dd62bbc31487dc824708f400081230ab209ac5778a93187a17d43de423d8dce0aac0c987d30fb61afc36087a30dd20aec25589ad13f2206c31d823d02be095c18583f10a7629ea3dec16f11e11df648483b08dcf2bac03c8af08a770e5c36e453995d628cc02287cb066a0e8c1d684f105562714041439b8b121b0435f87db0fae1e8c43586e90fa61f1c1cd8aeb15462bc21cdcaef152628642fa839b08a62bc436c819d053e026c3be86370dce0f0c2d883f1153d14ce2b48af70a762bac29c85330f7a2a8c57847bd8d821afc3d187d70fb61e26578829f013617cc0b28aef015a13f450c86299492114a29dc5711bea064c63b82cb18ce2bac483808519ee304c4e6832905c21ccc67f861f1a7e34ec6a9866b0a7630544a4800b0e961d4c787856915ee14cc2b7856305021b0435f8e830aba396437480bd0fae1f6c1f88af11a8a0a7c04d8079154617cc34d87890462139c79d8aef1a62308c107886f0f463914327854f1432194c70484531bfa19a43b08a490c510d0e2f3839712110d061cb8a7a85970e4c23c8adf0dd21f4c3ed897505962bac4ba86c10d7e11e41a1834107261ba43e987db0f46206c566863b051e021c3d242cb95ee15a424a8acf05960ff231dc21d0c751ba605e8aeb0502275c54b468d8d1e2392333c3430071148e3d18a93089111a622b82b487fb0b6c06e43e995f212542c388d10b6e07041d882d5809603f2165c5f70fc108c6242868c845703bc165422185aa0ad2042caf1010a1f4c3e387db03260a741108213041e084457a8aeb0d821afc5778af904562be457581d315f212542c38c1d0462003a115caf70f462a4c50c8449134e26b40fb89090db2026c60e86370456003a1edc569182108ae2d883b0844302144128af883a707ac025811b007e11a40364085817a021430d8af10426182c575417585561a3c597408595de021435f86c1078a1f4c3eb87db0ad22bdc5778a9314320f3422989ff0db2278451540858fa61afc36083c514ea021457587af05020a8c3e380bd0fae1f6c0c98af515ba05d435f86c1078a1f4c57587c70fae1f6c5498a19079a259c229896f15e227fc36c8be30dd227bc4f6822103a505d657b83fb07b62bdc575828115ea064c54a896708a625bc1f482bb15ee2bd457582810546064c2fb8a5915e2026c5f1807909ce05d4374822b13de27b411081d282eb1ab4212873502a21ef44bb87b313561a3c155848508d60b740ba81e887d328ec01586ed07d10f6e53c8b1915e2026c5f18079041e139c1fe800f055604645a481890076121c242886b08ce199c077875712160acc1ed83bf02a22bdc0e884cf0a4607a21edcaab078a0f6c52388b5106e27bc426475783ce053c0e843fd95ee2bd41ca82dd0c060ff4430460395ee0b7430143e995ea1ab421281510f7a25dc4538af110f202cc16e83e882eb05d443041d3878622d2042c7d304d61afc36083c5010a15a457b81d30fa61afc36083c50fae1f6c0b78aef13fe20020e9c7fb15dd021631087d30d7e1b0413582670c2e184412f80bd0fae1f6c0c9875715de1afc3608af515d602f40b781d301fa046408f87d50f5a07a43d980850736114c0ce8af70ba62752042caf5078a2f5450c85d715e22bdc042898305c6275429183950d5e0aac2a481888fab1afc36083c515ea074c0b78aeb0e6a26b44fc8af117c62cc42438a4707d62c2c41b874318051d5e57583c50eae2bd456e8aef15ea114c0c987d503ce1bb439a47d587e2114c15d880f15ea0e6c14787d5005621841d887e2901f1fec57b4801935a28623abc3c50eae29e23fdca9311e217dc1e647e385ba003a3eaca3b0eaf17dc478474390e622d20e9c16f0d7e1b041e28aeb017a013c0e9873513f20004578808513060aaa39ac6ad084a2162398c74f0b12291c5488af88b5b175c2d68a808e330c2c55c471195f2125447446f3853e2aa22a3caaf143e2e2453c41f995e207e457585470de51c3e4c187088de72bcc14f80b90701151e0fc8af3155e151c57b820f0422268415b86810b221c2457a46e3926e) (ReplayFast.packedGroup 6 0x1ae40f78bcb0b291ae663b82e104ea194c5758907062d1ab615583a116a90046241809b060600422b6c3570ad907b60f6886e8d3f014c23e89ce8cf715c42ab40918232024408b432d865a19ea342caf11a8a084c6988d6b17b919be3378b5a8cd733fc5ba4225844a35146ab88708ca70dbc5ad8af1042635aa324cb5115e118ee19886b88c6b00d4402462f8576067435682ab02a2180a314ca930be62be44d7850e8bcb0084011801d15ee174434245998e2e2a422aac6230c4214322a3c2a7046d14ee1f18476825f035c1f88287025e2a5a29cc9f9063514ce7048669164d01960328075081d149e44d8af48a2b3424685876b0ee22c12212c419064e2ee2091c77f024506961c981a4821337d44a48ed31c1219a470a87610849041608281091135143e2fb85eb150113f62d282ec8153029405481cc89d72bbc3c3863689331b843954261894629d456188f304c1117e6988bbe884b38ac4fd42638bee098a201c579065d0f964de88370c5d0ece2c48558873717441cb85eb0b8d0e0e1e2854686b302e4575433990ae34c4327835706720dbc577865306b228841878005040d0b5e16b8aa0828f051c594434b941224dc32086de868f0d1c287851513150c8e6858d091aae356451087bf06450d1657a85d112150cb65c78896863323ec47e8af310061a7a186c0090cb50b2e57a85d71526265c48f429782ca13f2141c16f02ce0aac15c8803055e0f14212427f94ea2be2130c7dd15f1000e510800284af3bd43c88c18847b159c1964235894626bc2cc423395f215ec28184fa843f2bac00c801d007e2c3c54b421d85b60ff410dc021056907fe05d80bd12f9035643380d4837b0e5c1f8841483570a9c18e8af0831b0e7c3d5416982d2041a0aec9af1431000e1878af100062bfc15941358356167c35240e981d2038448f407180e208da091c7771242081a07fc8f30a8d0326595898a81430a0c31a408795d6046457d407b86021064206405795ea115c49e400d8d820032013caf705c6141c52f400d95e2015c00680270dd21f4c3e380bd0fb61afc47989a115d6119c03d852315dd01ee5758af903262bdc2b4849505b60ad401082e30a0e0ff4385846b0baa174c09881b50b7e156427d8617026a124c4c540698f46286202bcaf115462baa006c0270fa6003430d86bf0d82030a006caeb004e1f6c00684570f4e1202006c08715ee01ec24e85d10ad21ba405e8193001a086c597814909aa11ac17180a10569003605e8aeb050201ec043802715ee015c2b486e90fa61f1c3eb819300d20b9c16e8aef001a0adc01d80ff0d7e087a006c38305560874006827d0bca08cc578406995ee12742e88569155e13442698151085201a401d8383025501a657b849d017a03c4034870b168206f441d89f881870f1453a4087804e1f4c3ed83d915dd01ee02b80270fa629d202bc9bd137e27e2013c057004e2be437487d3017a1f6c0c986bf0d822bac03d8af70ad20f145788079024609ac06486c1004e2be435f8087078a1f4c575807b15ee048c1358aef07ba1f6c3eb87cd010a2bc414f80590ad20a0437480bd07de00ec38d8a4707c2046407f89f9135a2c2c31e83eb106e29ec58c823505ce149c5478b410186152426940c985561a3c0ba82bb02ba27e44d6863d07e22c6426a82e70696167c064412395d61f5c3e980270d7e1b0403d8af715e201e457c83c50ad2015c0c6887915de00ec07f802715f2021c3e68aeb0fb61f5c3e980850d7e1b0403d8af715e201e402b818d041e153c1f08a47078a2bbc1ee8879053e15a405e89f9135a2c2c1f5883714f62a3c06187a500522cc42438743180503fe37683b5084a2f22061caf9148e00ec1e2819311de1a0c56488eb076609fc0ff84bb0ed60c32043caeb15462bc203dc6bf004e2be436087e50fb62bbc158880115d62a8c5784057800227e40138af900ae0ac45774057810a009c57c8af7148e2bbc16e856900021f4c05e87cd0fae064c35f86c113f22bac376840305020c6434183c500b22bc439a84eb0a9a158410485d50ba612144c540278dd21f5c35f86c100ae009c00084a9060e0abc03d85f315e101ee61183f115e20a7c04d8aef02ca02b452482ea804f01ec0138aeb05021ba405e8193010e0fc406188ef0076263c38d40c38dd2021c03d8aeb0d8202f40918909159a0ad424384670dce0e6a043c057010e01ec0138aeb050202f40c988ef0076009438d811d023e040c07f86eb0836030c2f98af08187030c1358a52810f1b0435f87db0f461b9c15582bb010e26b431d41238be62bc2061c19302462d942c180c28247064c2aa82310bf1030e2fc855280f7015c36086bf0fb62a541cb87a314322bba02bc02715d60a0437487d30f8e02f457b8569092a126416d805707320d2c385834507760ff426a811900aa0aaa02bc0bd004e2bac04282810f9a1f5c0c9807b04ce09ac147805707ca242202bcaeb15ee15a424a82db09320ec438d80fd00761a0c02b817480f72bdc013849511c9015e0b7873080ab00ec38d402782462bdc24a8533010a0b2c57586c110d61ba43e987c7017a1f6c013812315ee1254299808505962bac140886b0dd21f4c3e380bd0fb6099c11e80550e1601ec54a839900ae0eec061407b95d60a04091853315ee125437480bd04d608f416d8193051e)) (q (ReplayFast.packedGroup 6 0x1dc57b85671ada02e41ab885f0e660bd43738d3d05de2dec5788945053e1e240228281030e1d5c107821110f20edc34782d911821c2457a809b072a116c60e88a30f6a0acc523830b0b7222d203bcd6d034233dc1ab83290e661b9c69e8789008316d4177403784ea2bdc03b8af508c6099c45181cf15ee01dc01b8af505ca159c563826b0f0e010452882630c91010602c8af505ca118c56382670f0e02e4020826310c2242c1fa802e80830164563861b01fe2bd423188a307c609ac12f878701721fdc42f8a4700820b7c48582b307e203bc2eb85ad000a2a7c4648aab0c65073e57c81cf0be62bc20e7cd310e7a31dc170873305ea34f43a580b907d21e244a2837306d21cac1b7403795ea0b942318567158e099c135826d0f0e02e424a854915f213cc02c828f15e21a3c15b803d006e1b9431e835d0d0619244608b1310be0f4203bcaf70c362bd417284630ace2b1c133826b04be09b43f78787017207dc51e897b08c20b2c1cc8395039e1c2c57c80590e86192403b85490d1e00f401b86e510be0d7434188c116260f4203bc32f09b201dc15583b7007a00e45c5835c8e172bdc17284630ace1e1c05c87dd00821c2a414cd3f1289207624185b284eb31dc4838ce505ee0bd417082750eba319c42b836f102e2ef240dc2e10e65205e69f8d3b13d50b3e0b682ce9023046404080fa8fc7002c3a58d311a791d760058d3f0e951d3e63b8907017d1b9e005874b1a6234f2362c50f0be62fea356c5890b0e1d3a34fc2a90d3d0a6e376829a8c6b11dc5828a3f1169171640e88dc8b83180c2a745538ad22e52285c15915e905d62e783b082e31394269415988322752045c08b15e90396403817481172bbc072808b02b22bc41cb800915d6138407286bf0d820f14561809b0bd602f44ca885f090205c43fc82b113f105c657b87fb093a17440b8800111f619743dc84370b8215a20b8caf70d7e1b041e28787148e27e427f86ed02a215a423584d1078e165c2e2840c82b32bc41cb800915d6138457b87fb0ba2142c0ac885f15e2127435f86c1078a2b0c2f580bd03b2000447d865d02e21ee42a985c10ad1142e5788af70ff6084c2e8839715d61afc36083c51022127456183a50f0e026c05e89f9101613fc37684f30c5e05442b48197007611ac4288b95051a02ac351850b0689022e35f86c1078a2b0c15889ad0115171627286c489c3115c31a44b3809614d20accaf101ca056457588f315ea12cc57742578046095a259c3a515861b9c57b87fb144e085c2a74159817a2bac57a8af100220e940ac84b30a9d0566241810f0eba0e9400885eb02b21f8a072c0e515d50fae0298b6c81cb03944fc83eb180213820acc09b100e1da40ac44e195e229a425784e08b672bc404d829f0c9226aa1f5caf10b8a002405e83eb08f220744828af487d7039405e8aaf14ca2bc44fc80010f7229a42e185b30b8a0fac60085f70aa617042578af70ad11706173809b0c4e12bc5288af5184a0e6a2a9c9f9090e120c60083eb106e300c439848e86d70dac28b44e195ee1fec57a40e581ca2bdc21486d915dd0e6e15983b1009214ba18bc4770b5622d20acc3ef0d59039638988170dda03940cb8af515e229a45328a6b174e2c6457783a50c5d039663b82e10e660bd467b8cff0c3e34fc4a2800b0e962bc45518d6b16f60dcc53581bb174e076427f81510ad212740048f0f155e241c72c8d450b82154c2ac80e509e62bba072cb9502b20e6c2d98bc5103a16545778d311bea3a0c4aa82b11a723b5426b84d1062e04f427080ab01ca0ec43dc8bc315ea391423884850aba11b4437884887371274004839b15e9205e2b4849d0012062c2ac881709e62bba40bc1d9037629ac5d384ff03ae205a355caf713fe1b644f086aa902f05445ca47f795e20a7c02c823a800f1fdc0034539958614e2407caf5072e302a12dc25b04b2206457a8af70fa2140231fc6a316ee18fa400c56b0ace22723b7c07d15e9030657580c113ed1ace6848d0b06661dbc35947fb80121f7a3fcc85f11f612ba3f2c7170d1500ce019805d0a5d14f6107853c8ac302e41d885608b8f002425385c68ce72dc4599838d0ce51f8e1f787308d5b120c35647db95f20c142c947d787860f44523867f0ff1196e0c5865a8fab3b4c76e8919158e2ce23b5c3350ea200f453786830ed60d723e9c68f0b811e0e50887828deb21e437a82aa8e1b2bcc18c870d13591f3627985a1055d1f1e57c8a1b12251ef61d285fc88470d8c312835487db11e408841e183c229b2038ca25011e01c212bc01d05fa06f2104c209084501d60ad825680d701d403583ec8c0b2bc42f4860486b70ab41ad41178236013408b46cd8d9a2bda13dcaf30c42216a0c3c18704f51dae46088ae88232a543b584108f57064c13941b7836e19123c4ccf70d2219aa2dac94516f511862fb85b514f10de6341837908c11dfe57c8a5505d91a7e34f8205139d1df62bd85831605172657b84950b911dde24389ce8c9f283c327477181722baa3b5c41915e91d762f5875c80cb2bc4049806504751d761cb84128eb304fc0e447438bee23c239aca1d06f51cc600887b88e5731dc5758907062d1ba641f8a4714b51b9e4d7808a8dbf23cc0fb8ae08da310dc09846b98eb21d741c68e148ca7179c569459599ca31dc17082750ca6) (ReplayFast.packedGroup 6 0x249427a42859cca0a1449147339a9a1c2a03ace650eda39ec4ec8a0900e91cae4d084668e1f0c2c24746f388f22cc232ac2e506b909fe251849504fd189e2978af084770a9c11d441587e20e4c20a439b816e0e6a2e7c5690b9d082624389a10136189a101cd091a16080c1048206888321ac243844112f9146e1cb851a84b72ec4351425988f22c820eccdff0ca9070e0e1825904b5070e0d781c303b20bb212cc25915e2090457a80b315ed096e57586f311f6096c2b4824115ed096e579808b11f62b0c0ec81af15ea18741cb81c305da0b9c000824115ee17442858a5115de242c1d8878715b6274412d814a8de712743fc8af68597118c16545df87322b522dacaf3017222222afc1fd17cd08c62f882308ab7291c580439d8b0e2a2217dc2ab073a0bea293c8190f31044e2b4894a81a30124068811288fb3bf45118efe87cf0d5c3c48ce487130c242f9848315b10dee04d83e6866f33dc2da412382461dea18ecb4b09ea04361c68e10821711f40874095812a014c1d880b50a69017602e8af48133026c017405d80ba09ac1338771012602643878aea8133017459d826b0906026c3b880990942051c312803315d61bcc17e810b054a2c62085c05d167609ac25081470ee2026c30d8aef15d61bcc17180330c4a00ac0ae850081331e1c577409380a20c7202ecaf50ee2120c04d829f02160144575819300f21f4a019caf90612161424a80a301261804019805d0906013404d873480bb2be41848585092a16f405180930c0200cc19b86970132120c14f80cb005d00ce5798af90612125405180930c0217cc2c285df0b7a08cc241804d013600cc19b8bd915d500ce1bd805d071200cc08680bd05320ab42ad82299586217c18d85268167084c3fd409395d62bd408c848301262be42c284950b7a17cc4898a270166052c11481108ab7157c581860f0ab51b5646a891506dd162e3d2858a85ab046c16a46cd894626bc366435786ae2dd436a8a370ad91c2e69884111a8a1dea384c7bb0f6e1f044618b048deb022c56d46e7926e1b22372cb7503dd1b261c78b4d12310d261a484ef15011b0e3bd81ee8d732bd41c9890a884f12a4182891081472be42c284fa81071aa4051808288431eb45c987ad0842109c0f4469b9a622562302c2170c091a361f5894486b712141ad4667890e2684329464d8c320a3a325c9a111ea25f2317c48708f21a5230fc58717e50b3e1678af88b8b1e1c0048ac70a450186031806085c30b845ba86d5146e2eb22dac81b19fe1b543c485ad99ca2eb229ec36f11aa1a4467240418e7a01020c3c3a907d61d2c4a2818684b70b9c12d44ff8f1618ba097c12f15d502fe40d80be89eb38b453e44e19c5a2c22257ce2d0d9112667158b0888bf255435c445b92aa385a212c9490d710da66b183688823358c5ad4329865234f21fac3291a7d002e194800a85eb0bd469e43eb85ea34fa1d4c2f500150de642b864c86df215c69d435786ae192a1a9c3570e650b86170864a86a32d4c2e240c189ea117a00ac015018106460c886f48307060c212429795e22be40568296869f13d45df42ef83b213fa16cc7070ffa1fb43f4429b937e0a6a152c8f308210a3e1c984e085071b0c5754231854a08c213aca9d138d04d60d6813484e7239c579408d8bee02320d3c0cf066a069c01c426d8b120de212ac0d10ccd090642e84ae83c307740f040779ad60d5c39982f50e9e187c03b42258e0e1d6c24c40778eba01da0f1c8d90819073e23c8b82805b00b41ab873305ea35ac633874f0fc6187c03b40418e96010203bc2ef10522dea01bc2810f5500b601b802d094609d405c8b3b0c2e184403b81a1039e1e1c3f7825f04d6078c1988b4f069e0d441a980f301e203bc11284a30d821afc1e287a315f20d1c52f42258b422bc457a882500f213c457c82ab15ee26f41418b2e83c700dc0e780770c422cec016827509460214578892b048224ac33d8af903c6217c3e685a5090e2e0a0e7c27506ae1ccc17a8d6d0dce0bbc5bd873305ea1a446988d3d128a2dd4633874e80ef33dc194827518ee0b8439987890eba1cac40b8bbd18ee0b84399878906dd00de016803709461ebc58881a106622ad201bccf7065209d463b82e10e661e243ae8d3f128a0dcc3958c14805b01dc01680b90502064c1398af0805b2bc40c9829f158609d43f78077006e2a4c37080b9005a196427580ef050209f41098a1915ea07dc23186e114621c1c3f78045075203ec24c85710232046c3b1875f05be07440a7825480ef09d401b80b915ea118c03b825f09e20114078407795e209d459d8d3100ee00dc54981cf11e6026c57a8079053e189430d88fd044a2a042fb81f71a8a0a3c698809b053e35b405c84f30b3e31dc170873305ea1b9c69e82ef1aa22dec6b289451aae35644298aff0f121efc4d583eb04d90a3e57c87cb0a7a0aaa136c4870fad089605c82150f0e2bc414f82810869073e30d8625017225ec50c821515e20a7c1c0418796f60bba01bc2751a6200dc39e8af718ee0b8439982f51a7a1d2c0c387330f121ebc0d08af1041e08441db868f1621061e4a28bbd03260a0402285671a6202e469c8af1053e1a6c1078211044a2bd41db846305ca0d746a28d4d1ac2355c57f8b91044e2c4c42f88f70ed61a3201bc27515ea118c69880371676))))) (q (q (q (ReplayFast.packedGroup 6 0x240c5788af90316015c06c84f308a5036657b82e503420934231856717aa2c64165842f00fa1a3c26884d30a0204ac1db8a1300960fcc5c1405780121cf200ecaf5003a2be40218ac30f0e240c2798452803b157472c8af115d62f8c3348e091ad637d463b881b0752036437283eb0e9612343b08e450a5a1d9c76a801d1d06276402b8f3b00863c3c42f8af71586026c1548ee90d1a2dec3fb8e651cf628240ad8ef50f2a248c7838efd1dfe14a4295879d09350076021881315e22bac04d80bb15ee11e459f801d16c60e4c2ae8e5917c619a47048d6b1bea31dc40d83a901b21b941f5874b091a1d8457c8e450a5a1d9c02b8f3b1e1e3b545618ee90f0e2c6428589f31a8a1a346988b7b1a721fdc6a68e6515ae39ec6fe83710fd9036663b881b18ce1d3a02bcaf900862b0c3f786f480872bd4575878715e22be402180d91c8a01142b880571da626bc5498ac30682157463b881b19ca0b841f581ef179623544f583a90e9635ac5bd83730c5217740c58be31dd2396442f80df15d601142b889af03162bc45f1809b00121dac0e783b30da21d1c43b88810f66270c4da40df9e7605743998f0f00ea3a0c5e889751865036602b8ed30aba31dc40d8ce505c20fac0f78bcb11aa27ac1d4874b1ad62dec1b98af9008617745788aeb17c638247748e591bea19a4212878515761d9c72287f71cca39ec1b8878101b22be402185dd1dd2015c769855d1cb235ac63b881b19ca0b841f581ef15862f2c46a89eb16f62bc45758be31c8a1fdc7328e7b00120a3c7418a0902b63bd47838e091bea1e141d4874b06e610943348abb0ece0dc43c08f0f0e4a12441aa85170e463c0c7788edd126e233429987df1bf9036679d87331bfa14cc78787aa80af157472c8d6b18ee206c67282e107d607bc5618787179623544f58b7b15e22bac5f18d310f4a2be40c585cf1c8a149c7328e7b1c122ecc1d4874b06e6117c02189af15260d043348abb0ece18a45e88e831412190406f8d450ef61cd4555815d11f623f41ee8f3b01363ba413a8f0f0d9224dc46686f90cda355c6ac87b707ae07c442f87c11045010e57a8d6b18ee206c67282e107d62bdc57580571a6225145bd802d03de2bc469c8ac30f0e2f2c3d281a10ad2062c76a8be305523ba457c8e590aba118c1728e4501be3cec0708e83049a0e9c4518efd16c6010c16a81eb097e03621d3cf0f00e909362708af680af2bd45758af11a6215746b58c7710360ea467282e107d61d2c6fa848d17c6382433487611daa07bc72c8bcb11aa27ac5bd878515761d9c3d28dfd0a6604341b88e59119a0e9c5758af115ee037c79d824d15d62bc457c80df1e762b0c774878700ae3c3c74186e6849b0a3c74189371e1e1672070c28f00af15a40c585cf01360aa422b83930886113400e860f00ae1ae45e8869309ce03bc07085d7049a292a06fc4a5074a037a409c97506311fde6fa8e090cd22e023f6c7810a661eaa3f4cc671825048e091866c8fc7230445f8b991219037e15480de84eb2af413a446d8ade11b206fcaf5072e062c2b485cf0ba2142c0ba800f05ba203c45081eb05aa037c06c47df99ca31dc1708d311a7235ac5e587a48fa71ee43fd47c1947e1b42390cac707b513860fb85df163212842804499932a18e2125c24b1271043672c87211cca126408684e088d3008400f801915d602ec234407588be149c29680748f7b11dc54f47ad81da0aaa3d5c923119a2c92066c09b08f20332293ce091766149a3a3c597180d1b461e888b1090e2dfa12cc0bb04b112de25b88c689372bac1d8849b13ea2c7c368449b95d60b5415a416995f2126c0b4434183ee0d0237ccdff1c2226a22f6c6690df107861c98479159907764ac86fa83b735640f08d5681b7076c0ee85ec81b3247c06c80db10251cfe0e7818a8cb72be453f87dd0bee04e225ecaf91822125425e88a48b1723e4291457591461c42293c669169514364ca84c8839f073c5788aeb15862a4c3c3868317061d1c39f8681033a114c2ba86ef13f211020f8c7470d0230f20f2c75d1bfd073e0f2850d03ca26840e78af10432085c42f818b0b161d1c34081f08a1b1d9457c41f18b4a149c61e41e5839e2bac5788af504262d0c10a8683170611c4242850d072e0aa40b6865b121207942b785630c3e07c43d5450d95f22b0c0e1850c8f570204122478995ea39142ae8b068a1b1d3439f82b10a1909d64c982748a1b27e428641e58b0e062c0f241cf95e2073c4128af915d61a0c42f8b83090e1fe42d28788839f2bac34181cf15e1192e35f864a82cf2b0c229897e81cb21e40b380e48f4b2e6c38546738ce639323ccccff0dc9133e2e984ce8d6f16242c788b4836f059c0db86b68f170e942a747339a8a1cca3c4c68116891d763ae866c8ee3121c44a476b83421ef23b2c78715860f622a1c54305650da646a836885270a4c51a476396e213821b4cd451a9a1d741b4406f85ca174403744f5976613d218ecdfd06391cce46a87328ebf23545cd42cf95f217cc167431d88b60c723aecd310ef51d6e24e88e2850b1e045a582848e7b12745e287de8e6b26bc3b244b38a2e3c3c391449795f2142424b81650bd20baa08ac08f0232045200ec01d00360ec405d84b280b7217429340318062016c29746d599ee0cdc4ad86d48deb1bd457944f59696) (q (ReplayFast.packedGroup 6 0x131c0cd4091803a021457a801d15ee2bac04880a1021904ae2c68230814315942ea84650141043657b801d033e043477483da821b2bdc00e8af1033e0a7404d835909ce15a42ac857f0b1a020457b801d15e2067c1ac829d05aa02cc79d8c671c8a15a42ac857f0136139c2c6886f051e3a0c03c855d16c62bdc00e8af100ba3c3c334819f1a6231dc40d874f17ca34e417a894507521d2c70483591daa3964305820f141637d43a987610a5a1d9c4ec884302b6282473d8e650fee2f3c6a28d4c812304ac47d88fd01222bac57b8af1003a0a741ac82d50136139c30b86110f9a0432095caf715e200743c38aeb053a0d6416a809b09ce185c308810d04d601e4561819f163204ac57b8568825718bc57b8b490d2604ac1d88a51028e2152095caf705c61474357409198ee206c1d48aeb15ee2bc400e829d06b20b5404d84e70c2e18440868c670e9e2f941f5874b01661e1c72286211d06097c79d855d120e2b0c02e8e091daa067c72c8ce50b9e07bc2b48bcb06de217c33489eb00ae0da4453837301c20b8c3b08ee90a5a1d9c4ec812b181a174c0f48b6f1bea1e14787809082572bdc1718b190c5e142c5a4824c821b2be413885f302da07042c080818102107412240919daa2bdc3348b63050901ae24180530121015e59f849905050076575878715e200742f9806b0fde2b0c1548057092a1f7457b81f706322a4c3708af5017a13c416a809b121205842d884ea80af01ac5788057003a05b42f9858715d6043454986e115ea13c40e7410d803a161c0958af10be60d6c02b816d027227f40358ac305522bac57b88d10b020ec408680bd0795043657a809b07d2139c349841d01020ffc08684c882571e1c03587ef1586007409584a30fba1c3447e88fb10061d14351412b95ea01ac5788057003a05b42f9858715d604ac54986e109e2073a095caf1003a17cc0b6805715ee16042c388d102722bac1d8812b15d600742c3805715ee2344578816d0be604e41d889fd00d62b0c1ff8693017a0f2a095c06b15e22b0c1548057003a17cc575812b017a0f2a0e7c09b02721fbc56182a9052e05843ce82d482c30fc41598c2909d504ae04d8af507d2139c0bd88a3083a0204086c4650489037e1c98035120901ae561806a80eb17cc154809b017601d41f640a5890e123a03ac5ef0316161c452868b0ade0d1a035caf100ae307400e85f30b0e2bac154806b0012129c1ad88a515ea11b41d283470d0e003a035caf115d62f8c3348e091ad6339417b8c7705c20fac0f78bcb11aa27ac5bd83a90e960dcc3b080a51d06015c00e816d0be6161c72c8f3b15ea39142ae852d0ece01ac0fb890902c23c3c6a2873303ca2ecc29988cd021a0d2a035c06b014a2bc45758be315ea157472c8d6b19ca0bdc63b82e107d607bc3c38bcb11aa27ac5bd83a90e960dcc7228f3b10be026c1548e8304ea062c02b8eeb003a05b42f9858714321bbc3ee89b91e1e27f44fc830b0d2a1ddc3418c0515b607543f585ab08fa1ccc03a8ed3096e154a052caf115d6037c5788aeb01760aa423c8bd301360fb400e85ef0316015c2f9860f088e0d1c5e88421114a14dc5ca80a51271037e1478af480d7007457b818b07b62bd40048f3b1ad6339417b8c7705c20fac0f78bcb11aa27ac5bd83a90e960dcc02b8af115ee0b3c00e85f3092a16dc575858711a2026c12c8e8309723b547758e590aba34c43d28f0f00ea391202bc12b00d62bc45758be300ad01ae5788aeb17c600742c3806b0be60d6c04d82a91586062c09589af15261e1c57a82750ff2217c1a089090562291c4fc873f15b61b443a3828d0fd622ec46088bd082e1ecc20d841d173213bc159873508da0c342b185f913162ed2035c0df158604ac0048af50aba00740ae81f71c8a351479d8e8319ca0bdc0f78af102da17cc2c38aeb1ad6396463b8be317960aa404d890905c21ccc49c8d3107d6061c4a2877b16f6117c293852d1cca1d9c73d8a090c8205843368dff15ea1574722818b1e1e14cc4668937071e0e443ea87010b9e122c37e86fb08c60b941a6806b17320aca0b0c2a914421e3c4f940df95ea0e4c0c58af1003a17cc57580df0552026c2f780bb08f2079c27383ed0dd6047420d89390bf202945ca412b95861e1c0958af10552240c57a801d10be058405e809b15ee038424a8643093613cc2294161879604ae57b801d03161c84578801d0f0e2bac0b0858702da2bdc070812a82c32bdc0c5801d07b6002479d8af715ea15747228df515d6062c2e78ce505ee07bc00e8ed515e217cc6b58e5918ee2f8c1708e091a620fac3348041128a34e43b08b7b0a5a1fdc3b38e651cf60dc406f8e83179628243d2815b1bfa14cc46689371dba3c3c469412b95ee2bd417284630316173c15481a1049a228c3c782b281c312542f983010a0e0e7206fc39317a1036e41988b906210366005874b1a620ca2021c0db0a8100760218af115d62f8c57c805715ea007202bcac30f0e2bc431489af0dc22a4c04d82a901b22bd41a0885f15861fbc578809b05521e1c575800901160a3c18c897d0c5e1ddc1048c2500960acc02b863681b309d442f8a3115861e1c31489af0dc22a4c3f7815d0e6a0c643868aab12ce05bc4f089ef13da08dc4ed88b50c6e207c319405782c216ba00ecaeb003a2bdc0218ac30f0e) (ReplayFast.packedGroup 6 0x6400f80210569012e57c8af1002e2bdc2c3816d00961c4211bc4750d3d08c62b384d883331e1c561890315e2217c00789a111e60664118883f0706026c2d282370886291c34f4237801e26845788787158608c40cc88f312060e0c42f85a5051e2bd2118c00f15f2005c57b8af515e205b42c389a111e6119c2ba804b95860aa400789a111e6217c0ff804a8333003c561878715e20aa44d088f310be07fc57a8467002e2bdc0a3823112fa022c57c858703321424025834484630024578828f15e908ae5bd87f683df07bc335408d83de0232112c3c1077e1352109c1a306c508163c9815b09723ba20eacedd03a907c670486690ec10246468809083d739dc16041e98e063c120f3c38f0f2107961c78ef682b7056c3c841d582b63bda0e9ce650ee5073e7328e7c839b0ea43a5400b80161d2a0e0cf3b0f2d06de79d872e83473cec394419b92fa09dc4bf418581de1a720c0c1810871060e5ea865a812b291404a417590da1b420b4c3670e8d058e3f7822480e301c45784161894e0d42037c06f15e9051e24e827e802b004c00a41398346060a09ac1bb05dd028630880a0824b182423641158c7e2bca086c5f106b504262b9855e81db109c57c40cd8c0a2bc2065c0a706f1031614d8af8817f13d429340a786ae0dba04acbd3022a121c102404b8236012c07e4091813609c412c408f85ba1ee2046c0bf16e90226296876c80eb15e432a4017802e022400786190f0e188c5498449135e2be42518af100e902265788017051e2bd2033c18b0552074a00bc00f0eca019c578801715e20aa4033805315862be40b68587001e1e1c54988f30cb6187c0478483139d005e57c858702da062c32281e70552014c1f784a70b26005c3ed861f012a1ee4047854f139e06dc1b2826880cf2be42c3800f1342217c57a8089017a2ddc36086bf0056129c578816d0bd2066420282a9074a04e4185848f11821f8c5cc806710be003c4d08af9094e161c202830b091e05b42f48139055206640c582750e921cec52683d70d6a0f0c15e861f0566013c053844b183a0aaa033c8ab0d06019a044c85f001e2b0c18d4067822a187a02bc9f90d7500ae3c38522803b2b1c0048734801f0074575828100ce003c25584a901960a8c16a878709462b0c57a849515ee2a4c2fa87dd03ee2424042858710be015c159816317e6013c50d807915e1003e57a808d15ee003c57584f10f0e019c2518a9315860d04015873f15f200745788629018a0a8c578809b011202e40cf84b10b862bb4048827c818b0f3409a815c811b019c575801d15e201e434783591692128424f80cd15f20adc02e800f090e217c2d28ac309e6114c27e82af130e21cc41b848e8057003c3c38af900ce128c00e86250c36099c135826f15d600ac57b8a930dc213c439a815d06822bc437888fd11f6200c2fb8af105aa026c3a18649011205bc1f885a90dba0adc3d6402b803a2bac033854915e201e43478188801f2bac00e8af100f20a7456180850f0e019c251819f0136003c57b8a930c520d04044802b03421aa415587b301da1032015caf91586031400e8067010a2bac5788079001e2bdc67282f718ee0b8434683a907d61d2c5f18e451e7607bc2ae8e591bea023414787531d063c3c0848bcb06d1003e05c829d0502067c5b0849f09421a3c0078189169225dc0ba8441096a00aa062caeb003a019c2e180090f5d024657880790bfe0a7416a800f0136192402783f101c603ac2b0840d0249019e00e8091028e1fbc3708aeb152603142c380b900ce2bc414e816d0be604e42758af105aa026c1254067818a161c5618091028e0434033801d033e26bc0b080c5003a2bc414e816d04260c4a0b0c73513c613142b58558818b2bc40628af8826b23ec47e8803135e2a4c3c38a310d560abc4d68134828f2b0c3c3814715f20434048801d033e0a8c57582810f5e2bc43148c1d10c62294108820f10f20c04007803b16360ec20a3c0c515e102a60548236818b02443c38ac30c5226bc549810d10be0074042806715d602e45f1860b154616ec0ae81f715ea051c24386390e7e0f442bb80c4828f0a8c04d80b909ce182c09589f51692103c204811d10f2106c2fc80e70f9d043600e826b021a209457c410d95d60244086808d803a09bc30d862502ba07dc57882670f0e2bd4135873510be02145558aa50bee09d412f85b300ae0b5404d808d14a62e5c24386390566165c36e8995131a18d409287eb0f6e08aa086caf117c62baa033caf5012200740cf8af10f0e2a4c0338ac30d8a12f4048801d15e202cc0ae873511fa23ec086809110be09d440180910dc21fbc00e8af11556019c549878700ba067c2b48085076618dc39f83d70d4a051c458410d803a2bc43c3806710be024454989af06821b1402e8aeb033e173c2b48281076622841f8873f01361d1a033c091003a2bc4549878715d601e414e862504d6185c30886c5021a007457880b30c4a02440ae8a930f0e1b14308861704d6097c5758067003a02cc312815d09e2217c1ac81f704d61e1c54986c504be02142d9809b14a62e5c286863880cf217c0fb807906b2067c2e788a10ad202140c283f100ae0acc171802b0982132c2e98977039a0aac0f482f900ce054c192410d95f23074452858702520434007414793de16a2086caf902d2))) (q (q (ReplayFast.packedGroup 6 0x2aac34085a10cee05d44b0848911760f5c1ea863688db188414742d797c62bc2072c0e517c62bc20c4c0b90702083c2a7412b9812114a072caf7001e2bc403c80e50d1e216c2a4818881cb003c578812b15ee159c0d0846300f202e4151819f05020e0402280e501e6083c43c8757076e0b5c1d8412b801e019c7228af110b618847418d31013604ac7048af701423b542ae8e5901720a8c4838d6d1bea19a41a9825905ea12343b08bf513b231dc16a84e708da2bc457b80e100f2026c05c82810c862e5c1b2846088db3ba4040814714120b843fb8b7b128a319c04640818a4202045b14461809e158222dc13d0191015657c80b90546003c42d83810c2e18445788c1d0be621e40c4854900a9114656b81a8889f19b4210444d9d0638246fa866906ae1e144158b6904ed111e52382b70d02177c0b4405595f20a0405c88a5183a21e41a38054860b0c142a74445915a09c61a789d916ba09c40a344219c12092c5af826b069e27642104147961a056c0a342778aba39643b182e1141219045ae827687b738245d983da888328245ae844088732b0c0ae442393b2108a210c78108410dce1b98e61109627644a08bb70427075410944238f020b84210c1c11412108421142779cc2250421c8267084d06de0f38147874e06dc0a342138872084c77484b904ed04b67228e5915ea15741a982f503de25141a68bf513b22dec63b856d07fe149c1708a09161a109c3c98941038239841aa824b0346049c4ac812d074d06a629381a881cb0e541cc80e50bbd10fe6988d4510563824577866f115a10fa213cb8d0f2607042138354855f38243c28d311a8a20ac2ae8aef1cb20abc33782e1115a28240ad81c106aa068c1d381d5128210fc73044419cc225043208438887f19a45ae421383ce084a21ccb8d0f2607041b18427834608de1d383c1046e2262210c4150345084e0e083a7042510765048415961a0e9a11bc2371da9002e202800a881f0ca4005440d87ea002a202c1ef07e90f261e483f487ff1d7c38543e99cb215741ed42cb8dfe09ac165435184d60d421f3c9a10dd1024e14f809287b719a41b843b39c122d7c1d941df860621e2025cd571ab2000c0ef804a83b30764339424b9c12092a1e8c4b91dd22262174c353011a0fac4a28d4505d20aa41b48323179d0ece334876286a339145ae434f8aba0d42179cf03076506a61708a08832b0d3c4ac8dff05e506060d48195030107be1a981ef04350f2619b881b0f310e1e1c38edf09b90f067848be087673c2432b41b79e0e06da1d4cf0709210e9e7838be0873b3b7c77843919dba1c121c7cdff08b5070678781c086f33c3c39341d39576074a1b9c52d03a50dc655d876686df12bc3b34351895e1db2053c0a713d50a2646a89ea81d70a24575402186a203aa00cc01900410bfe25382fe853b0a7457c4091803202421b3c6c30c9d0d961078b7286b7099c2304139883a04e21a8c08d0a7907c61b981f0869b01040f8434b950e2a9c54243459a160b14396833d8bce199c32983f109061e7c4554339965a1052168c219042e0edc2538af7178a065c3dc83a105a10c962b8880712690c4e55982aa84fb1b544ad827c8623174c3be408d811a086a038caf1013617cc44d809915820c0418882b30732128c03883b709da155a188c5f506822b32186c7dd0cf50bfe24a87dd0b162bda17cc6830ee106665618198809f17cc04d804f030507760ee82ce838f15a426681c685df026c4cc86eb09ca13a41e483c709a50b8e4d78a0c85c339642ae884a859f39643c442bd857a29e2165c55d176d0b0606b815481830ce444880c0857b2e9453f412798ee0ccc09342af8cd22d2a154c0a71a990a9639988ac853b17cc19e869702d61f1a14dc66d06461942075c7a50d220c8c67280ea850b172c2ec85c684ff39642ae88ca84fb353433742778bba2bda138c26b141108de11b8ed284df1bfc371426b8aba28ba134c80b12e504f657b857309a2135c09e851f05650936237824c84cf189417f425f9cc219a45ae40cf85fa0a92049c0cf0125096617a81cc849b1144227424b8df23932093c12712b1079676f81e4848b38242f642378972274a10dc35307cd048e09182b2833323ec377418b87ea25120c1c2ab0bbe2c720b6ce430fed051e0d1842282470c04363410b8006048a065cc77120e032a075c0cb15ad021607180eb0991019e0078af30172186c0cf82a308f62bc2025c709118a1eea00bc0bb0215003e00b8af7001e012c3c381468097005c57b8af50096217c0c585cf0ad2019c007883f13422b0c479878703f22c64233808502da198c35b88c117321ae2033caf9002e2bdc24a80668123007c10d406795f202440c1806715e1060e561800f11e626842c3818b002e2bdc2b4819915ea119c3c3864315ee15a42c3821d056a175c5fe8182833302f43314021803e0084234865e81232be400b8af7031615a4186408591e62b0c35f80908097003c4798ac31342217c578804b010a07e40b68621051e2bd20b6c64b12fa02460458382810b012c42f8ac3001e23cc4d0801715ee1e1c0a38af1012225f4042409195f2161c048404b95e2217c00789a1002e2bdc3c3814711e62b0c4818199009620fc04d88b3070616940c58445087e111c11b404b801e2b0c4d088f310be07fc57a84670096) (ReplayFast.packedGroup 6 0xa941384053823604641fe40479a620ffa021c21b19ee256c0a3400581c22bc403c8005012a2bdc02983590f0e028442f8a4701360a7c14085690326010c15d84f3137e1bb4214871302a2044c4bb8b950d1e13fc2ef846b0ba6098c0b980ab07e226ac0b4848503ad010e003800500a60384578809515ee33dc76a80b300ba31dc4838337032615a4006828106a610140e6809b10be391470483591bea3a0c0b18ce502ce1c543388c67043e011c6a2868d05d224744c88753084a03041f88043036e111a0b3c00719ee03845788005012a2bdc029805d06b202cc76a8c77120e0cdc006816319ca15b40c9856905020d4c20281cd10be19a43c38e451c12157472c8df51d061874229816716322f5434a819b1326319c10f82831516269428a80a716c61d4c1b487610fee2fd41708a0900d63ba424a821c83af1a0c50a41b78be63ba20b1c09b148e217c3c3870707c6205416c85a10ffe114c5ea862f03362a2c2a684bb160a14ec3aa8a2d180a27943674053812a3b5457b8af10aba39640708df51d06001c67b8d6d18ee0cdc1e4840d091a058c70486690ec202cc698894516f61e141b889d91c8a1fdc1708a0900a625047308b5d115a06846728bad087d068663b833719ee1a441ff8c671825048667b81210535058e578809515ee015614f8079144e0622021c55d1cb22fd43c288ad00aa010c13b4095800a2bc403c80e102c62a4c4d780950f0e0ac40cc8a1913f218a41a0845310ca1c54140819301720a7c04d81c7148e1684340867102d22b740ba804707e221d443f88cf0bc102560028163135e2a4c578807901c2001c67b80b9053e026c1c08215041e18a41a081a1012a15b467286e107a902566b6800502c6001c67b8c7707920cdc4a28b7b135e038405c8af1053e0e0410a8e4500f2083c3148a93068206843fb82e10aba39646fa80d9091a10945fa8e83141219047048785148e217c33485bb1a623514415809b0bba10fc3378e61115a250413b81b71dd2079448489f1059e025437d82070ef619b46ab8d5903b627cc3df85b90fad071e05c84830342083c2d941a193360c0c2a7416395e22a8a002c55d1cb237d4741800719ee2be477581a11c1219a41a98405039a071c63b8337000a25143a987611c8a319c5fa81ed182605646728a090d220b841b487f6800b001c63b8337038e06841a98cf7080a07343348e091dd6157472c8df51d0639144a287530ec22fd40fc855d03422bc40eb8e451cb219a47048df506a6001c67b8405039a31dc19b89450ea61d845fa81c71dd63a0c00386911a8a31dc19b80b9120e0a043348e091bea33dc6338add1826051c1b4878504ee22b45188d310cb20d9c5d089f3049e00140b141f999ca319c0f6cd45120e001c67b82e90f0a09dc06088ac82c719e40b141d7800e31dc19b81c703420d4c67b8405039a19a47048eeb0aba39646fa8e831ada12346988761128a2dec3c283711a8a20ac0f68c77066e157472c86691bea0d4c67b8405039a12343b0894516f61e141b88e830d22075c45682771c8907b6672856d0cde22b413b8e4483af1ccc6338c12838f2bc455141a195e20e2457c419f98ee0cdc67b8c13028d056657b8ed5097201aa0a3c2a9122a2d62090c9070c9d045e01d833a821707f45ca40e58076071a070cac315e2189414f8272810b39642ae862c810319a45ae406b93b2051a003c00715e9019e0fc83c480ab39645fa831d0845014e21381d51dd212e40db404f9dfa3bfc2948a170215001e05c82a3033e019c0078055000e0a0442d827b0702249c312804f11e60f6407f8bd515ee175c45085cf15e2083c108805311e6026c4d080b90862217c2a6865f08020562029c6970d99013e0038ce505ee003c5788d3104b20bd404d80b905460e04108820f00aa014c523855d1cb209ec741885b0c22185c312819f00ce0a044938e451ada217c1ab894516f607c45fa804f1cb239142ae800719ca0bdc0078af11a6209646b682f500a609ec0338357128a2dec0f88bf510be026c05c82a307020844107828100aa067c45085cf07e201ac0fb8d450102026c070846081033ba40408a471aae093c113867f02d1020622686a903420edc0eb868f1519013e57b8ed30bba26bc549862913b235141a083cd1056139c04082d501363ba460b858713e2242449c8a2b012a150c0a882b3009e090c2fd4081828e282417087f70a4e1aa40f68ad680d7067c00382811142173c1f88e591c8a157467282f7001e2bc469882591ada0bd4029827b00ce0d5c4a28b7b03e22fd404d80b905460e041078e8310b6184430b8625124e01545ea8a931daa2764273808100d637d45e582ae80d706842ef842e80a702e400782a30702163c02983ef00d6120c578809b10f2045c1698542800f015407282d707ce2bc403388f30172001c033809b001e189413c8121033e16d405c84310d06153429a83f708020212090c2e315ed001e1c1878d17aa2a2c547809b107e2684218885f0d061d3439c8535091e0f8409083d7000e11da171ca9305c50b5e5f18af081cb015416b8a4700ce0394578809b152626bc37084f3017228c442f846f033e003c31285b5050111be237819f124e0a02237cbd5079a143c1ea84530d0216840ba896710ee15dc4ed43d590be0f8c52384f317aa0f741e6850f08a6)) (q (ReplayFast.packedGroup 6 0x17c5788079016602841ac87871586020c003801300aa003457880b306b22b0c2798162810705e442383b70c2e055a038c0550026001427980e1085100f65788af500f202cc050800505ca118c2b3801306b2026c02a8a470f0e2b0c5ea807100f20b9423185670946128434781f5076e00f43a8835d0d06217c460817480e30cbc0a88149050201142148847076e185c064807480bf004c56189a111e62bd4006869480ab2bd41408005008a064c2b88055132218345788af900261e1c02f8af71526003457881930ae201141408ac301720a7c051809b01062acc3a8871b020601c2051c8f313421a5202fcaf5001a118c0c9804505022b0c1ac836502d2204411e807510be1624460805f027e0c6c1598ae50602121c59185f303c50156578819315f2004c3c38ac3000a015436f858506560c3202ac01315ea001414080a3002602e4002804515ea0a04231881115e20a7c0c9857115f21e1c561849506ca0b94062800515ea0b94050801301720114140846310222be427880fb0236047408f891f06220152062c64302d2251c1ae885f0b122304094808281472bdc2788a3281072bc404d80790f960c4a035c34715f2227c051816517dd012e04d84e6806f012c4168002802702e40028013065600dc30886170012099c0c98571008a0a0457a8463102201ac549823515e22ba410a821108921f6431481f7038d01ae57b82e500ea0df40a781d103f602ac267837e802702e4062806b00262a4c70480370c2200241338e45032600142b8804505022bd42318d6d1d06001c67b8c77120e204419b83c901063bac5788ae9042a34c43148945069a2dec6a2882b02b2004c03580c51ada2bd4722803704ce002400284630502011440880831dd62bc46a28ae9042a18a4308861702ce23cc3ee80050ae2251c2bd800719ee31dc1e483371a6225145bd834d08c60a040228811120e2a4c7048e8318ce03cc1d18c130042047c08e85bf11922ecc293886f04a2051c76982e500ea174c0c084db00e5059e01b826715d20854314820f04220a7c0028af508c60a040228a93032615c43e5809b0c8e03cc1d18103119216c4038415999ca250c5d681510cde2ecc293815911e61f746338add01e60e8c261894702422de408e85bf0dae10cc210825103023b4a0accd6d000e33dc1e483371a6225145bd8bb30cd2020c7758907006e00247228af51d060fa413b8b5f18ce0482041ca93006e0024133819305022bd400289af01fe2bc4574809b0f9617cc10a887917aa0d0415b81a700f6114c15984f30105031600283350662059c578406b800e001457c8013006e00245788af504ce26bc07f80c50aba39646a285dd1dd22a4c30886171c8a35b47418cf718ee2ba419b83c9042a083c698818b0c520d04415834d16f62fd40ab8ed300d628241708527034216b43374157813600142318281008a204403c8a47032615c403a815710be23042798a9f01061d62062c335066221e45744013800a2bd457b82e5006e099c0c98571008a0a042318811018a17240098a9100ea162442f88c115e20d9414f8ae9042a084409487cb032103160038cf718ee0f2419b800515ea118c140804510222bdc76a8e09006e184430b800904ce39140c985711ada00b47418af91dd203140028af5006e152414086110c2e064c0ac40c580ea19a43b08af115d234c410a8211041e25145bd8d451056055c27980c519ca072472c8bad00be15745fa866f16c606a4035412995ee12541728751034e1a0c216886d115e175c09440138ae22bdc17285c908c60a040228811066a0cc40b4801315ba2ac20b4c33508c620441db807d01f6046c2ef82de82af230442f8a47000a0b9423180c90946127c3478647056e1a0c04d863d02e903264608005128e055c0b4885f019207dc229863b0616156a0b4c2ab056e114c064cbd504620324079416790f22ba20accaf70ae201141d683b7029211ac0e8817301921c6a0a3c33710562b5c6338add0c9e2de42274037817200dc5784129890e01c208cc28916f5044e24782f9116103b672c8e4304be073a070c15114e100160028af480ab2be430084950e221f9c27d404181722072002c005008223cc070800d13421a52020c00511e603846fa8e83000e33dc6b6804101da03fc25189af18ee2bdc76a890701720cdc1e4840d091a2bc414f8d31128a2dec21282810ad20e0410a8b191c8a044c02080ed01c2001457880ff135e015457b41139c121fdc334885f13421e1400c8c6715ba304c5b183fd00423ba422240ed95e22a8a04acadd0cbd01060c9828115e23bac57c8d6d000a23cc0708df51d06001c67b8c77120e02e414f8aa3066e0f2401b84351a62185c30882150422083c4a280410fba2dec212809510be03b414f80b915f20c1405181290906268a076ce090cd21e147228c6715ba2d2c6098021087e3514456826b06ce0d3c504864102b2109c3ec826f1392272c37d81210cda33941de824e812b37d40038cf718ee0f2419b8d6d15e234c4020894516f6109457c800511e60384140829f032602e421a82150fba2a8c7758e8315ee3b4c31482bd154e2ab404a8281053e064c05c8435042200dc308861715f216140c4866501da0d1c11789b2812b3824334885f134212043c280191c8a26344c98c6715ba2d2c28a8c1316f2) (ReplayFast.packedGroup 6 0x2ecc1ed8c670c9e19b41d982e1141219043c080051ad62bcc007864f0cda3a0c2e8839719ee022c1e58ce51c8a142c1258085171a0e9c1bc80c509663c0c1ce806f859e1bec122846300de081a05bced315ea00a403c8ee9006e193404f40b5948e217c6ab8d5903b61efc1eb87d702ea1a0c3bb409f9d0615742ee800515e6003c72c8cf701b235ac63b833703162dec0f88d45120e022c1e58c671c8a3394609819f17ea19bc4ec85270f020b845048b0d074e0de406284b31e062264042824b1a62048203ccaf5006e34c42ae83971cb20014579800f19ee03646b58c77066e062c5bd81f10052351448380091586022c14783cb18ce3a0c6728e45018204845fa852704960b8413f80850c82028c25c87fb03ce027c0028af3001e33dc06c8d6b18ee0cdc0c58b7b03e200dc2ae8e590052022c5618009051e39145fa89071a8a319c1e58ce50182149c1708d310242092c13f86411d0602141cb80a30972079c2b481250dea0a341a18e09012637d437d82cf03ca0e9c1bc80c509663c0c03c80b7032e045a03cc00515e6003c1588ac301160f2c6728c670aba0d0c1d282a7013603342f58e5910be19a463b8d45170a241c67b8d6b00f2060c242862f083e080c22980db070e19d4187409f9daa075476a82d1013d028e0028af315863a0c57b8ed30bba024c0ea815b013f1bec1d382cf06f20e4404f4037800a2bcc0148a4710be1ff4153843107ce268441f86830e82123c45d88bd006e028c57b86f3166210041fb8af50ba2218456182e70c961dfa051c27505261b2a01bcaf5000a2bcc3fe87ff0052291c218874110be268441f848f117622f401b8ac30116038418d4037935e09d428880c680530a9c57c8037013603340148ae100a20e82014c02915e901e6153809b019a17a41d0894d043202d40514029800a2bcc0078d4518ee0cdc01b8af91a6220ac2ae8cf701b235ac0c58b7b03e238243348e591dd6241c004828f18ce3a0c327841107b62ecc07b800515e6002401b8af9072e217c04d84a70bd21ffc3fe82a704ea00a4092856900f2065c05b8559009603ca03cc125006e1fec004828f000a2bcc57c8343074a0e5c153809b019a217c25385e903060aac4a6841b082e0fcc00087b5090e121424b82330b4a0ec41f88b0300f20c9c14382c30192088c148402980122be42538037072e001457982750686217c04d85e90ffe1ff4153812501da02dc02580f3005103b60028af3170a2be4253803700122a4c092828f15861e1c1d282a70136033442f85e903060aac4a683f30002121c24285a500f2032414b855105220fc40b7803f064e067461e89f90ce2168417886391752222c5398885136a17840a880ec81ef2bdc76a84b90ff6276416887811bea22b43b182e114122c341d38379018a12cc7818899010a2d747224029852e15441d8802901f903ce2c4857b0b06243c163841b0f7903b659b81c48193105c20d8125072e217c2f485890af61df42df88df050e04e446082c304860cf4097803f020a01b201bcaf9006e16142538af90bd20a9c330848301362f5c184804d037a2bd201bc00515e6003c6a28c77066e2be40768af51a6220ac2ae83971c8a3a0c67b80d91ad6062c5bd81f11c123bac3ff8907006e001457980ed019100de57b8ed5097217446338ac30a16193c20880bf011227643c08af70ff62be425c8ed51d06217c4d086691c123bac004845905a2264c6fa88ad16ba09ac5048b0d074e0de406284b31e06226413786fb006e19b2064cac3019103b630c828f15e903862f780bb0c322bdc25385e9074a174422b839f031a058412685130ad22afc10e82dd100e09543dc40c990be192c13a87fd00b623cc22c8079131a1bdc3c3882708e6082a063c29311d902ce17080b280c321440308806813f3c0c25980c480cb120c04d82a704760c7c5eb8065013e031a062c36304ce0d52040cbad004222b404040b995f216f43e440b3915a03b2051c09b054e0cfc18f405180a202dc0d540a195e61e1c52389af056218a439a815d03320f7455588fd08a626b4405868115b620e40ba87f10fe9019e53a864b00cd024e0028af30f0e18a457a807100bd020e63380ca80f31a043a08c3c80e300145798571008a1e1c389871508a61f745c287170f96026c2318009024a202418a886b066a160c2bd87b9050a0ebc4c583b70896057c03880bd0f8a03da038c6bd12fa270433383270471017e0028af315ea1f2c3c3862908c6002425383a5100e04941928315066a0edc2c1857b0f720a1427c898b087602f4303405d95e61e1c0cc8a930796240c35f897517f101565af804183b20e145ae403d9526100c57b4013865a257c38c400d915a19a45fa87f710961102002caf1000a11b457a400795ea39145ae82ca800b2bc4002801300aa1e1c5618af5000e001402e8012800f2bdc3b28a93135e18a41a08af10082024c0ef899a800b2bd40038af71526004c3c38af115861b1402a82b10136291c002800d154610e40cc88fd08a6202c5858681059a220c0ba4007800a159c0388af115ea00f400380790255001e0098af115ea01e405980a1000a0b94231856706b201543c38ac30502011402f85f10106004c00680b306b20154561800709e6058a041ca7102f205441db8429019201d202fc0050026015457a803d03ee)))) (q (q (q (ReplayFast.packedGroup 6 0x26c35180810c261c4c31e808b172a233c347810100290336598852f054e038c351893b0c26042c05840c995d62bd423685d7017e2bdc57780bb08f2037c307861508ae15a404d803515ba1ae40a780c9032e00ec477802503a207f446785e3127d032657a85d715ee2bac22b80bb15ba1ae40a786030c1e18541c988a30ad211e456180c900fa201c347808b08d604f422e8525054e24fa064caf70bae2bac57a845701762b7435c814f0c1e18541c988a30ad21ea449d845501e204c41738417083604744c586d303fa04f457c854b0d1e14fc5ca82b902120f2c279859f118225942564097854e1ff43ff804b08ee1b4c04b40bf95262bba05ccaf70ad202de57b8af513aa05341e940b595ee15a40a780b50bae116c26b40b597aa2be43218af480d72f542248a7f15f2128c2fb806a81572bac0048aee806b00d457840a3801e2bba049c43d0aa1023e3348e091bea39643c2837103a615740b6408d95de0014575408b95ee15a40a78b95015611aa040caf7029e128c321856915f211ac4de89bf01561fcc3098b94801f003c5754071909e20045ca406196ba0212006ce090019015e5798a63136e2812006cdf50ec20032014c55d1cb20d4c04683eb039a12343b08bf519ca029c5bd878504ee22b40148aee809b02ec22b80f4805308fc67b800f800a003c579400980122bc200cc3a707a20f02008c75d049500260028af30f0e00145798af5158600642f58057000a2bcc004812507de0e942fe839701f2106c20b87170e6200443c5876907e200fc026848301360014579888d17ae0ab414c81f3040217e44e04009811e001457985eb15ea146c02b8707072e17445618071042e142c326856910be1c4c38a8717013600a4004808b08a61d6c09b87b10c5e08a407387b9029600ec030407195f212e4775801915ea157472c8e451c1219a40028af3072e2b0c326885f18ce01dc3b08bf5001e015c38385eb0a3616546b5890719ca33dc698832918ee029c5bd852705c23a0c50486410f021c5c0048071028a37d40408085171a0e9c1bc80c509663c0c1ce82cf01261bea04fcc77066d023e0028af31586023a04ac5830219023e0028af300ae1c4c38a8453011d024e093834512b1023e698801915ea19347418ed30aba39647228e090cd200145798c6700ee1d845fa89d91ad6241c00780570e0e339467b840518ee029c5bd8bcb072e2bdc38985eb0042149c1708a09011e09044fc86950c5e0824612820712b2092c04280a31dd2027a047c01915ea193474180051ad6241c579800f00ae1c1c6728cf718ce101463b80a716f639145e580210a4e0b845048ed30aba3964704866900ee1d845fa89d9072e2bdc57c8eeb161a1e4c0498e4515ea3b4c57b8e091bea02040428899011d017e57c819700761c6c19d83b1068e14c40b2810680af00145798ac3000a2bcc02b8029011610ea02bc01915ea0e942f58029000a2bcc57c84a70686017c2e8851b0ad22b0c10a81150e3e0a3402b8643092e136c18387b9100e039202fced315ee0014579800f0052006457a83970c9a3a0c57c83890cd234c467b83291c123bac2ae8e451cb2241c6b587871586017c38f8c671bea31dc67280770ada029c01088ad01021d845bd8bb3017e0dbc042826b13b222645048b0d0f26023a02bc05715e9023e1e08379018a12cc78181e90d66077200cc01915e901e66b5866d1a8a193a00cc00515e6193400c8ac310be192c03c81c3101501e60028af300522b0c045843a80af0ec404740198c9a17ac0928029000a2bcc57c84a700322be4253864d072e026c2f583a500520014579848307de1e0c14e858506120dec05c816502d606f41e383cf0f162b0c39b800110be192c03c4019803219342f5802900ad006642f89a115ee1794321851b07622b0c10a864b0e3a023c389880b108200040ff865f003202543dc8049050e0e6c07e840708e208b40bf408f842a1744002843b0d4602f41468add0e36203c01d808e80f3202c21d406f8d82268442f89f9108220d42ed887d091d015e4d0885f000a2bcc561806f0b4a1c4c02b406f80b614e2032c1bf0e35015e0028af308761b0457c84a71342217c3c388f306da045441c84670032280403285d10ad218041fe805b0f46082c02b87f280cb2bcc3c3883906da23cc21d86c11342217c57b805b15261e8c10587f306962ab436c84771456123c28c830b1861015e36c834b18622ab423b870e805300a457a405180ae2bca01bc0bf071a2d2a014c03700ca00dc0148af700a201ba032c0110bd6026c2418051072e1ee412b8064805300a4002876515e501be51387d2806f2bd405b80791dd200dc04d8e59000a2bcc007802919ee03646b58c77066e062c5bd81f11a8a1ffc3fe82a7120e15743268d3118ce20ac327841107b63a0c76a89d9000a35ac579800f18ee0cdc57b8d3110562b0c633864f0822391429382e114122c343c985d1072e142c72280051ad62bcc00783371056193c2088e830bd633dc04586f507961fc467280b50242092c0428899018e246c1798f0307520314037836a809f013c67240c790be26341fc40b7800a2bcc5618af5016e001457982750052177400780791dd200dc04d85eb1cb233dc06c8d6b18ee0cdc0c58b7b03e238246a287ff054e241c2ae864d0ff602d474186851a62) (ReplayFast.packedGroup 6 0x157472c8009000a35ac3348e0919ca029c5bd87f7109628240148b0d066608144488541010102ae28384e509c60ec436e817b0a0604ba003c00713b2024e76a8af715f23bac25c80928113391457a855d011102a657a8aeb013e33946338d6b1c123bac7228aef18ee3514483807f04962d7c135834f1412190421380850022028e42f831a813f015c57740838106027c57580a199ee319c609409f801e2bba041caeb15de00146b583ff0d223394191808315ad02761ff8aef06462b5c6a2882a81331e9c240409785fa033c0fa889a811738246fa808f0166276404540938f02024a045c7810115024e20a8016811b0b84045c41d002d02061d3801680ff003c0908aea80f30014007807880f7003c04f4077801e086a011c00500ee2baa00bc023002e0702014c02915d500860108aee80a7014c5754051800a0142039c2e915dd01c60578aea80d7002421c4069801203fa02fc00510710176002890280af00141e54055800a1c7a026c00907b90106020824a806b01541254031800a10ea016c02d15d500be57b856900a604c2011c023018900160028aea804f34c4577800f19ee103a012cd3115de003c67b83288047068c00bc00915dd00563ff83e08013002457540078df619a40034013823601fa008c001011a2bca000caeb006a2bd422b80010c320e7c402400195ea0e4c575803515ea01347228ac30176008c009809d014633dc5788d4515de34c40468787065235ac1a9821b0d1a2dec0008aef0f0e2b0c0118013002224cc15e401195ea2bac01a804d1586115c5788aef011a1e1c02b8443002e00c403e826108d202ec0118013013a2bdc2b4801115ee2b0c57584570f0e110c00b860f04c211a401a804d0176008c00980b5056a02e449987e08023009400883cb07de009c57c8b19016e0acc045814f031e1702008c9a100fa11a422b8ac30176009434c828d0e3600ec0138af90b221a0c31340019cb211e42ae801514f62f5453f8af90bee01ec1c48c1b069a2fd40088add0132000435f87b080232bac57a802315861e1c00a8bd515f20e240518469040e29fc2fb8eeb14f6128c147860f0aba396410d882b1ad6115c72280bb19ee07844f9864315ae01740a189b90a4e33944fc82e10ada1a643bd8011051a19b413f8e6100be190421381eb0dfa1bec2b880450986063c1d5402785b60884558402595ee03bc23486bf0d82044429780c315f20b6c30080dd056a11ac1ef802702920bec1468024802f098457580bb0046004c04e811b13a21a6435f86c1005e005c2978069054e1a0c57b81150ad2202c3f2858901a9015e01a8af515d602ec23c8904809b02ec30a847f120900c657580bb15ea115c0468aef0262047c08e878704c211a45788023002600d423c89050c1e00c457b8569099201343c3826115862f543d4813b056602d2026caf905b60ff4369807302ee06d424940318f0e2b0c54982750286286415e806b137224bc5568aa7125227e442f86991756123a011c0230f0e2bba011caeb0176004c106897503ee027401a88fb15ea202c22b88050c3218842aa82a709ee2bc400a808115dd004e578807108f22bac05d80ab15862bbc0468787002602640118ac30d7e23f40c287b112a1008e0008a7b11f609a2009c0ab011a2bbc3c38aeb013601c423c80bb158602045ea8a7b14fe2be425185f70bde025c15f802302ca217c57a80df0c86183c0a189b913f21a64146803115d6115c57c80bb030a1a74519804d01d603c435083470786004c175403180ae0a9c2a3829707da15ec124400189461e1c5618aeb017611e404c871d023600fc01a83c50f462be457b8569006214bc34180a112da024c2b484a315d602ec56180350002097413685990d16096c3b78806812727e44058253022a1ab404989d08143203434c4099854e026204bc0ab011a2bbc561878700e2020453f85f717aa2be404d8af508f211a419c40818f0e026c23c8aeb01762b0c0fb88fb11e623f44b4897512e20c6457a880b01a6115c5d489730d060a9c04b8aeb013602ec1f6811d009611e406f860f0c2a02040aa889b119e02b420d80d70bf202c4054854b0a8a0a5c2d3835f014102a654d80a881632bdc0a7846b0a962e5204bc1a5056a2b1418580cf08562be2040c5e30a1e1b1449f85f909462bdc28f85cc80e302ac578801595d602fc57b85690136175c23c80bb15862bd422b839308da2bbc3588a8f15160324146869912da1afc038811b0f86034400a852f054e1a3c35187e5101604cc136407195ee2bac57a86b1158611b4146869912f225944b68287017611e406f860f0c2a2bbc1c984570ad2026c35c814f010211740dc81b1054e1bcc1f6868301c6240404b893b08aa0b9c20d80b100e215f41c5810881032bdc5758af508ae1ae40a786b1158611b41468287017611e406f860f0c2a0e4c2b480cd15ea2bac57b8aef051a0a1c22b86b901b22bdc0a78aeb0d622b0c23686990d8225e44b680bb08f2037c3078615006a0e4c2b4819711de0fbc34180970e3e1a8c040808b172a1c4c31e826103fa0b0206cc14f0d622b0c236869912ea1b0435f897912da2c5c05d847901be183c30a8393114615a404d868301b20a9c04b83ed0066038c1e2893b06b602c4467813d0a96072a06ccaf7029e2bac3588ac308da1a6436084570ad2)) (q (ReplayFast.packedGroup 6 0x18c4091400795d6241c00280111c8a005457c84950ad2003c0508e8319ee319c202821b1daa35ac704821d06660a246988b7b00f2020c3fb8b5f0112001a00eca09012500561338009002a006e0028af30f0e004442f8066802b099c0028af30f0e006c05e805719ca01ec57580bb1d061a643f587f1002a031c48d8e45003a157472c86691c12319c011876117ea3b544ec80051ad62bac483800f19ee101463b80a716f615b46a280430cde149c4258a0902b6005c1d381d5010a092c698807e803b001457980090036005442f805904ce1e1c05e86990fd61fc452382b1003a05742fb8aa508a611dc00f401b801e291c0028af300121e1c6b5866919ee2bac704890700b2004442f8c671d06391410d8c13004631dc3b0801b0122011c0fb8399072a01ac4038af71daa00bc774802909461524347835b007223bc01d818b16c61a0c698802116f605d429388c100ea022a014c00915d6001457982670036011c0178ee90f0e07dc5ea85d700d63b5457b89070052053c01f803d0aba396472286691c122bac63380230ec22fd40088e8313b20e64048800f043633dc20280051ad6053c0a485df128a00ec5bd803f16c60ad43c08141002e0e9c5868a0905c21fdc1db8074807b1dd415a40298aba39640028af31c8a19a4704800f0012099c0088c6700461d845fa8e8300d63b544ec8af70ad21e1c5ea85d718ee33dc20284d1007a0f94014870709e60174028403f9a6200447418c6704ce00240028d6b001e33dc1998add025a06fc672402f95d6001457981f700d62bdc2b4878704ce2f542eb8059092a014c10e802f02f600fc56e89d101de08941df82870516177c52f84d1009214140d9862702a601b2023caeb003602440028af30012099c02c878701021b0435f80ad078a2bdc2b480471dd2125416d804d05b62bdc1e2800515e60164133878715d60b2454780ab14f6099423588fb149d013602685d712162b7414580ab08d6134c0a882e7026a0bb2026c00515e61e1c36086bf078a013400a885f150229ec4f888fb12ce202c247805f08ed011e2ae8e59000a2bcc72286691c12003c00482670022319c011876117ea3a0c0568ed513b22bdc36086bf078a31dc67b840510be01645758907148e1e1c6b5804713261fc454783e315021a9c67280290bee220454f8d310832081c0964047800a2bcc007800904ce00446338e83015a3b543c386c10d7e0f140268af719ee00546b580470542017c28a870719ca34c409640478aba39640028af31c8a19a4704800f0022319c011876117ea3a0c0568ed513b21e1c36086bf078a01345758cf71826086c20280151ad6011c0028af3001e0024133801118ce3a0c0568ed50f0e1b0435f83c5009a2bdc67b801510be01645758a471ad60a544c6899f062e176c4d68a9919ca34c40968333058a0fc448582630b2d011e28a8119008d02062ae8e59000a2bcc5758e450cd23824007800904ce004463380230ec22fd463b8cf7080a3a0c00a89070f0e35ac34c8057018e1fc43f58ce51236029c5bd8081051a2b7400d809110be016404684a3135e27a43218af7172e048c37588c1014902361468add000a2bcc3f587f10036024400a885f00b2291c1338787009a11dc046885f148e001457980090f0e2a4c158815d0bea007c229408d95ee15a424a82db07fa2e5c1318a9e81033ba4040804d0a2a08fc5d982770d362d7a023c00f043600146b5851512361e0400b83a7161a282417080470a4d02060028d6b18ee33940538b7b0aba396472286691c12099c011876117ea00240078cf715d626bc57b8ed513b21e0400b8d31074e04b40658b0d0646114200fc68102e9006e2ae8e59000a2bcc5758e450cd23824007800904ce004463380230ec22fd463b8cf71826086c2028e83002a217c48387871ad6118c3d38df5015e2bac2318df50aba39640028af31c8a19a4704800f0012099c0088c6700461d845fa8cf71826086c741801510be01643c38d6b0d821afc1e2804d015a2bdc00d81f716ae0ee41a083bb08ce0d6c21b8a8f133e062c205851516f61ccc3c288ad04ee3ba424a81708037157472c800515e62bac72286691c12003c133801118ce008c3b08bf51d0602b476a89d915ee1e1c36086bf078a01342318c7719ee101400a885f120e291c00d855d1cb200145798e450cd2382400782670022319c011876117ea3a0c0568ed513b22bdc3608aeb08c631dc67b840510be241c38387130052114c7748af1086e0bba00dc05f00361254040401b815a2bdc0028af30d821afc1e282670f0e15a40588aeb015a3b5457b800515e61b0435f83c508c6157472c8e450cd23824007801118ce008c3b08bf519ee304c10d84051d06291c6b580b30036007c16286430a562d8c144822b13b23ba41bb8781011902ce133800515e61e1c007805f15d61b0435f83c5009a1194231855d1cb239143348e090022319c011876117ea31dc67b84051d06005442f8059120e291c57b8ed513b202ac04040b188d605441da89f908a60f943e884d2815f1a6402b832114ee260431c80c70b361fc43f58ce511fa202c053803116f62bc46a282a70f0a010c3b8866f0d0622b413b8ee905de26644d7830b180a0d22056c00515e60ac43fc89f881033ba4578802900aa2a6429d82a713f220dc08940299bea) (ReplayFast.packedGroup 6 0x7d40348d31001e33dc63381ef00022bd45138d45105600b45478a8b090600146b58e450fde1fac3d0879b19ca1a242148d59002215b45ae8ad7006202f40878c770032241c1cc8195058a104a018c59f15861a544bf819b0a2a1dec33681d91bea221c44788a90cba2082001caeb1a62003c67b8aef18ce07bc0008af5144e35144158af115861e1c0028d6b1c8a26fc4de800313f2015c34c8ce5051a19bc01e880b0b3e0064018813700fa0e6446d8063035603ac33e403d95de2b0c02b8ce50f0e001434c8d4518ce34c472282b900332bac0028d6b000231dc483854f00fe0524038801880672bbc000803315e1003e0078aee80370e3c01b801c8013002400d402b801200aa01dc009150500e6004815c805b2f54004c00915dd00a65048641002d008e3f48aea802f2e343c98237002d00761358af4800f351400340199bea0762006ced515ee07541028019002d002e0028d6b091a00b46fa400180022bd2003c0051ad6003c67b827c8007003c67b8c1315d5000600386691c1200146b5800f18ce086c1a981870ec233dc0c58b7b1a8a2bac722802f18ee304c48380430cde149c044800b001a0024000801d08a6002c2ae8e591c8a00146b5800f19ee319c10d818b16f62bac6098c771a8a241c021866f0a4e001c01780031daa19a47048353030e1d8477584f319ca00a41b9401d8016157472c8e45000a35ac0078cf718ce086c0c58b7b15d62bcc0048787182631dc6a28907008619bc293800715ee15a40178ed50cd238241a981870ec22b0c001801d1dd23bac24a8bd51632014c1b98b5d005222b46728df5013e011419780bd00c900760178e45000a35ac0078cf718ce086c0c58b7b15d6304c63b8d45120e010c33785270016001c3348e0906a6061c3b08089001b2bdc76a89d90a4e0b845048b0d040a157472c8e09176619a43b08003001200146b5809304ee005c1b98b5f074e00a4698804e8017001c76a802f0cd238240028d6b001e319c10d8353030e1d847228cf703162dec5758af300121e1c42f8011182631dc6a28907008619bc293808913b2000c57b83fb15e22b0c00d89a111e6120457c81ff131a264c0498a0904d602540148d31049633941b380550cda0a9c3ff85a3048e18ac02584de800f000442f8009000a2bcc561878700223914003864b0a45001e3348e09000a35ac0078c6704360d4c0c3876119ee062c5bd8aeb00122bcc5618c1318ee351448380430cde39642ae83db1766000400a8eeb15f200bc003827716be34c403f801d00ae3392000c00f18ce086c1a9885f001200145798ac300061e1c6b5866919ee2bac70481ad035e1b0438a805d0e3a1a0434c805f19ca2bc46a2818b030e1ffc63b8c130fe22dec3b08907000200bc01c8043018e39643378e451a62157404d8bb307b600a4293807f010a09ac13f8b5f0ef209dc7748eeb0be6291c10981751daa22f40114007801e33dc633800b0436217c004800515e62b0c00187871ad619a4575845708c61e9c01d8e831bea39642468c7718261574483803d0d821c5402e871d0d021a64063863914ee017c6728af11a8a001c3ff87f11c8a01cc04d80430c521024337830b001a30140118eea807b2bac0028af30012115c4838ac3007615740078cf718ce304c63b8d6b0016118c6fa848d1cb23a0c10d80030cd235140c5804316f619bc00380151dd639140064023935e0d2200ac00515e601ac1588452800f2bac22b8e8308c600240028af3158600ec3348e091ad6003c67b8c67001637d424687610436062c5bd808f0f0a304c63b89071a8a010c33788ad0ec60d44504877900063b5404982131c8a0182001caeb001e33dc0028009000e000c6338c1318ee0cdc48386691c1235ac1a98405039a118c6fa848d0ec200bc00a8eeb1a8a062c0218b7b0cde023c3c288ad04ee3912003c00f18ee2bac4838267000a2bcc3c38cf718ce001c360805d19ca35140608d310079001e69886691c12099c0018c6700461d84575800f19ee304c63b8337002a3bac57c8009000a35ac003801d00ae3394065866f0079001e0028d6b001e33dc63b83c9066e25145bd86691c12000c63380230ec22bac609802f002a001a01ec6691c12099c63380230ec23914004800f000a35ac67b8c7707920cdc4a28b7b005e00545d985270151007654980051ad6003c67b83c9066e25145bd8c6715d6241c2ae8e59005e2bcc3c386bf0f462bc46a283410bea3914010836712122fd45d9827716be0a6c03c8ce513e613c439b40079daa157472c8d6b1c8a02745fa852713b20b8400e400395d6241c63b8009002a2be40028af3000e06b40dd85c515ee15a40078cf700ee0fd4133878705fe3b540178d6b0cd23824008885f134223cc2408c671c8a028401187611a6225140108b7b0a4e02244ec8093141209ac1258b5d115a37d443e848f106224c453f84d90a0e000c03c403b95d6115c04c400784ce001c57b805b0071001e133800700b600e60028af313f2007a017c0111d0500a6575890718ce00146b5824b1a6201fa003c8f3000e099c05e801f8022028a003cc67002a2be424a856905b6099c0028af30f0e19a45758e090022217c4d0872b0636120429c806f18ee008c4c68993106a02443b0848f117222f445f88c1061e001c2eb87e1155a11cc1eb87eb0db6))) (q (q (ReplayFast.packedGroup 4 0x27cc336838f006e00745048016801b003c67b8c6703de20ac0028d6b0c9e10445618057001a339413f807f0035001e575803300062bd42ae8aef000a35ac6988025001e33dc63381ef128a2dec013800b0002391456188f31cb2021463b8907000e2bac019800f15de0014000890719ee008c63b800315ea23cc0428e590aba35ac698802518ce07bc4a28b7b004e002c72286c1135a00542798ed515e2339436f80211dd2117c5fa89d91a8a01fc1c78037003a282400b400780ae33945788d45000e1b7c03f845f1dd20e3c5fa8037003a00a2001caeb15de000457a8a27001e319c0028d6b1a62391467b8ac3000631dc01189070906016400c80bd135a004c2798ce515e200846a28aeb0002120c4838c67000a35ac067807f13e6076402081951bea021c103401995d6241c63b8c67000a35ac3c380570d3233946a2828d004201fc00c81d900fa28cc6fa400395de000457a8a27001e33dc0f780051ad61e1c6988ac31a8a20ac0168aeb15de2bc45618787000607d40348d31001e33dc63381ef00022bd46a2882b1632120c0028d6b1c8a02f40878c77120e01643278097113610444f9866d03b200d46fa817d0ace0b94231832b06c2189c074835c805b015c34c8ce5005a15b4337803c805b2bac5778ac3000600ec5558af10f0e) (ReplayFast.packedGroup 2 0x2cc2004c00315ee1c5400a8aee800f1e1c5774003805e35145778ac300660024575802715de002c0028d6b1a6200940078cf718ce07bc4a28b7b1056241c63b864f0822117c01980591586001c01c8ed515e20004241800315ea15743c38e451cb202141c48bf51dd2276400680bd0d821afc00983c5012e)) (q (ReplayFast.packedGroup 1 0xc57b8ac300022bd457880070d821afc056802b07122be2003caeb1586000c57b80070022000400f848315ea18a404d838904522be41ba80091746) (ReplayFast.packedGroup 0 0x115e60014577400195de))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x804000810a000004080005000000000000800008000000010200080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x804000810a000004080005000000000000800008000000010200080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x804000810a000004080005000000000000800008000000010200080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 45, 52, 87, 107, 156, 158, 175, 182, 205, 207, 212, 219, 234, 243] 0x804000810a000004080005000000000000800008000000010200080000000 hsat ?_ (by rfl)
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
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j8.mp hpred)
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
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
