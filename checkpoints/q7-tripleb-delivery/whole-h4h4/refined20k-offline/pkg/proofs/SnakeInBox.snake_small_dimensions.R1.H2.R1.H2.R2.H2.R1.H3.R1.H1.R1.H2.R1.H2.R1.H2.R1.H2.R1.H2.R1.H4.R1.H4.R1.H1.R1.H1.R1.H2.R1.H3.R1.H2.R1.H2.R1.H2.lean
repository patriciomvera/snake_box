import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x2bd)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xde17c2784b) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1d639c718c3)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1ce1dc33863) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x17e2844f897) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1b21642b849) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x16224447889) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1f23646a859)) (.fork (leaf 0xf61d439863) (leaf 0x130830))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xde13c1780f)) (.fork (leaf 0x15229c52889) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17e2ec598ab)) (.fork (leaf 0xe615c29813) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ee39c638a7)) (.fork (leaf 0x15623c45883) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xe21b43582d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x2023c470881)) (.fork (leaf 0x1822844f821) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x19231c62889)) (.fork (leaf 0xbe16c2b81f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea3cc59873)) (.fork (leaf 0x16e27c4c897) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fa3746a89d)) (.fork (leaf 0xf21dc39837) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xde19c27847)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(start h 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1722dc5a899)) (.fork (leaf 0x1a214427849) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x2022043c861) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1e636c698c3)) (.fork (leaf 0x1d61bc3686b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x110a1f)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1a632c61883)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x123816))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1aa2644a893) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xe618c29833) (leaf 0x106605262))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xde19c17827)) (.fork (leaf 0x1622b4558a5) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xae14c23817) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1de3b4758cb)) (.fork (leaf 0x19a2b44680d) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ee37c6b897)) (.fork (leaf 0xde19c2782f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1a23346588d)) (.fork (leaf 0x1021842c821) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f23d4798d5)) (.fork (leaf 0x17a2844e88d) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x2023846f8d1)) (.fork (leaf 0x1021e42c839) (leaf 0x11161b434))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1ba3544e895)) (.fork (leaf 0x1762d4598a3) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 40 [39, 36, 104] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17e2dc53837)) (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1da3a4728c5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1b635469853)) (.fork (leaf 0xe21a433829) (leaf 0x129822))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x13e25c4781f) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x2023045f8bd)) (.fork (leaf 0x1b617c2d84b) (leaf 0xcf597242))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1e23b4758ad)) (.fork (leaf 0x340580a012223846010) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1be36c6585b)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xa212423809) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xee17c2c857) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x19a2744688b) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1b235c63857)) (.fork (leaf 0xe21bc3584f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x5702e)) (.fork (leaf 0x14e29451883) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1b6334658c3)) (.fork (leaf 0xfe17c2781f) (leaf 0x12681c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b22644b889) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfe1dc2b837) (leaf 0x134838))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xf61cc35863)) (.fork (leaf 0x1e22c456831) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 91 [95, 83, 27] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xc214426811) (leaf 0x11b806))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ee3a473867)) (.fork (leaf 0x15224444809) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xf61ac3184b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x2023fc778bf)) (.fork (leaf 0x1c22844f89d) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1aa334648c5)) (.fork (leaf 0xfa1742681d) (leaf 0x124818))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x7a0ec1a833)) (.fork (leaf 0x15a2ac4682d) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17a2d45689d)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xc758730c))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1de3ac718ab)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1021c437851) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x15222414809)) (.fork (leaf 0x10f1a5) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe61ac31823) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ce394718a3)) (.fork (leaf 0xfe1ec3985b) (leaf 0x11462126a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ee2e45b897)) (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1e639c718a3)) (.fork (leaf 0x10817b) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ae35469853)) (.fork (leaf 0x1ce1bc33847) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1be2fc5089f) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1b617c2e85b) (leaf 0xcd593242))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1a224446889) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1e61d439863) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xbe15c0f817)) (.fork (leaf 0x1d22c454889) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xbe1642b853) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x13a2444688b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1da1b43584d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x87)) (.fork (leaf 0x1422744c821) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1d232462889)) (.fork (leaf 0xbe15c2781f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1c237c6d89f)) (.fork (leaf 0xee1cc33857) (leaf 0x10de14266))) (.fork (.fork (leaf 0xda14426845) (leaf 0xee1cc2b853)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 91 [92, 75, 123] (by decide))⟩,⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 43 [44, 41, 47] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1f22e45b899)) (.fork (leaf 0x1a21c42884f) (leaf 0xb5563234))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1de3a4738a7)) (.fork (leaf 0x14624c41803) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1b235469895)) (.fork (leaf 0x1d61bc35863) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ca324628c3)) (.fork (leaf 0xfa1742d84d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1da3946686d)) (.fork (leaf 0x1aa25449815) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1328b4))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x17a2b4558a5) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1ae15c23817) (leaf 0x11f88e))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1da3ac658ab)) (.fork (leaf 0x10e18d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x14620c11803)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1da3346288d)) (.fork (leaf 0xd619c31823) (leaf 0x12789e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ba2f44e895) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfa1ec3983b) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 40 [39, 56, 104] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xa213c26811) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x2022043f87d) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1d21a433849) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1b61ec2d853) (leaf 0xd159b244))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1a625c49883) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1e61ec39863) (leaf 0x1318b2))) (.fork (.fork (leaf 0xd212422809) (leaf 0x14227c1081f)) (.fork (leaf 0x1d62b45588b) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1822f45d89d)) (.fork (leaf 0xb215c23817) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1d239c728a9)) (.fork (leaf 0x19a2b44888d) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ae34c63897)) (.fork (leaf 0xde1ac3382f) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x2102202402803004)) (.fork (leaf 0x1c62cc51883) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1d63346588b)) (.fork (leaf 0x1021842e859) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1b22844c889) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1141df)) (.fork (leaf 0x1021e43a869) (leaf 0x110619430))) (.fork (.fork (leaf 0xda17426845) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 40 [39, 38, 8] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x17e2f45d83b)) (.fork (leaf 0xe616c2b853) (leaf 0xb956b236))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1922a444809) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ba35462895)) (.fork (leaf 0x1d61ec3584b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x2023fc78881)) (.fork (leaf 0x14227c4c821) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ca35462845)) (.fork (leaf 0xc217c2d84f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x2023c4778b1)) (.fork (leaf 0x115195) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1c23746a89d)) (.fork (leaf 0xfa1d439835) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1722d41c835)) (.fork (leaf 0x1da2b45288d) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x17a2b44e83d)) (.fork (leaf 0xc21642b849) (leaf 0x120890))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1de3ac5586b)) (.fork (leaf 0x11018f) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1c23646a859)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1a233464851)) (.fork (leaf 0x107163) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1d639471863)) (.fork (leaf 0xf61cc3585b) (leaf 0x11562326a))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1da394668c5)) (.fork (leaf 0x1e62ec59893) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 41 [43, 45, 57] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(bitC h 48 0 3 (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x63e)) (leaf 0x17e2e45b897)) (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x620bc15827) (leaf 0x1d639c71863)) (.fork (leaf 0x10317b) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ce19c31827) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x17e2844f88f) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1b21e42c857) (leaf 0x121812))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x14224446889) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x1e61ec3a873) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x13a2540e815)) (.fork (leaf 0x1622a452889) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x17e2ec5583b)) (.fork (leaf 0xe616c29843) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x820c416829) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1962ac45883) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfa1b43582d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x85)) (.fork (leaf 0x1822844e899) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1a232462889)) (.fork (leaf 0xbe16c2781f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x16e27c4b893) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1fa3746689d)) (.fork (leaf 0xfe1dc39857) (leaf 0x10d613266))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xda1ac2684b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(finish h)⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1722dc5a839)) (.fork (leaf 0x1a21842884f) (leaf 0xb4561234))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x14622c41803) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b2354698c5)) (.fork (leaf 0x1d61ec3686b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x2023f4768bd)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1c634c61883)) (.fork (leaf 0xc21742d84d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1aa2744a893) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1e61cc31833) (leaf 0x107607262))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x620bc1682b)) (.fork (leaf 0x1622b45588d) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1ae15c29817) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1de3b47586b)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x14210410811) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfe1bc2782f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xc611421803) (leaf 0x11620c05803)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x19a32c4684d)) (.fork (leaf 0xe61ac33863) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1422744681d) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x2023846c8d1)) (.fork (leaf 0xfa1ec3986b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1be35c4f897)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 40 [39, 48, 104] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [8, 32, 80] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ee2fc5b837)) (.fork (leaf 0xc21442784d) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1da394628a5)) (.fork (leaf 0x1021fc3783f) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1e635469893)) (.fork (leaf 0xf21a433849) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x2023045f8a1)) (.fork (leaf 0x1b617c2d81b) (leaf 0x122894))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1da3ac728cd)) (.fork (leaf 0x16625449883) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xf61cc31853) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xa212422809) (leaf 0xf616c1d81b)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1ae17c2c857) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1f23a4738e5)) (.fork (leaf 0x15a2744888d) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ee3646b857)) (.fork (leaf 0xe21bc2782f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x6604c)) (.fork (leaf 0x16629451883) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1d636c668cb)) (.fork (leaf 0x10aa13) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1b22644a889) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x2023e440879)) (.fork (leaf 0x3603c0588ae1582a048030) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 88 [87, 86, 84, 72, 120, 24] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1f22e45a899)) (.fork (leaf 0x1a214426811) (leaf 0xb8569236))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ce38c63867)) (.fork (leaf 0x15226444809) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b235462895)) (.fork (leaf 0x1d61ac3184b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1822844f899) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ca354648c5)) (.fork (leaf 0x10815d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x2023c4778e9)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x7e0ec1b833)) (.fork (leaf 0x17a2b45288d) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xc8589310))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1de3ac658ab)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1021c434831) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x102145) (leaf 0x7a0b40e80d)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x2c43883906a0cc19031842) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1d6394718c3)) (.fork (leaf 0xfe1ec3583b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xde14427847) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1e62dc59893) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 40 [38, 8, 104] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 49 [50, 51, 53, 57, 33, 113] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x16e2cc4b837)) (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1021f43a86d) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17e27c4b88f) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x10d1bf)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xce595242))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1a228448889) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1be36c698cb)) (.fork (leaf 0xf61dc39863) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xee15c1b817)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xb215c29817) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x19a2444688b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfa1b42682d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x4f01e)) (.fork (leaf 0x1c22844e891) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1d234464889)) (.fork (leaf 0xfe17c2b81f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1e638c59873)) (.fork (leaf 0x13225c4a889) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xee1cc2b837) (leaf 0x10e615266))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x20238440861)) (.fork (leaf 0x1822c456831) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 91 [89, 75, 27] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(bitC h 30 1 0 (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f22e45b839)) (.fork (leaf 0xc214426849) (leaf 0xb6565234))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x18628c41803) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1aa34c62895)) (.fork (leaf 0x1d61ec3786b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x14227c4e891) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ca334628c3)) (.fork (leaf 0xfa1742d81d) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1aa2744c895) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10960b264))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1622b41882d)) (.fork (leaf 0x15a2ac5282d) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1822f45a89d)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1da3ac5586b)) (.fork (leaf 0x13e2444788b) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1b235c6a899)) (.fork (leaf 0x108a0f) (leaf 0x12f82e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x12222408809)) (.fork (leaf 0x1ca2b452825) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe619c31823) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1ea3cc72875)) (.fork (leaf 0x17a2744681d) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e639c728e3)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1762dc598a3) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 40 [38, 36, 48] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1822e45b8b5)) (.fork (leaf 0xc214427849) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x2022043f861) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1e635c698c3)) (.fork (leaf 0x107169) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1be27c4781f) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1a631461883)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1da3ac668ad)) (.fork (leaf 0x13a2644a893) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1e61ec39853) (leaf 0x105e04262))) (.fork (.fork (leaf 0xd214424809) (leaf 0x15a29416825)) (.fork (leaf 0x1d62ec5588b) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1ae17c2b853) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1d239c64869)) (.fork (leaf 0x15a2744680d) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1be35c63897)) (.fork (leaf 0xde1ac2782f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2402803004003004)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1d636c6588b)) (.fork (leaf 0x1021842e821) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x17a2844e895) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x2023846f8dd)) (.fork (leaf 0x1021e434859) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1ba3344e88d)) (.fork (leaf 0x16e2d459893) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 40 [39, 36, 48] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17a2ec5983b)) (.fork (leaf 0x1a616c2b853) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1de39c638a7)) (.fork (leaf 0x15623445883) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12c828))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023fc60881)) (.fork (leaf 0x1c22844f891) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ce35c648c7)) (.fork (leaf 0xc217c2b81f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x16e2644b893) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ba3546689d)) (.fork (leaf 0xf21dc39867) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x20230440841)) (.fork (leaf 0x1da2b44682d) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1b21842c857) (leaf 0xca58d240))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1d638c5586b)) (.fork (leaf 0x12223c46889) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b235464859)) (.fork (leaf 0xee1d439863) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xce12423843) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1e234466851)) (.fork (leaf 0x1ce1a433863) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e6394718a3)) (.fork (leaf 0xf61cc2d83b) (leaf 0x13683c))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x16a2cc52835) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 41 [43, 45, 105] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2bf)) (leaf 0x1722dc59837)) (.fork (leaf 0xbe13c2380f) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1d639c718a3)) (.fork (leaf 0x102a03) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ae354698c3)) (.fork (leaf 0x1ce19c31847) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1be2844f897) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xf21642b819) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1a224447889) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1b23544c859)) (.fork (leaf 0xf61d439853) (leaf 0x1308b0))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x7a0d40e815)) (.fork (leaf 0x1622a453889) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1a61cc2b853) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ee39c63867)) (.fork (leaf 0x19623c45883) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfa1b43584d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x5)) (.fork (leaf 0x1c22844f821) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1a232463889)) (.fork (leaf 0xfe17c2d84f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ba3544e85d)) (.fork (leaf 0xf21dc2b837) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xa213c2684b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(start h 7 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩,⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 41 [43, 57, 105] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xc214427811) (leaf 0x11a804))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x12622c41803) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1e636c69893)) (.fork (leaf 0x1d61b435863) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2023f47a8dd)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c632c61883)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x123896))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16a2744a893) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1e61cc31853) (leaf 0x106e06262))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xee19c1b827)) (.fork (leaf 0x17a2c4568ab) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1ae15c29847) (leaf 0xc4581300))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1de3b4758ab)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1de1bc3384f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x19a32c6288d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ba2844e88d) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x2023846e8a1)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1762d459893) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x17e2dc4b837)) (.fork (leaf 0xa213c26849) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1e6354698c3)) (.fork (leaf 0x1d21c434867) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1be2fc4f897) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x2023045f8b1)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x122814))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x12e25449883) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b634c6585b)) (.fork (leaf 0x1e61dc39863) (leaf 0x103e00260))) (.fork (.fork (leaf 0xb212423809) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1762b45588b) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xbe1642b817) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1e23a4738e5)) (.fork (leaf 0x19a2b44688b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ee3646b897)) (.fork (leaf 0xe21bc3384f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x5d03a)) (.fork (leaf 0x15629451883) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1d6334658c3)) (.fork (leaf 0x1be17c2781f) (leaf 0x12689c))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1422644a889) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1be36c4f85f)) (.fork (leaf 0xee19c2b837) (leaf 0x1348b8))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x2023c440871)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 91 [95, 75, 27] (by decide))⟩,⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1722d454839)) (.fork (leaf 0xe214426811) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1d239c638a7)) (.fork (leaf 0x19224444809) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ba3646a895)) (.fork (leaf 0x1d61ec35863) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x14227c4e821) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ca334648c5)) (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0x124898))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x114a27)) (.fork (leaf 0x1aa2744a815) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xea1cc1a833)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1de3ac7186b)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1f23646b899)) (.fork (leaf 0x1021c436851) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x19222424809)) (.fork (leaf 0x1161a5) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1e63ac728e3)) (.fork (leaf 0xfe1ec3983b) (leaf 0x114621440))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1e62dc598a3) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 40 [38, 56, 8] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ee2dc59897)) (.fork (leaf 0x3383705009e1282300e) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1021f43d86d) (leaf 0x118629450)))) (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1b6354698c3)) (.fork (leaf 0x1ce19c23827) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1be2844f81f) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0x1b61742d84b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x16228448889) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1e61d439853) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d22e454889) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xb215c29847) (leaf 0x11d88a))) (.fork (.fork (leaf 0x820c416811) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x15a2444688b) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1be3646b8c7)) (.fork (leaf 0xe21b42682d) (leaf 0x12d82a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x4e01c)) (.fork (leaf 0x1822844e891) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1b234464889)) (.fork (leaf 0x1be17c2b84f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1e638c69873)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1c237c6b89f)) (.fork (leaf 0xee1cc33837) (leaf 0x10de14426))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xf61cc2d853)) (.fork (leaf 0x1622b454831) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 91 [89, 75, 123] (by decide))⟩,⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 43 [44, 41, 35] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1722dc4c839)) (.fork (leaf 0x1a214427811) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1de3a473867)) (.fork (leaf 0x18624c41803) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ba354698c5)) (.fork (leaf 0xf61bc3584b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x14227c4e899) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1aa334628c3)) (.fork (leaf 0xba16c2681d) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1da3945686d)) (.fork (leaf 0x16a2744c895) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xb613425843) (leaf 0xf61ac1d82b)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1822f45a8ad)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1da3ac6586b)) (.fork (leaf 0x10f18d) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1f23646b8d5)) (.fork (leaf 0x10716f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x18620c21803)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1da3746684d)) (.fork (leaf 0xe619c31843) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17a2744a81d) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1d639c728e3)) (.fork (leaf 0xfa1ec3583b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1e62d459893) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 40 [39, 8, 104] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1a21442784d) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x2022043f879) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b635c69893)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xeadce252))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x2023e47a8d9)) (.fork (leaf 0x17e27c4781f) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x19631461883)) (.fork (leaf 0x1b616c2981b) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xf61cc29833) (leaf 0x105603262))) (.fork (.fork (leaf 0xb214424809) (leaf 0x7a0d416825)) (.fork (leaf 0x1d62ec558a3) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xbe15c29817) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1d239c72869)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ae34c63857)) (.fork (leaf 0xfe1bc3582f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x610a212422843084)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1d636c658c3)) (.fork (leaf 0x1021842e851) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x116a2b)) (.fork (leaf 0x1021e43a859) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x17a2b44e88d)) (.fork (leaf 0x16e2d4598a3) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 40 [39, 38, 104] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 55] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x17a2ec598ab)) (.fork (leaf 0xb615c29813) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ee3bc73867)) (.fork (leaf 0x11e23445883) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ea3746a895)) (.fork (leaf 0x1d61ec3582b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x2023fc70881)) (.fork (leaf 0x1822844f891) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ce324638c3)) (.fork (leaf 0xc217c2b84f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x13e2644b893) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1ea1d439835) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1da2f45688d) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xc21642b819) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1d638c6586b)) (.fork (leaf 0x11318f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1f23646a8c9)) (.fork (leaf 0xf61dc3a873) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xae12423843) (leaf 0xda1341680d)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1c234466851)) (.fork (leaf 0x10a163) (leaf 0x128820))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e6394718c3)) (.fork (leaf 0xf61cc3583b) (leaf 0x115623444))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1722d4598a5) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 93 [94, 89, 85] (by decide))⟩,⟨(up h 41 [43, 45, 9] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1722dc53897)) (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1e639c718c3)) (.fork (leaf 0x104a07) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1ae35469893)) (.fork (leaf 0x1ce1dc37867) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1be2844f88f) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1b21642b819) (leaf 0x121892))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x16224446889) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1101d9)) (.fork (leaf 0xea1cc31853) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d22a452889) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1762cc5583b)) (.fork (leaf 0xe616c29813) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xda1ac2682d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x7)) (.fork (leaf 0x1c22844e899) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b232462889)) (.fork (leaf 0xfe17c2b84f) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xfe1dc39837) (leaf 0x10d613424))) (.fork (.fork (leaf 0xba14426845) (leaf 0xde1ac2784b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 91 [92, 83, 75] (by decide))⟩,⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1822e45b899)) (.fork (leaf 0xe214427811) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1de3a4738c7)) (.fork (leaf 0x18622c41803) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x1d61b43584b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x2023f46e8bd)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xc21742d81d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1da394668ad)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c23746d89d)) (.fork (leaf 0x1e61cc29833) (leaf 0x10760740c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1da2c4568ab) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1ae17c2b817) (leaf 0x11f80e))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1da3ac718cb)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x240280300400420780e018) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1de1bc2782f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x12620c09803)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1ba3346284d)) (.fork (leaf 0xd619c31843) (leaf 0x12781e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ba2844e81d) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x2023846c8a1)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13583a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1da394568a5)) (.fork (leaf 0x1762d459833) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 40 [39, 56, 8] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 43 [47, 11, 107] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 14, 12, 32, 48, 80] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x16e29c4b837)) (.fork (leaf 0xe21442784d) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xde0bc15827) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b635c698c3)) (.fork (leaf 0x1d21e434867) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1be27c4b81f) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x2023045e8a1)) (.fork (leaf 0x1b616c2984b) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1da3ac728ad)) (.fork (leaf 0x16625c49883) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xf61cc31833) (leaf 0x131832))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1422741081d)) (.fork (leaf 0x1762b45582b) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1822f45d8ad)) (.fork (leaf 0xee1642b847) (leaf 0x11e80c))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1d239c728c9)) (.fork (leaf 0x19a2744888d) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1be35c698c7)) (.fork (leaf 0xde1ac3384f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x79072)) (.fork (leaf 0x1662ac51883) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1b63346588b)) (.fork (leaf 0x1021842f859) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1722844c889) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x106a0b) (leaf 0x110619268))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x2023f44087d)) (.fork (leaf 0x10e1b1) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 40 [39, 38, 56] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 55] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 43 [44, 35, 59] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x17e2f45d8b3)) (.fork (leaf 0xb615c29843) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x19226444809) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ea3646a895)) (.fork (leaf 0x1d61ac3182b) (leaf 0xf15db256))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x2023fc7e881)) (.fork (leaf 0x1c22844f899) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ca354668c5)) (.fork (leaf 0xc217c2d857) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023c4778d1)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c23746a8cd)) (.fork (leaf 0xf21d439835) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xf61cc1d833)) (.fork (leaf 0x17a2b45282d) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x120810))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1de3ac6586b)) (.fork (leaf 0x10d18f) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1c23646a899)) (.fork (leaf 0x1021c428831) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x109145) (leaf 0xba1340e80d)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x101163) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1d6394718a3)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x114e22442))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1e62ec598a3) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 41 [43, 45, 33] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ee2dc59837)) (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1021f43683d) (leaf 0x118e2a452)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1b635469893)) (.fork (leaf 0xe21a433849) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1be27c4b88f) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1141bf)) (.fork (leaf 0x1b61742d81b) (leaf 0xced96242))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1a22c448889) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be36c6985b)) (.fork (leaf 0xf61dc39853) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x4207c0e81b)) (.fork (leaf 0x1762b4558a3) (leaf 0x1686c9590)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1ae1642b853) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x15a2744688b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1be3646b857)) (.fork (leaf 0x1da1b42682d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x5602c)) (.fork (leaf 0x14227448821) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1be17c2b81f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1e634c59873)) (.fork (leaf 0x1422644b889) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfe1dc33857) (leaf 0x10e615428))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xee1cc33863)) (.fork (leaf 0x1622b448831) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 91 [89, 123, 27] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(prev h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(bitC h 30 1 3 (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 43 [44, 41, 107] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1822e45a8a9)) (.fork (leaf 0xe214426849) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x13224444809) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ea35469895)) (.fork (leaf 0x1d61bc3582b) (leaf 0x12b826))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x2023fc778df)) (.fork (leaf 0x1822844f89d) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ca354628c3)) (.fork (leaf 0xc21742681d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10960b414))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x720dc1a833)) (.fork (leaf 0x1da2b45588d) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1822f45689d)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xc758723e))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1de3ac718cb)) (.fork (leaf 0x13e23c4580f) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021c43786d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1322240c809)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xe61ac31843) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ba2744681d) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ce394718c3)) (.fork (leaf 0xfe1ec3986b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1762dc59893) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 40 [38, 36, 56] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xe214427849) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xde0fc17827) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x2022043c871) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1e635c69893)) (.fork (leaf 0xf61bc3686b) (leaf 0x12a824))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x10ea1b)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1a631c61883)) (.fork (leaf 0x1b616c2581b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1e23b4728cd)) (.fork (leaf 0x16a2644a893) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1e61ec39833) (leaf 0x105e04406))) (.fork (.fork (leaf 0xd216424809) (leaf 0x7e0dc17827)) (.fork (leaf 0x1d62ec5582b) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xee15c29847) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1d239c54869)) (.fork (leaf 0x19a2744680d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1be35c63857)) (.fork (leaf 0xfe1bc3384f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x640a813024043084)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1d636c6584b)) (.fork (leaf 0x1021842c851) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ba2844e895) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x2023846f8d9)) (.fork (leaf 0x1021e434839) (leaf 0x11161b268))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x17a2d44e895)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 40 [39, 36, 56] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 55] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 43 [41, 35, 59] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17a2ec5583b)) (.fork (leaf 0xe615c29843) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1de39c63867)) (.fork (leaf 0x19623445883) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe21b43584d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2023f460881)) (.fork (leaf 0x14227c48821) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ce35c638c3)) (.fork (leaf 0xbe16c2b84f) (leaf 0x12589a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1ae2644b893) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ba3546685d)) (.fork (leaf 0xf21dc39857) (leaf 0x10c611266))) (.fork (.fork (leaf 0xda13425845) (leaf 0xbe15c27847)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1822fc5b89f)) (.fork (leaf 0xf21642b849) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1d632c5586b)) (.fork (leaf 0x14224447889) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1f23646a899)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1101a7) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1a233448851)) (.fork (leaf 0x1ce1bc33863) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14227c4b88f) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e63ac738e3)) (.fork (leaf 0xf61ac2d83b) (leaf 0x1368bc))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1ba36c668cb)) (.fork (leaf 0x17a2d452895) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1116222844704ed10d60f68943086725b413e44318df62d2a217c5cd014e0ada216cbb91001100e2e685a8880322d452b8a1a87ff240c483827887fb16a41fdc441087e09da0f6c93f03da250a1fcc4c509a60fde480899a87eb104c20c827a87e73fd48024347868e38e21f8c3471c6d0fbe1a38e3487db0d1c71943eb868e38c2159c2b31a910fa61598d4687cf0acc6a243e58566350a1f1c2b31a810bb61768d3a87b30bb469c43c185da34da1dfc2ed1a690eee1768d3285eb0bd468e43ab85ea346a1d0c2f51a310e7e17a8d16873b0bd468a439b8016343217ec2fd19750e6617e8cb8872f0bf465b439585fa32d216ec2dd19350bbe1778c8a87270bbc64442f385e631f216bc2f318f50b4663682d105ae317a1c8c2d118b50e3e5a2876e87072d1435b437d969219d21bccb490ce50dde5a4867086eb2d14333437395de1ac4400436d969a02a41b5c4c902650da621d827686cf155c1b2c38b08090d8e39d873d16c50d864598a5714390d7e14186a7121e1a6a1adc13716990d66726838d1c9d0d1e71680011c5d0ce61108b50866f017c5a843239416283413c431f969e1f145ed87c2862f324c3598c9485eb34441438d1285db34bc69881a183422d42175cd1f173a348216dcd4b1a9a0b4e0eb8b50856734f41478d3e855333f467d8cd1172e334a005ccbf00160be417e8cf7055232ac65d8ccb00160bf416e8cf7055233e466f8ce119a2334c6638cb9062e32a2154cce919ce32845c58ca280170c7c19182fd197a0be465782f5193e0bbc64882ed05660b4c16d82eb0552002c80190011841002e0058c2e85530aa461e42eb85d6311a16dc2db18a90b4e1698c6485670acc63a42ed85da320a191ccbf199d0c7e17e82f905ba338c6728cd119a632fc6658cbb195a0c5e64d8c93170a3252168c2d1189209fc62542d185a2313217eccb1051232ca17cc2dd05ea327216ec2f905fa0b7416b82d118de31c46348c5d18be3164626816918950bf61798c7e85f30bbc64642f585ea0bcc1768c8085eb0bbc64742f398ee000c63c42ef990a0a0c64342ed85660b7463942b385a60acc63142d385b60b4c62942db85d60b6c62242eb85d60bb48008fff183d0bb60058c2c85d70aa461d42dd85660b5c63042b385a60acc62842d385b60b4c62142db85b60b747ff8ffd18390b760058c2a85b70aa461c42d785660b4462742b385a60acc62042d385a60b5c7fe8ffb18350b5e0058c2885a70aa461b42d1856630fc16882d31ff23fdc60b42d380163092168c2a918650ace15982d11ff63fe460c42d18016309a159cc3505532d1c618400b9686308a004c00917b2002a153c00917ae002a152c00917aa002a14ec00917a6002a148c009179a002a003c009177a002a002c00516e6001a147c00516e2001a144c00516de001a001c00516da001a000c00116d6000a143c00116d2000a141c00116ce000a13fc00116ca000a13ecb49168a2d7a13dcb4716862d7213ccb4516922d6a13bcb43168e2d6213ac00b167e0022127c00b167a0022124c00b16760022123c00b16720022122c00b166e002211dcb330015087e598800a843b2cbc005421b9632002a10acab70015084e55a800a841f279c005420593ca002a101c9e1001507d64ef800a83e7233400341f19196001a0f7c8c9000d07b6463800683d7231400341e99142000a0f3c89d0005079644a800a83c71e2c00341e18f12001a0efc787000d06de3c28006836b1e0400341b38eb2000a0d8c757000506be3aa8002835b1d4c00141ab8db2001a0d4c6d7000d069e36a8006834b1b4c00341a38d9e001a0cec6cd000d065e34a800283231a3c003418f8d1a001a0c5c68b000d0626344800682f71a1400341798d06001a0bbc681000d05d633f800682e719f400341718c8a000a0b7c643000505b6320800282d718f400141698c76000a0b3c0070c7200120b2c0070c6e00120adc0070c6a00120abc0070c6600120aac0070c6200120a7c0030c5a00020a5c0030c560002093c0030c520002092c0030c4e0002091c0030c4a0002090c0030c46000208fc0090c3e002a08ec60d0011046e2ef8008822f176c00441138bb20022086c577001104262ba8008820f15cc00441058ade0022081c4e10011040626f800881fb0e7c00240fb873a001207cc39b000903de1cc800481eb0e5c00240f3872a0012078c393000903be1c8800481db0e3c00240eb86da0002073c36b000102fe1b48000817b0d9c00040bb86ca000205cc35f000102de0d98004816b06c400240b3835e0012058c1ad000902be0d58004815b06a40024099834e001204ac17b0001024e0bb8000810b05d4000408382e20002040c0bf000901fe05e800480fb02ec00240798172001203bc0b7000901d605a800480e702cc002407181620012037c0af000901b6056800480d70214000406981060002033c0810001019603f800080c701e4002404f80ee0012026c0730009012e0378004809301b4002404780d6001201fc067000900ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1a6a36fc72916991b663908b4c8daf1c9c5a646d58e462d32330c84d16a5185e4248b528743002430b4397954e16ec50c4045808a19845a742f387420e5c6828d0719fa33ec15486d5072e34141548cfb19fa341c3998ce919da335c65f82f28dab2d2c0a48ce719da335c65f82f2872f0e5c36a86d7072e32fc1798cd919820e5431c831707260b5c335839118ae2de462c46d7872e334c66b8cbf05e51b566688cd7197e0bca369c2510da30d1418941f983f22d3a1dec3b5077a09da30dcb57161a1fc430d46cf81b6035c13b46cd96962174358844880632d2c32d80308d6f26545ff899a8d6b2d440c9822f045504e609c8b4c8d5325dc4bf8b628d3f1014204837f009e09ea34cca8718022a02335c66b18d519063208fc88d2f19047e34397872e33ca18bc317192d18e631c8ca48d2b2ab4543469381520d3c15b468f916e26fc49f468d916e251a345cfa315623e92344cea108363a8a343cdd1104a374a342cef112de3bca341c8df076e265a340ce1306923842088cddf1bc237446e98dc5177636f2087cb4b02222e3c087444781ba17f4189422984522d4208cc9051212111c5ab4115969604645bb81148cff174c15b467d96a6072c18c830e8cf315740e0853c8ceb2364339c65311dd19a63c8879904f10d5e58f866886930d24339835716a119ce4438b4c86930d245a946718d961c82185c30b16ad191e0e583088737061c14a42f9969e061c19581f885eb1e6c3ce827885db09fc3234187830e1db45a742eb921e242c13c413d969a0d6c5c4813c85bb3a842158ea285672664602899480170bac33882b305da0bbc69682f5001632fc16e8cc707360aa466d400b87360aa417c8cdf19ea002c687467185b6355a175cd6b1ad219c46ac82eb1ab519c61778d2907b20fa41d5c2db1aa90bbe1d58671072e33d417782f919c119c6685839719e2339c6748d0919fa2e6467d439785de337465f82f385a2330a177c2d105ba3322168c3970ce219cc17782f30cd60b42339c317193119c631c8ca68cd72d44634806118cd199e70f80071c41199672d80051cb9198e73488df1cd5191679584cb1e59190e7cd8aa91f3119067e285bb1f850e667f282a71fcd0bf67f680091fdd0be616e8ccd05fa18e417c8caa85bb0e64320831705b9190631c8ca8862f324c18b8b4b0122325216dcd4b05b62d4c3cf8d4c8c7f0b2414b808f135a2d2a31ec195045e08a231dcb510466014c1124639994202ac651463799f633f43a7874904f918d646b89b30ca223ba319cb5715d61f7c56c4631870a0ed41b7462f96ae2434303462d937626dc5b1462b83e609f2314c64f0c8d189e48a86a50d3518960c8827c8c4728745fd8a1e8c4302bc30fc0a104f5187677889811de5186e5ab8ad1180e2b621b4c43706d116be2d78b568c332d5c58589ff15a103c623580f108e118564fa89f704f1184e3e08b4e8c1f132402d840485a70b4c3cb8b528b772bb42dd8b568c1b2d3439181a30c171cb413e460984a6095413b460795d227b456d460590ce0cbc5a7453f8a7e150c5b046038df22d2a300cb4f038217d65a78185045e07fa2f5c2c7030a0a6a2f1c255010d178606580cf04ed177e27884ef04ed17762a0854516c1176e265840e8bb323e447f827c8baf22dc4d4890d15d224fa2e7c94317f625120d1cb4d0e46068c39045b3858e0afa057c2b7057a02bc2d3c2c904f516863a5874d16c5167e52c8a5514a6295c13e87450e8e2d8a2cdcf7914b63dea2cbc97d130609f22c7c9f915010a5614a8b83053116365a9834b0b1706f422845878d4a1bca110cb510a3e157427c8405044203bc056c0ad04f512d649184b48b0b234413c457d924215f22c1cfcb0baa3f322bec8d1132d15de49189968aeb2d4c44087f1109d15ce5cf82268ae3280c50082788adf234c477456b9b0e36722b4cdd1059a374a2b1c72f0e62145209dc13b1699157e0cb81af04f10c261848b528ab31e3c2a9c7630eb506760ce81a50e4915467d6829d1f5d15265da83088a733de47bd8a5d14be09f2269c86316a60d0c269452f827a2d3226bc86309ad04de5a68b87026d14b67628ed88a573ce41488f3a8a333f3c28c452189ca16a228fc55d081113de27b8fd88a3313dc7eb451794aa294c5b1451596122c045b1451391aa23ba185c5b3176616a201ac1ef03e623b2019cb5306162ec418340319696218c37a402f805e2d2c01989b300622d3c01a8a9d116e2354477450f969e218c3ca81b7969e1f040db87be8a131e5454345078dbe1c9227ec76704f913ee12b85ae89f32d442ae822489ef3f4c1528fd489e726cc4e984f289eb1fe43fb827889e723544cc44d9923e1362270c7f50fe609e226fc6f3169513765a588630de5136e3ca8a8689b3247413c422b84562d4226bcb5310f2135612f830889a72d4c43c8454899f2d2c431848a898722dc5748a1889730c2c5a94307860e2d4a25ac92104f112ce46a8a8489230a942f1431196a60d2c188448f86222d4a244cb4f10c61e54244448d8b5a2d5a245cb4b13661bca244cb4f0cb62a743df446d87520e8c13b446795de2b4a231c193058111765a9831b04be0c3222bc2870ec21e443ad445584a20c42228c311176e0c2a112c22516a1113e56c8b56889b281c504827888931bdc5a544478b9616a2219c9690865) (ReplayFast.packedGroup 6 0x34c411489184ca05f2446c2770c1205f2445ca5714b209f235dc6bb0d351ace3598b4a910f0d241a1872891072d3c119886b808207ea160c2bf171a0b022b9cb510ae60892433c795152e2a2a430c3ad01a22052428c33d06a22d82427c87d10ae1d42426c03701a206fc2bc484b84d21c9a41dc26f04da09da41bc87d10aa1ca241ac1bd0386185a419c1990e4520b627684eb04ed07de0fb8ba503f120ae0c18201104f08bc119827a904b1304251482386860c840de83129033029c04685e2902f2d5c57489f30dd5205601c81d90af120464fd89fd04f1203e46e89948faf3c047728ec91da11e9e4d4893e8f173d647b747899eb23daa1f6cf4d1e420fb23c3cef71e151e167668ee08f073a9c75e435986b23a423c0ce7d1d21199e73e8e968cc7199c331477f9bae37b23becdd71be51dc62368dc08edf36b46e0476d9b5a371a1f1c3e31b390b6e16d8d788d03357c6bc466585b635ca1f5cd5f1ae50efe1df878b1e190efe1df87891df10efe1df87871dc50efe1df87851d9d0efe1c987831d7d0e4e1c986811d510e4e1ac86651d250d661ac8393077e0fac721435986b239fa1c9c76d07261e04702476d8d721dfc6f746b98cf61df46ec467b88da1dc46e1446d88da1dbc6d7446d87c61db46cf43e387760f8c6c443bb85b60eec6ba42db873a0b6c6b0402d801e003413f805b08da00b2321c4cb13ad156614389fd0fee1562320c9db0d7115b6559867a8a3b2c7c3eb43f38ada1472168c2d10f4d0c5e1688ced062e190c681439d85a20e741f98cee8aa31544320479f8aa21e7a3c6c78d0f3d200e7bb8f888fff3ddc7c347fd9eea3e1a3e9cf551ecd1f467aa8f648f933c5c1f847c79dde3c123e2ceed1e091f0e7778f028f833bb478147bf9d8a3b6a3dece9d1d651ee674f8eb48f6f0f9c74443479bf20d1a3d8cdfb068d1ebe6e78de28f5b373c6f247ab9b4a36e2005c00b1b291ea60058d928f4f33b41ce42d18f4e0b4466247a79982336217ecfdd05f90fa67ed82fc87b33f747f043ab9fb63f82177c2ef1af90e461778d7a80170bbc0058d7e85e70e446b142ef8f4e0eac1f483d905e60bbc69547a78722359a3d2c3911ac90bf67ef82fc89ef3f4427b46419f8219023cfcfbf0c811a5e7de86968f2f3eec34b45519f2e15423c6cf950aa119ae7c9866a8c8b3e4433546399f1a18e21f8cf2907e10fbe79383ee8a573c9429586451e6514ae2958f408f173bd43c4cedf0f0f3b2c3c2cebb0f073a94340ce8f0ccb0d6473d43e79c920f9a1f2ce4707c90f0672283c08cc739041df435987d6198c3328e3f06b23942332c6651cbd198e3318e6c868f38341a3439f9c120e7a1cace070729199e701839287d71e041f586671c021a0470a46678cce388a3c0cdeb0eff37543becdbf0ee336ac3b7cd9b0edb36141f1cd7107770b6c6ae439d9a020c5a16dc64305b60f8c1dd8d2319fe0e7216dc2db1a9d190e67583f39982335216bcc5905ad0e6662b82d685fb0fcc17e83991fd50bf617e8ff287e70fcc32183991fd1190e17e8ff08aa315447d586431f4115462a88fb48cd719ac7d486431f3d19ae2a88fb28c7318e47d386431f3918e62a88fb087e30fc43228f3687e314ac7a243ef87de191479a43ef8a563d0a1f6c3ed0c8a3cc21f6c52b1e7d0f9e1f383ed06b239621f6c6651ccd0f9e3318e7487cb0f941f383591cad0f9e3328e6487cb198c73943c187820f941ac8e5487cb199473143c18cc639c21dfc3bf07820d6472943c18cca39821dfc6631cdd0d1e1a383bf0d0238721dfc6671c550e7e1f8839f0d02386a1cfc6671c510e561f783950d0238621cac6671c4d0e4e1f683930d02385a1c9c6671c490e461c883e705e6349c1e0439185b6354a18bc31707ca0efc1cf8d24862f0b6c6a842d7872a18e418b839305ae0e44335465d8cba01145a547619e3a26bc78d43fd96ae17241fe46a196ae17341fe417d850e07440cc817c8d370a0c350869a854f0a9c5944087850602340434631800218c23adc2830186028c04346278506189a314c27f0c51154e14385528c0f0a0c05380868bc70a0c2f145b38c0e2d5a2d0c1930b65167e5298a550b42167a3acc287039e066c0be45878b0e2d2a3abc2830d35141e2838b4c8eab0d24445444396ae110c201445596a60c6c22a47538fc60d7a2d8c475171211ba186cb4b0dea2f8421841fd96a60c245d4830c83f72d3c0fd8b9b03f916b65ab85b1179616b209bc137027506760ce8b4c8ea321345a940c1851203023a3c5b116ad16a62d48b568e8b001c44c47438f8e2d3a39ec001114d0a961528b1c8e7700144674611854e1842379c6f316951cde37a8b4a8e53213c5a9472790962d4a36dc2890db50dbe000836e8d23000c3484725852227a2391c28702f9138e14884e28e430a3c3c6471f8506021a2bcc27f0059089e1138b5083730a3c0dc429d853a15e2111c22316a108061008b4e8e3707ec5a7407b800601ea0fbc1f7169d1c5e0fe8b4e83ff07fc5a74713850e1d6a1aec00706b91c463e28b4e8e131efc5a74703854e2ca2380cad516ad1bfe56c8b568013002459a46fb95a22d5a37cc85116a51bde56d8b568ddf2b5c5ab46eb95a62d5a09ac135169904ce0998b4c8b5716ac5ab46e7861a2d4a187c30f16a511462288b528dcb1c945a646e18506))) (q (ReplayFast.packedGroup 6 0x27b45a24b4990c6060c5a746b390ba1ac4379409181221aca59ecb4f0a8e2cf25a3c7e515de2b725a2ca1b17ce28825a1c7f1161a2b725a0c98311162cfe001848104f52cf602181f896770fd42ed4b39917e1cf259bcaeb15b927ee4fd880e966b017c5a6422796a2089c5be8228966726cc4cb489980be0882407c8d11131041e4ca880f11b613d2080c101020e2d82598c34f0671133e5a5865b099d2cbe4f68b0b15b92cb6394834904552cae054813496530634391435b86b601bc09941f181e209ea0c4c8f5031207c2593c8b7152a23d44c381f183e209f2592cb0d0df52c8e5ab826908052c8626480a908d5182e395860a94df07e4058871a94732d3436a8be30dad051e4d9899881670a4c0598296828b05140a38b6081fb03f413d4a3385520e745378ce6941f0a3c13e49bb95de28e23e4ca3312810bce1cc8d6f16a22d3c6ad8a0905e635dc6c5468b8d1626ea3b0c7610f910fb6507876107d918e634586388a571d8429547a587321e92331c9d30cc50f064e983c087cb274c1f247b793a61eda1c8c39907212c7e1cc82f285b70b5c1cc82da85df0e64177435985ae0e644e983588ee30e6416b87708cf70e6416b867a87270b5c1cc89d307263af2332c2d70732199235cc2d707321ae46f643e387320b5c1f143bb87320b5c1dd439d87320b5c1ce42a987320b5c154446d87320b5c2368dc68f57002c3d5478d8d161e322a8c68b0aa11e7e345879e8cd71a2c33546458d1619123e9ca0f0fa51f4650787d087df1d841f743f18ec23c641f84b1d941e3d4258dca0f1ea52c664e2870287130e242354b17839e074c13b4b05833e0afa57bcb53061e2e542474af584f21d0c455893e83b7076c0ee827695e31f945a9834304d62e541874aed8ad2377a51aca8d15262d8a271cac709c62d823a1c913122a09e2380cae90e01184e5a7874317ce184a241c9ad146911ee23d848316c12b8e5a9831b03f913ee5ab85cd09f52b8667e873319f515d65a987f116a615d44408bed10912b664f6888b143d288e4578a2295232044548827895af2d4c0ea8ad586860c3a568c59b1f052b3e45a827c8dcf2d4c1a280c70dcd2b3616b83991ade0f8a565c9ad132d2b264f986f6958f105420b8b6087030fd41c0840e958b26a44cb464b8cda192c176426b8fca09ac1a1848e95873a347578eb115831a2474a8e771d011f366c08a090f9a2d3a55fceab1d5a1a2473b8780957b0bd45404abb953a270a55cc0d3063617f40fe4ab78996101255ac55d0ace2354559ca9515112ac61c685da95232ba43d4c8af1431002e1cc87a9156235b45558a9100152ac61c8800a955728246ac4a0f9e8e28147a443999a3e061c69042d785ae283c5a5865f07312a867f182fc95230bcc1774a8f8d8a1b822abc5570a791abe3578051930624f2017c051005e15e253ec1d503ae2a0a25bc4b7094526e65a980c7137129ee58689ff15b929ce26589cf08e929be67e814919f529a61c584bf08e9299e13c85710ef6115a531c05b14b9297e4f98adc94bb00dc2bc4a438dca05d436c4a4196961cb432b898117be1cda51ec72f0e622d8a4c0c981169528ee5a6872b0d821b7a51cc8b9146b1ac449f4a3397c2251a518cb4d0e561b0437247578d8a1d5a019cb5303aa0d2c01948f195320a9a0f5c8f103d623ba50acb5100ba2d442b0819f03a60ce204dc03b0af1022604d80888e0327b43804421884209ea4e3cb530686271a18bcf6d1efd09066c082411b050b466b783ea85530b44154831694270f0c1e281f8941f0e6402282d6941b3a0474a4a0b9b021f2c6c14a099b0208dc6c14a079de2121c77949fd9eba3db24fccb4d015204ca4f4cda91b61165e77885971de5279e54e8a8293cb251c0d3893e93c727cc4f0c8b7152a264a133c3b9076609da132c26504ce09da4efc25b04ba09da4eec76914b2285a0afc03d04f5056667e8cfb02b2057c13d49db969a0d2c09949d79dd23bfa044c0890e3d274e71d88b91c79271e0ea8306909b017442649c38cd22a0a4dfcf711f0526ee3c6864509ee1e5c1d5851907d126e65a983210b192086410827c936f0d345b049b19b6237124d7ca9d169d267635186e0932728640ef8a208cb32d4c1838ba70dcd064632c88f10322184a326c64d05d9262e36f8be50da9261e54a8985916e0626477818911e9260632b872d0c0522c6219827d116225124bfca9513d6227a4b9c8b715fe24fa4b8c65b154e23ba4b7c6c70dc125ae5a586b110e21bca4b3c6af1149063e0c781890e6d258e5a5872b0d56112244fc88b113d034606680d104ed0aee15d8b9f05792556134889292a32a3c544494b96ae1734185493782c605845b0492b95d22d5c2dd82570b5d23fe30b8bed0e5123ae32882ec91cf181418c872891cb0b1c0c982c091c32d2c2cf888b0caa0c32467c0ab01521b623ddc34306251ed63dd87b50c451e3e3c9878f04f1233632982ec9197060c464c19b0e45231e21d80cd103123160c188c383761c8a460c2c901420aea454c6a715fe2292453cb4b10ba1cac35589b30891209636788248aa71e3c2a948a5916e1e9a451cb4b0d5a1cac22448a1969626b4356872b10c6112244fca21143e22cc3b4827c83df287c0f78a18913b26944d88516913727bc4f88278913322b439e489790b622563ca88529127) (q (ReplayFast.packedGroup 6 0x27dc610408784c61104052808693d33b4477587c7182e1ff43c684f7154214643cb86451f063dc45c18c2b1dfe1f5c342c6851db924ce6ef81110d0e27a20d3c1a7126a24cc0c44b918b762bac14945338b5e14cc24649c796a62b5c5c889c68f9f36043e78d82990715a46ed46118b721842606ca45181a291a16ecea11d460b742104c8195d22cba63fc18713da130a63ec85710ca2d8a626c4f5165d10d65b8843492d325a46264c7b868a0ada10cc219056d0b2e16582c516c114be04e852e98f323745dd4c778fd21fac13c4c759d4217647514c738ac2017c2024c71969a031c5a544af896212ba637c77b0e2531b646a8ac48fbf1f7c53d4c2385820b1c3104bdb9696308c5ed88a298d72d5c4f983f098d337fc1978dfc85df0bbc6b78d7698cf3ae44888eb6942f1dac45b873f942e303450c47398e721cfc13e457f8b7615fc37f403f807e0802632c6cb1485318e25184ad094e2d825fcca1b17f2287a630c05f098a101262fc23504622d82608c9f309ea2b72060c6a50dc101d603a807d182203025f7ca8917de2a022a4c5ff03aa0c4a25ccb5301a60c845a9854909712e261758b8898bb24445c44b139626002262dcb0d0fbe2bac52f4c5991560bac39e47bb84a21eea44ac8811129315e17a888110a5315677d8efd0d0a3b743c24c5396a60c6c2f0830898a32d3443f872f0dbd313e19b8338989b22d43e44b5b824a2d6a337c66f0811312e5a9831b01a60c22624c74317a5308e6118b4a83d706940f54c238d5a1cac3014acf95d2222c56c8b550ece2b3a1f8c90d07e12fde5a980dd00652eee48c89cf13292d6e3348628963b37441728dd289c3236c46e84e093872d4c1848b93061d0fc657483f08f5f2a5c4e147ad8f5e1eb46e88dd31b922eec6de4b1b8bf6177c2d449d3935224344d047d391ba2a0a0d2c737034a1bca3e8c31b0ec3097c189421b9432086c50e45ad8b762ba42d6452b8022005c1b48385097e11aa1f8cb570dd62fdc37b43e78ec20f9a1f6c3f107cd0f061f887d0872b0e541e043918722363a177c2ef1b210f9e58d87d2877f2c6c7b143998a563bdc78842d787da274c16b8399077d0f961f289d307ce3a2a43cc3e51d0d212e1f28e848a5714ac58e43ef9e2a0fba2b3c0df18450cce2b38b50865f0cbc5a7833310f22d2a3f3c7e70f2a216c425422196b608825e9c14b17a5311e2ff831b01a607543dd4c45897e132c61f4c4392021a9c4b74b47921a2d1a618c9bd186130760a58c1c977303840678bb895932b245ab4a63818a298a4aac5fd12a920de41b8b5298831f8c35386e0919706ec465484f909e2d4a569cb5715d227b456948158762205248dc91b12dd27ee49089fa973b2e745a948c989d2232247fc8ff16a50e0e04883828f9b1f346c146818f4a1a0261fc9ad133521b628b859f10da112261ec8dd11b609e261dcb0b0ded30e645b8a9511dd30de57786ee89cf139c2748276986b1f943754c3396ae177c2d54c318d6230b2617cae916ad30b645b8aff12911c065ab890516161c02615cf1307dd30a602e8578984f0c7418a8b60984b05cc3014c2381c209da0f5c1eb04f930863b28712983f295c45e8a48983b049448188bf17a5306e5ab85fd0b5d2bf657e870294cf299c13c4c19898a128a533c12702461f6c53343f7935a0fda5bec0d501b209da09dc8b712e104e65a6813916fa04ea60bc7610fa12dfe5e589a9122223544cb406180c22d42297cb4d02722dfc2974c1180da01c414b4c0791ba236c5f04c019df62ffe58e8f0f0a552fd64318bd497db008400c85a7013a0aea341c9a90d05090e6c082431b0505360a68733169901f603c8081052d01d603a807d052d2f9e5a5844917b6180a5f1c79510c6214c5f0c7ef0fda09e25efc021003e33f467d8159029a2d2c5708b4c95a33d5c7ae8f7310061e3427b8aa10a321e5c568864497b324444d6899697af2be4381460596a618145eac66117ea1c9a5e9c615085322bc39e4425884a10a45b047878f0e0fb25e6cb5311b623745e482790fda1c9a5e4c8db05e92f16599858591ae16125e0c05f16a12efe5ab85ab17921d1a5bbcb5103aa2dda43dcb5310f621643944bbd935a26825bdcb4f04022dec0ff4bb996662d2a5dac91704f2236c4ca4a33946632fc1548ce919ce2b840638cd1073928ce5a58cd3197e28ca5cac6a30fba2e520e2c1c5039209da5d9c0f904f501de149807705312ec66e28dda97532d2c6698a328c7b18f45a8448395de120a2d3c2c70b4d2e9e3b38a1897472d4c0698ae28b5b2d5c2e582570b59245e48b891b04f12e8646d8917132d2e5648d86c90dc107760ee800d076200e45ca4b9d861e2e44183440b88162efc2044b9b961616ca5ccc3450596170c05482bc972f03642bc4ac5921a2b125cac2770bc215e25c7cb4b1366196c39b4b8b921a2e264d68996970f37a41828de6849b2d3c190871a8497092c1268b60970b030c0628276895f12bc5b04b8396363d825bccb4f038e2cf25bbc55d06712dce42f8aa30e0515f62be899711ae13d25b8c6ad04f92dbe30586d696db02443d34b6b82662e3c09a48c983a223225b4c187142d2d9e5878adc96cb1a94457827888df11c45df846e96bf017c28f4b5d815211c244ccb5111322d6e5a880570aba102403184f896b3015409b4b5595d2) (ReplayFast.packedGroup 6 0x369e7788ef31a6a121423e824a9b4b02942354da38fde1d5a6d0c253103f066434947218ef229643b4881f0e41367e55486229b3b15ac6d94d9b857603c42d34cff8ad61dba34bcef11de6281c4be43e199fe2d5a1efc3e107be1c6a28cc6970a3136667418e9492fb260c4be4d9781561b7a6cac76f19990a867558d1b1da10a7e14f82a108d5364e295856693ab275468d4d3195d234c26c8c8b7195d363e65281f89b132d3c18c81bd16f5361e1bf84130819187e23a847106fe187a6c2cae915b90e566f883948117022c38f40fd88ea322c07e4d7f870a11aa63bcb5718ee119a6bec33311aa35ea1b7c38506dd35ee4f58ab2937f16fc2db85ae8c23322c1fa432d865a1842345c7fd170626fc34544478632097c2234d79916e2ba44f24c559ef2296c7bd48159da63b947648c5486530ca438d40c58ef6308202cc059018a20526bac85f11e11d763ae877717f935ce57f897e8c6318c413b47df95de1f7a5b5c4390956034c25144b181522daa198c33109621842369c0c706361b4a6b8c9a911aa26826b6c5b7052d35ae3638c408f0722dc54a8aff14310d661ac83930f0635a63448e769acf17046b2c5b70e8d358e4558b389ac32dac5a64c3596ae2bbc61a4d5f91ca18826aecc3d1715355e32a8d558e5a0c320f6c1ed04f922563f888949aa7097c39341b7969e196c54e81b6880710e42014d5186760c541874d4f916e24f2364c7ef0d9135365a987950e4d352e2ae8b5098bb10e462e4d4993d6219a6a3c2871879351612c82690e4d350e18c86049a8322bc510417b82f6112269fc0f1015d34f64c3897e8d931b2406044478696111a1e8c3d103f525ce35889729a77197c69cc9bd116e23ba69bcb5304a22b5a69aca0704f6320677884811de52afe4828c8093ab3a347418e95157d00264ea80089a670a244134b3f9de23bcc5038b3f0b2d1d5e35287569a6322dc49f4d2f830609da56cc15502b61da456c4d2d916a333a695c8b50c1534a64b4843480a31ab40284d278baa17342d942e59ba20b946e94be597ca1b7a692cc3d1a47273c4d04d2183061c8a68fc4390615347614483f4942328445274d0f851209f257ac9bd15e9180e5f386030cbe07e266cc47b04f532fe68782789013194437948079012201c522463187f618c23cbc7970a31319e48089cf187d27a619783190e4d160e2c189e885af319c65f8cd905ad2b462c18ad0959b336465f8acc8d17160c345478398ce1e0a3dfcc670f7d14b6633852c85b732fc16d4359997e33641ac4771997e33643b8467b997e336433d4665997e199235cccbf19b21ae21f1ccbf19b20f8a154ccbf055115ae66c856a88db336465f846c8f5733643d5400b99b2002c6d28dba89ef160c27b45198b06146268dcc671d81346666c8da29a2f33646d04d1598ce3b0a192c325046207fa689c2f5151534464de865f0de525ce4de89729a1f15c43bd8a449a1b182c37e4821903e2082685c9ad132d00b601d802c813b027409a4893807632421c9ccd918ce32fc746839284cb099444941b3916e06cc13c82eb032e22920d9c1af036628625b4c1871436303c5b44d09952e1e545414d0795521c6a682c47904f5340e5ab890d102d34064e48c7c8c9b09f4336864c8efb1df41ca4cff93fe186a67ccaa9150533de67b8b5701a631b267bc0d3019e032c17d8305105a17246724cf5952e2a1a679ca9513e62a0a678c5bb116e2882672c8d519c933be2a08b4e99db01fc0278bb299d7131c1d04ce593522b144cb89110b51338e0cf82c099c327cc5594cab916e32aa61bcb57121a30da088cdcb0221337e5ab89ff0dfd10c654e850885d311245ee843085cb0ba4172827a99bb17f43934cdb83862d424a1c901135a250a66ccd9704b23662576cdbd1b922bb266bc153026933565c18f70999f295c5104b8f947a21bc5c74ccd8efe198a665ca5716892e3625f847388e62e3423a426b8fca2d4c06981bd064209aa664cda90ad236c45d8465996a60d1406e8658998f0d140e58321018e17ec1894cc586862d4a661c4c900be32f2660c5cd0d2532f62ae83a708092ea62d382c0877732fc5a68ce715c20eea1ceccbf073a2ea2641cdb31b8a320a65dc9a919730bac4cb4c7b815231ea65bc84b1d3132d64de86b1127932ce46988d904f132c6053846a995f2a545104cad8fc21f8c13c42e187ea0b845634941927a30144a0439d873a0aa45708ce8995726a44a34ca98bf62d4a5b2c1d50f751f263e48b650b9d312e2fe8c4a994f20b43ac4bfd8f361c4a526ca4b17fa2932652c1871431283e0e881d90889191e5a9831916a6097c323497d890225f45074ca38716174c5904ca1872a376c6f846918d2209f264fc0b704f52fce04982b68df72fcc37d4c9d830e07e2634c25115ed0e56634839485af31a416b466398d2198a1cfcc69073d1ec663487b0868f31a41a3435998d20d621c9cc6907252fce5f986f699372b7c51e4c999366268264bc7690c15283e507827a992b0dec1b744bd897a054409f4c9396a60d0c1834c9181b601642bc49c796a617ec4e34a73899629cc6458bb283df07bc0f1827c96cf24645b3406980ce01a415b4c8f833e1432646c06700d611aa645c47500e611aa644c3190f75119e5ab890d08cd276e5a6805f13b5321e5ab89190df5321642e88529543)))) (q (q (ReplayFast.packedGroup 6 0x1efa72bc77914ae2f92343cccd0d0e2d9a6a5cd4b1c4139560b586149ca708bc5bd4deb980a37ac1754e518bf624345ab4e4f916e23ba726c8b711ed20265a7832b167912de1978321096e2022725c2dd051231d24bbcf571a323ba43e28c1712ed378674686891bc13926045827690232d5c40883f09c8f277c62943d996a60c644ef89c285fb0f6417e4e4590ba214a25bc6b11695129e25384b699b30cd466c4b5d88722d72323c4f109de2d4c2b3864696bb13045ae418993ca06244a343ef9df60fba54fca9f14a62882634cb53068631a240ac81507dd390e0c1817c9c8321642244c198192306225ccb53039612e271fc8791d3138f601e81fa9bf337e463a4a6394c6021c13b4e3b838e348271cc89b101e09e20efcaa90a8e288450c81df0311251635689449a2b2ba468a4e23969638647114e378bb223b25aec5cd16b938d613c889b1c671d9450c4b9396a6072c3238b931c1538c62dd8ae9177d38be6a58e20903f1734136881e904322bc59c475f8fb2208440047138ebe1c4a1f4c5bb15d216aa1d5c3ab07d1381e60b87d71c0d38b62b38c889c570d3c05484c11a7d38a601d85de9c03021c02c85de996317346584dff84be0c646fbcb7d1bfd37c6352893e9baf33f439c8cfa9b9b2d2c4de86510d6536365e785aa9adb0e9460c4d6585520faa642ceaf1a3118e621c863895ab2d4c0de8ad48b7b16f46b2477593ee1fb43af877517f91e263ec8c848c7317242d44551837a382a223c1bd088d14667af8f6d1f0a19142a883d905fa146431c8f811eae1e226b3ce7718b134564f68b42994f36a46d8876d1bad31663338b6b1d1a1e025b3cda90cf615a466642e1939e266a16fc2e105be2b1a568cf7914b63dea4bbced115a125d62708b668d232df42f08b4d18ce2d2a138c2710026329a102c975040a25dc1078690989304940a78c48989723440a78c58912b218c44a4a03824238023aeca030fc21d723d8cb5304be312a0eec011001e07721f2c7b107c90d1e1a383e48f6f1ec43db44f7868e1eda1ecc4f707b10eae27b83aa8f7f34543df4d579a2a3b5a68ccd151da90e461c88d1885df0bbc68c439f9bee0e7a68bcd8d1a2d34464d489e48c07180c5a54c4d92323132539c9cf14e533c66e68b52977309fc25a8bb896372c6c5ab484990922d4a4dfc9bf16ad12a62548b52998f355c5a5480990122d2a623cd6716ad0c961928b4e97a709a46634b5b9a222d2a59acaa919e12bc626589cf166a10223eec12116b51dc60928bd287e30fc45ab455384b22bc22a6c251188d0cb648787dc818b27c406242e98a9a0cb2061c2e91695021e0618086871f1fb44f8877b0aa50de6030837886ef01841bb41c9830e0e3a016c1c90059198e3b8866292db15c44b641c584d207125accb4d02862d6236dc7070db51d6e046875a82b333f467d8df102b124de12b8cfd19f6058c49b82cb1ad9389e36781329c4b2d2c4de86b30ca232b2711cb4b0b3e222c35682e89c430ccc46a8d7a9127028c09943af875e224a04bc0d70117025c04549c193822f5a644c1bd191106fe0df81bb04ed1ae635c866295a33bfc7728ad0983b307417a4e1f9d323aba449c1bf1125387612b8d871c19386e2fe8de69c3321a442c8516813b2d340a6809c87a30f3c1e84df59bea320a4a4c43311161ab44a44b758866222c5ba827c9c2f13d455f4e15800a169a359c6b31695384e54a88b7143138464d48e0f939e266a447c56d111d31a65a9831918d129365a686cb162a28c43728a43111629345278779117a182a706c5cd1abd382e5a9831904be0c3a704c9cf1ae12f965a6860b17ca1832703cc2b0d173da47ab859b0d1525b66598d6304f121d64de8a9910e925164b689448eff15ac3b647718ee215a43bf487590ea2bf2436c86d1695267e4d488d5133d19665a985fd0cb134964d68d248cb309a432c4e0587460dba5bac8bd0e7722d439d471783fe2dd438b4d1b81561b92179c2f31a2d2dae7568d1a8da317f45b541c5838a1b426facdf51bb52c6654c8875163118461c5861082a733f40a98cfa9c0723544f98ab29b4b13246d24e01824e2e22016c0d9005937fe1a583129bfb08cc03d4d3d95fe34f26fdc0c104f137e614782dc86db0db45a64df58d0e36f26f9ca9513d62a1a3edc7db0cc537c600287389bdf08040c38a18896312c45a64ded869e04ca424c88110910ca6118832896d712fc1d28b6a86fb01841be47db99fe1dfa062c7db018937ae0b586f282f705ec3794de58b7e12326f1cb511ade282433d4dbf9ab62d3c5a88d6f141236fa6f0ce950d79058e67e816319f534162398c8b1a09376635286149baf15a46ed4485935223544cb447d9de23bcc23e848516c1347e5ab85c91a3d0c265a9825f09da13ac1844dd5807a08026d3cdf5073d21ae5a78da710d634d26e7c82d07f925f67bc8a5b1ef512a63ec885d0e51121e243897c865b179c254832c9b9b2f8444086169b8f0bd430a8a868713172413b83fb0711362e6c58d169b872a146078a809b8316dc2da4da588823692568cc2b1df62e0c5ff8ad08613159c1844cb1888232c23eec6a70fb91af67558d1a86db0d3c1b6469b8d7a1a6a1b1c363111536fe1f5856a9b77098413182769b7301c4040846e9b5f26a44cb4dad808a010c4774dab87f626fa3eec7dd151d) (q (ReplayFast.packedGroup 6 0x22e42ae89ad0cea19742fc85fb17a2319c12b8a0f0e72294c2e685bb168a27bc4f88861079202e445c808d169626b433a865d17a217e439c8a53033a03b473d43c9927e1a942a6878f07920d243304861811a2d2c45c89ad0cea197405c8bd10bf21ce45298c3f033a03b473d4739811a2d2c32e85fb10c622043ca86608ceb237c1d389708cbb023405c88b9141e252c2e68a0512562d12314c6cb086622f458a89648abf30f44d044dd969626b4175892f09b915362c2897089bb193c26e44118ece182a185c6750c2901d6047807481e70edc5538e13174e061c0be888d01a201742bc89a90a3e19744f28e36811b03cc278808d017603441db855d097e0c2c1a4888104ae173446388e50bbe076402e802f08221882185c0f31172023418580b9140a17e421c829d067b10e455389a9140a17e42a685cd118e24ac2ef8ba7031209fc468811511fd0c2e07984f1011a02ec06885f9076e12ac1538445097e128a131c64b04f1045650c855f127d03ce04685f9017210e44a5408d817222e42ae80f306921214488890b121e1e3c0ce833d099626344e489d1061628145e8893b053a0e3c1d3833102160bac72e827f0bbe098c0468087137e218418d82f7069a0cec38f8089158e02ac13d866f0dbe0a3c05986290b760454665873890c322e449b430b890a02e448888610b9a0c2a430c0f3069217ec242890f067a067447f87ed13a2272445c88cc867b03cc242819d071e0bac46e82b2833b242c487878f12220d2445c8257069e0d0c1a88b9f067a1734460819d13922744330886510ae21845028bd1125636aa430c90b121e1e3c330885710ca02e448888b914a616ec28b89eb1689067648080b9122222e460c89010b9a095c6028911117228145e8892b168a067413f82eb152e21820cec5df014e0aec23782c701ea2d0413d893d000606744454c199cf60e9c2e68257017215744a58a530bca16dc563810b0816018446782bb183211ba6d5c5171689306607a85a683bb0cc41d3840b03ba36ac56349378f2a0e3c47f86610fde3062477c5c516c103a60748936919b1e5460c866086e326a446a899681e702e445c8485122203cc5028bd1053a0e9c24280f317a202ec278884f06e222041c7890f180a2334487890b0f1e198445c89c913a23062466cc3d13310e5e466806108150dc648088b9017224445028bd1053a157412b8e6d1cdd0a7655380f70ec60e5c27d40f7980a243c17585850ce503ce2428c05121e244405c88b901e6237c1d38aa711de194c17587631cf103ce24280f701e60acc487838f187903de45c80b9090a39ec488894b01da294a079c90f1216244405c80f3071e22043c785fb0cc227444e488b9183103ce2e6830a81db16dc2e682570aba042c7378e0d00ba03d407b80ed01e60dc414e8277111a066473443c98996042c1e44e7b9cf62a9c602890f12222634477865319761d8c73c4e7b91aa0aca73cca5311360e5a529c2570b9a123249dcaff0ed6203e54b8a188d771aec3708a431276222c5a2436394a629541b1469b871e2a9c55b840b071a23e44078e3917c21a6c445827d0ece287273ac9cf0996177c1418e39071a32c2739c5c519d539c6030805f0db139be085840b01e63832736c5cd09e2015c02e8e0d0bbe0fec07a80a708dd39ae2e6892a9cd30a041604e678b96067c15b4b058b962c12732c85b195a1c9a72ec0ed01e6176a60cc86510ae145c54b89eb187a2a2c5a28aad15e631f25d8cdb117620e524a4c5470cf10cc62a1833085a31a041688d1690c31d8c50c429d8bca17bc12b855d085e029c10682bb08ee0b1425d82cb0a7e0a7211cc23906b919c64408670909f075472e40b98172243424241a78bf6031c0d3441181da03cc208452f969a0504297474f813e0fd2258cb4d099212c21e4c5a107910f6e08586208793188407a861e8217015c20c840a8173042c05c8b4b135a243443188b9017613c45aa8ae914b2283c5a68893098a017c3678949026e19543a7830c817322e44278ae913e62a5c50c81870ec62d34262810b169617e41db855d04ae05f41e48b4d069e017c26283b70aba218405c8c60879314f444989ad11722afc5af87f907920f6a507cb4b10c62284663888a91272d3402f85cd06da02a429586ce90c32d340ec81d104ee1b3c449484f82162d2c43188a1198e2a5c56743dd83a209da1edc65b153a32cc47742a780ba2182109c4bf0945069e0ea834b0fa1042e1db85f9121a22e412b8ae9154e2db40d38a050176168c2788589098603440c3876b052612fc46384a30bbe042c0ec8c28834f2a9c57483b70bf224342ae8213141e2294655853d07ba23544f181a6842715341db85f9154e2ba44d4890d11721e5446a89f313c6219c5a2821307b630645a68d71109e08744e48a550a2e31f415343db91720f6c0c44e638fca216c3934e5799663522689ca9513d6344a377c6ef182a1baa610caff0eca3084358885d034210b415f4de590ba1c9a30dcb5713da186a6edcddb073d2fae2db8de49497293c5f58a4a948b2c544f58b4d110229344ab8cbf148a293c0b78e569cc326fc62f4e5f907e2a023afc1550ed21d7a39bcb4b0cae1cb439b4e5d8bc21f42703cb570fe22c3466f47c79eae3b7477487c71c0d396e0628c3d1b85300e6018cb487cf30ac1f34e599d5e) (ReplayFast.packedGroup 6 0xaec4df814588c2116c65e410f80b200bc087834906861e54330886510ae05144f582571c6206944e889c90a2e2d1445b414584ae25c46b8410f8aba042c12b89711c1a104c1bf85db1ae1033626585cd04ae18c4047c3fb014e366a02cc02f011a03345a68059034e3804043863103a2098404785ef169a132470081a700be0cc45af814505ce1fc45bf8bea811f07445a684c900be15743ca853d16be0f7430288ff0cc21fc44318bbf021e023c1468b2907e9051620b8b4d0992017c5638145064e0d040c7874f1ac1033644080cd0bf624ec47f87ed187a03340ee85fb0bf20a9406681dd0bf60dba152c2a5132d0dbe4e489d1110224ec485878f0cc2219442b851711fe1fb4175864b152e27ac4668d49127223443da88b5125a2ab413e82ed18fa1b0441486da83bb220406685fb11fe17e449d87ed187a0aca066c257005e157426e80cd09de13c41c7836f131a3454251884f06760d340ee805d0bbe0a0c61e44a3927630f21b7c02f019a13bc27883cb06de00bc1c7855d121e242c60282eb0f1e2a5c1cb436f932e26a2161c5a701d90a964e489d111021e5454b893717f60a92066c02f04ae1374066838f1c622a5c3ca89711a2a2efc4a5836f087e11040ec85cd0aba1f441a188910332060414082c30142118459d436f927630f44cb82a5939227444d588810cc2215c28b893b071e27ac6a48937155a22bc4988c7d04f22c1c152864b105213f2066c38f1c62157454b8795139227442658881011a10e425589910da2128c1b7893b0cc20334068886510ae076428b89eb126e188c3da88af030e09e4391864b05da063427e8d1d0cdd13762ba82b309ba13bc278838f124e24ec61e44dd8aea0acc1c784dd034e24ec61e44dd8aea0acc12b897109ba266a4b8c90d088515d601784bf087212ac15386d1094615d406685df129513764f588db11ba13721e5c4bf08720f2a198c5e5066124fe3b189f114310b7e209841905bd1006200827c9277220449d402f805e2d2c46a813a911b064c13d402f911a00bc55388b71352133c44d488d805e24345ab469b86de31fc44640ff98be08a2017c02f0bf22f4407f84848847169c21182ca85cf23fc1a482e6867b0704413822c805f00bc14e848481ff22dc4868e7a81e724041e3402f954e26a445b84cf127e03cc25f843909de13c406884a3005e021c0ec85df192203fc412402f81e60a7445b8257005e2d34079829d067a26446b8433d871e281455389a9116e133c2ae898511ea268434d805d1ce900be27784f101a212fc2ae88c7067a07642ef834900ba00bc706837f080924fe5ab890d113503ce55389a9116e133c49f808d08720dbc25f88b7053a231c4a5825703b22ba44f680f2927f2d5c486889b96ae22dc3178ad316aa27b45168c4b09e90a7655389a9116e133c486890f11360a7249dc7ef11fd24e63b38a590c45249e0ea87d18bc20d0c3e846bb86a239ca329c33b136d0e5e1cb86530836393226ecb4d11020e3c13c8be10d8a2a3c49c86ba85c7228426e84fc853b244445b829c85bf0b8c16f482186fe103a1e9c0f703110f3e4f78820821f0f3c1e9810e8e8333f43a08cfa924b3854160413b937a04ea47ec1871119235e1c68c6091a324944938b4490c32bfc43044fd9116287c69684fc91732d5c4868b4d15d20fc437b86eb0baa0964054834f021602ba433cb570fca119a430caa7142d209625f805f01520d3c367813e902f30f46a4473d8ba233aa39cc61b15a6349c12c82ba8de72d5c3f28aef0ddd068e36a81a306c51ade2d382bb0156028413d88e506920d0c3a88d011ce101d62d3807504f516ce2e986f2811b02345ab86b70ff21fdc45c8b550b6602344868b568b6716cc5128e568de70e2c64746b7811a2d5c4868ad28ceb218c429415d8b4e0574165467383aa17fc29e423d847a09ea258c349068612c232ec0570811184e5ab8107102d176654b89f31431167e26584c5133515365ab89051735133e46b86728963218c3a843dd86920b9e1738220879b0e3439e42cf859e2b1a1e5c0d10956128a1e3c9cf0d6d0b9e04f8d6083b307641ee42e385ce0b8c13d408d811a10e4488848481db064c16140b984c2232a046c08d169a22e405c85f901da237c1d38aa7135219d45a58087077a0a1c07b899681db02345a680ed0aba017c20583cc84730b445558d8a81db02345a6805f1172157455389a904722d2c26786350cb61ab4352840b11da226c07685d8847302340d2cb4d00be0d3c258418f85be08e456340bb91fa2d8a05cc08d169a22e405c84f101760ef44d48675010e2d2a05dc08d169a02e40c781a5078e157402f80bb1172102c1e5854d04ae0d3c737454d9c0213c41c78863140a14dc3098863152e27044d6890f05d630f43278867061a1bcc557859f0a99184e6858c3d05061fbc13b8b971a9915364978b44878f02345a680bb09e2017c2ae8825078e102a0c5c655061a062c309437191c2167c3568be6834b063c0468b4d01722d2c02c80870bbd063e05c8a0511722a9c076818f017213c405d808d169a017c5c2836c831f2d2c43189bd0cb623b42c3854d034a063c3b1836104f906763ca853d03aa2f5205cc0b912950236046819d12220dc21e4c8630f2a342c42987ed1879067621c808c81db1d9c52c8a1c811b02345a588630172))) (q (ReplayFast.packedGroup 6 0x12e65a985ff0971143e5a78a9d0cb6143a1bbc755111e0dda15cc32f1a6d01ce0408073057106e6163822f037123364ab89590dad1b0e5a6860b04fa1b0c36b48b983822d3a450c3b7114122a602b82248c772d441a5863a91431574630489b969a131402f835a91232f74479403f904e09ec01f8224911b236417a88ea90cb240470448578ae608a402b888c808f08a40238338909f19845f886168d371a6c5424829974a088a410c56100be1ae4639481793e63422302cae90c0920463ca89e6901f005c00883fb0b9a11aa2edc4cb0bb62e0420648058baa2c3c2d447d1969626cc520446d88da0e52216c0ab085a200440282ba8f6b3bf45ff40b7832608a405b82c08a5f1f9459b40ed858e03b2056c34f0a5d018e03180ac8f2701542044751883a0b2a3a7ce3d04f5089e5a8882704f60654113433d83260cf201ecaa900791ce61178738890724342414749896a316a39cc19304511c5e17a8de48e2b2bac48c8b2e8dcf2d440e0855d08991b862fc8c6c8db70cac2d38075030a0a52369c517154a0f6a1cbc90d072e2d5a368c18305be0a6235fc333066e101435ccbc3080d1ade45b8513952a144a259c4b30d37304c541407f837a2d42036c07900da11c2037c07f00de11c2341cc3d1971162e5a983210b1519fe58b8c2881ff2d440de80fe84731e945a88d6f1aee08e2337cdb115da372c499414791aa051a325cb4b0d6226b4224463185a633d230dc4bf0716322a309c8df19e511b61ce87a51aee362c6d9846d1bea0a72194c329169d18165ab890d0dd517de54b8a828bdb2d3426280dd13b500f65a78233007a37ba2cfc1570cae34322c3cdbd0d71028e5a680a31bd915d638b8b4e8ad72d2c4de85868a631afc37044dd880e2f1c20644cf921e22a2120cb57096a1baa11ecd811b062d44120823c826702ac38a81328987064c34944b196ae1fc459244ab96ae246430c44a390fa2d8a22ccb571616321a226c23300ae15ca215c86915ca23c2210c5ed0bee2d82209cb530636094437343dd9b5236f42b48d9487b726ac5eb429d873a1e946bb8d8b07d615ac6538da90cf615a43be41db83b61b4a07bc02f074e1a0c07b8531053903de01783a7076e237c562868316ae243c48889a9116e2a9c07b84cf0ec639e21e5c8e5033a0f6a1e4c58519310e6e0cf867e817723ec05d439792222434529436f80ee0d062158420866336e415e432787fe25b2173c9011a45023e2268c6e811b1024077840480b30e34202402f8aba00bc02c8b57011a023c5a689ad121a167c5af841313da22e2171c8b51995023e046805916ae00bc2ae890d188a042c0ce82e315a6023c12c88e50f2a12c2171cb57121a22043f88da310221e4c33a42a78c162f9a046c08d034a2d2a0a2c4f50dd5023e2d3827b01421ce2046c08d140a01645ab8ae9005e157448686eb0fee1fe45ab890d154e26a444d85850f260e5a046c05916ae00bc2ae808f011a243430d810b028a0dfc2d38739014209ec472834906860a9a0a2c059011a00bc2ae808f16ae243456987f70ff2042c3178b011612349c30d87950c26205c2658145156d0a9e5ab890d15a61fe43fb862f16022c243ca8613102e1d444e48aad18f90516556819d0d6d0236017805916962d5c04682a7118e27b45538145098610dc47e4145954e1a6a047c2591a0501662ae8145169a017c26482e300b22d2c04785fb10c61e545ea42e384ae17341a780a917da239434f8134828b01645a58863011e17ec6638257114200bc0a2855d02161e540c7866104fa0d240028e0c83bb029c733419d882620820c7ca9713d624e20a2cb4b10c61e545ea408f8aba07745a6805f09920b9c01780591696077443182a5011e13c42778b4d0992017c3ca853717aa2d7c5be841513b60514171408f8aba00bc02c8b4b03ba2d3402f84c9054a26b44318795152e25240ce808f03162f542a18e31177e27ac1a584fd0b6e39cc14486ad02162d7c6c38ac704f62f9c18a8749031d0b9e12b85cd069e02a42d08bed0d3e04d2171c4c90aba1e540478bd516be26fc1a58df7082e39cc61341dd85c6173402c88a1169607742788a0504ae218c663802f0aba2a5c085893909fa09f4735800507f6169c02e814505750b8e0ee805905ce28141c788811696218c6638795152e214c17187ef07910b9e0ee8a0500b22d2c4318cc7087222847358a9709f90a964868d14851b14b43e041dd80b22d2c12b8863198e2a5c71888a113d613f2087c2570575033655289c0816b1a945f3408f84b2354a02cc08f0bf2016412b802f0aba042c05a83491c1a104c1bf85db0566235205ac55d005e042c0478bd10bf617bc2fc8059034a173412b808d11fe07744e780b500ba03340e88199106623040c083f5021e09ea05ac4cb0aba042c2e682570662102c55b8d87082e10542118e0d05762144050814508b216dc1fa8a5309221f9405a829483bb0acc46a410f86fe176a047c02f021e13c427783cb00b2095c2ae810b011e0d24706841306fe176c15988d4811f1574017810b00b2043c27784f1124e28140d28257066223fc14684cb139e023c13f805d03ba361c574858909ea169c3f288af0736203a146c10f09de13c401783cb05662352047c4cb09e2173412b808f0bbd07762ae810b0b9a095c2058417082a104c70685a710a2) (q (ReplayFast.packedGroup 6 0x14c442387148eab266460489968dd714c43f28b5709e213bc34846e393662e4a298c5311696034c06780cb0dc6031c375871591aa2a5434d46eb969a273c3cd879d18862ed2371c5df140a1162351cb4d117a1d52298c85d140a0c0417d82f70dd61c543ae86e30996273c5a680c701b203542ef858f0a6206843c44531931230245508c3d0d462674298817b12c2257447c46e38dc60fda47cc88b14911e265a88c4f19822e5472d475d85f60bdc27684eb16fa2d343c48b51142a118a38ac6e30f3a1e6c48b8c0a818b1e6c06246e39422240406e8b4d13161b8c602814f13e11b8e722870516a21cb43958c05139e125438a86e3050e1d742b3860b017a223c47c8b748dc709e4371855e94232174069864a80e72d445c08073104d1b8e3718bd6931703745a68c050f3627c2442c98b1699030e06980c280132c444428aaf001122fe57f8d2d192e188a38ac0e706020bec17b8c5b169a03545be87150a6a281446f8b5101260a1c0158b57105a313c5408a890f3a245c5e38b15172a0bd445f8a1116711bae3758b56989f0ccc6274c5b893e319a231c82d00ce399a163c2c708c50a76504829c98af02542b348f1874a23c2625c333086115fe2ea857e98772334160458f81aa0c0417b858f06660cdc19c809316fa309c05e84048ceb1e5433a4c2781ce00ac13b46ab8d56030a610c6ab04f9014e5a6805319ad2e9e54e8ba6983326cc6058c091331303e5ab830505f633dc2e48b4b17b216a2605c8d5166525be48f896e816324647074099816202645c048a996a208cc4544c058d46246a384c65b0e112d6e1008b5a97ff05cc1864beb92022faa5fdcc4507952fce46c8bf18ca230e24bfcb5713fe25fa2edc3850bb52fae5a589ad139e23544d04bdd90fa214a5ebc8dd05d9155e272855697ab195c32f827d1a6637ba126c3330815057e5a7832b0bea057c126480391aa33ca28cc8030a312c6646f8b18978f066466043dd9b7e0f725d6c90d15a52e4e2c2899893cb296c657497b93ca251c4bd827c8c4b17f45a9885d195a3372290cb530bf62e4a1d8c5c90a4107360e683b1013507865a7831903ed00d60f088ed006a18924dbca01136d2e9e46a8b9688db2d5c2ea82690e8d00e6067803908d92e065a88229170208aa499cb530f2a2e5c46d88dd12652e6e12b8294972f1e5434d4b6d972e19a45b688dd0d352e5e50088db15112db63348571150d2cee5a686cb139e22043724a0b9416343c11e4ab984be2ae259bc921124612d433487d2965f17cc7394b2991b6237463b4b2585a61e545a88cc5091d1bae4f986ea90132d3c0e088088aaf151c1d385568dd72bac3754b1989920e2c6394b0f94563da2583c9a91c9d2b9e66d833308990e061c0827a95b703dc4a48b4e954b06845bb4a8f961e2a3a551cb571b1a16ba547c90513e6361214bc2fb05e20a5a542c9bd0cb62a9c7264a7d969a1734054834f01e204d4037827a8ec30c643b04a53937a2be455188690e05221e3f2885d110d291607b8b4e943312fc30f4891912223d2477c4b516ad00960fd80250ae51a3e2df88ee8c33173430f44d996ae136430c4607969626b435282a681a309b413783bc805f31b41db890d116e2ba42c485a5140a00bc48684f109de034457485a50b461b84109868f0122181c13b875b16a100be5a78861154e28645b6818705260c6c5a9802f16a128b60f48a4487230e446c082ef163e356c6ac8bad1b051f565a88b4f046e1f521bacb4b008a0dd250bc7e1184100fe01f8b4e88532f24214485790ae2d420c5c18b169d283e0de8dfe93e32404692467f8fe2315a236c0110cfd023e091808e87c70f8c236459f82aa167a0c8c191169d12de4d484b68617303c185475f82ce1d7a4e2c9011c1124ee49d8b4a8573218c15c488d82422232226c44d16a102b60568b4c8e731ce45a84613876e184a215c9c5085516ce2b085b293df398c5a946718ce22d324f3cde516a525261d3894893b7094c72145bd8b7a2d5a31cc63916ad191e5e886468f1322043c446918ace1a424dbc9031ac51bae5ab86ff18161baa427c84f16a521de56d8b5684e7110413980cb011104ce1a4813280b3132c02c484d97aa2d4a3adc3b91099033643b80cc84ab09543ad490795ce2c62364c9070d9126be4838d6a84e3003c138498d824a312a4bfcc3b16ad1c7e00e801904791826011801f047910a63ce82f50f360bac21444978692220415b428b8c120edc5a8849d092e127c46f828b0c122d4424e849f11be27fc38f83b711be24344a8471f96a6324c53e81bd135d0a2e5ab85cd0b5216bc54a80e70b760a2c34d879b0f3a0e944ac428b96a6324c0fe8b17014e0a2c38f4959952a27ac4d4895892db2a544f58b4b1366256617588b71b2229640c448a7914e1f444bf495193fe33cc6bd8ae90f3a36445128a271892304249dc72f1c81180e55689508893112419786028c130ee41d98608926f17542e68c368d3b103c02484048a631a7429841f783ee2d3a44fc9ed15d6227a04ac09517e524ce7328b5292632b9464d46118c220e2c207492795e62be45b148ff86662a1a47ec405067202f4049856691e702f4049827686e30dc45a548f187ea223a468ca4304f905160a28b56919b08a40238c9e911f10345c0840e89fb2a5c27e46ef8dde2d5a3aac60b1199) (ReplayFast.packedGroup 6 0x1c420dac58f0dd20bec5ab84391016306c2dd80c305ee143c502807901be038441680d316960c043ae87110e5a1cac305888b0a1206d45fc458f85f61ba45ab816502ce10e44058c1b0b76055c2c7480b8dd217345ab40c38dd22d5c2e680d3169601e42878a0501be1ba45ab80e1105a293c52c8a570c1630340d082f705f603742ef8497018602ac38682b70ef6202c36281731085030e17d80d31696296452b860b01ba125c372883901860c34356881a90872d2c305830d187a397a40dc1731115202e51887cb9116292a24ac737111501e637482fb16ae02c43e584390baa306c2dd80d31696038428780df0bbe0c0417884951036220442180ab10161b14078846b08e219d405e8567050e020c61e8b5100f21c543ce8958908722040698b4b01ba28c424a849f01c21ba45ab850f01be20b4502830105ee1b6452180611116292c19988fc90371ba417d8b570f9610e42ea8c1b0b76038428780df0bbe034c40287cb092a127c28782fb0baa281417b8b5107962ad203ccb4f16f6209c0408079114e0a6a402c8d50e2a1e6c3ce896c8f972354159473591aa35ea26dca9709b50d8e13a873506c5068e0d18b4c8f1312fc2b38d93017a0284478471181ba02c417d84970dae024c0558d928e0313fc282833900c2125a37fc82717011ba64868d708dab2ba46c84497969a1b5436b80ab092d1aae2958c568d4724444d6899a8d43237c1d38dc287630ec45ab469193da22cc1b08ccf030e2e42338c2fb178e2df2287c50f11aa0aca2fac85517b9163e4f5888b04fa22cc657450f860a034c5a582fb11aa26b44b889a088cb17542e686fe87d3064c1178b8085930b2416042b5921e1d5a14bc40316ad03ce44f872b07d102c615a80f3060a0bec17b80b11696033c06980c7169a0a5c4e7899511ba236c5a8854d1c2e1a8459185cd0332119415b429781e60c1417d8919088508b602b8233045902c62878b4d139e0ad45a88297033e02c418082fb05ee174c2b082b7057e041c0558071119a01840028b6e8a1f03742fa446d85ea27ac54b876b1a122a1c3e98a1f187a28a46568aa0852f26b4480850f052e055c2c780d301ba210c55f846c8b1f1a94079830505f6319c6858b4d11b6237461e80d91c2e0a1c350450f852e17d40ab80b101a603740bd8b4d10721cb46128be488db034c06e829702ae03cc4218701060a0bec201429793d602c4079830506020bdc2198901135a34a42e785bb15fe2ba404886ad08da0a5c13e89171c29128e5b48b4514422aa40fb43e990ba1aaa15ac0f3060a0bec28782b507d2031c06c8b4b09462a3c5a8838f0c7e2d3a1c3c38718e50fa6480850f01620c0417b8b4d11021b2c4e78671148601842198b1512ca22f4348881b03420ce46a542b5816203cc18282fb01a6037415a8b4b0e2238c44b442b581ba2d3417d830501e6242448285a9100a0ad41f489031102034c5a586c901620c0417b82f50b1e0c1407982fb120a18e22c7c6a300c22ddc4f58903169a22045a586c90eba272c51689570e0e397c2c78cbe8d4727ac4818be50d461ba46968a570ef6293c13c8a6111d5041e0838b508eef21a44e0469596962d3434a827c8e131c245a7471397822a92348cb4d0d9622043484711969a182c59d46e993d6307a34ac9b314811a4659d89cf035223422c7c30d02d22212287c7ed0fde30f428780d301ba2fac5a6450f92021fb44ca84a3139e31c2284ca5913d62922251c9ad0d9230f43aa43c780be0b865a8819b020f158419c40b181622d2c06980c7169a24041e340b18162034c06e8b4d17d502c6287871313d62464058850f13d62d44389830105ee017c0838b5101e60bec2d58b7d171623743484107969e2a5c3ca850910c61d9c38883330f960892058cb4d05c2273c0048c7901622eec08388db0b1e30f44b786e909462a3434a47138e262d346338b5701e60c1417d840285c32d343ce82e08e2703645a880f3060a0bec0c78b4f0c7f1a842d5c1991189143e31f80f3060a0c0417d85f50a1e03841db853d13d62d4452c85ab0a8e143c5a88a9513b638b434888d90ca234e22d5cb5713b6111459a85aa8d23000470b463f8aba2d422c7c7770e2514c611b87cb169d116603b88cd053103ce2988a0506020bec17b82f10d222d5c07980dd12321e2447c845912fe30f442385bb0eaa132431f858f0a6a22624e5cb4d110229324ceca050a4633e21c0c3f50ac219741c040f3969a1a445ab8919139e26744d680f2933b268446d88dd09ea340a348c0f3133a319c5a680d901aa177c710899d01e626b43aa8c67169a237c5a8805f07ee132c17d8405017a1a441438093187a1b24660498981260ce2479c8f3189d128e0588c4d131213d44d38adf0946214a00fc023003e2d3c0c288271b1117d646a8c188167008c00f8b4f0bea06144138b5b01221ab4059888b1669267606e8b4d10c9210e5a6872d02aa210c41e8bff17c9245e60f81a1122d246e41f8698922f22f452b8a4f0666011a363c5650741141e17a871485c3273c42288470f362ed448b86c71236141c170498b946a1a52079cb4b01a6031c5a680f293132a4c43489b515ca1c0a4b0ce8d05ba1ef24aece8d05ba387a47ccb570fee11623c4cb570ff212aa398cb4d0e62272c372475d80c20ccc19c46eb94422fa450e45318dd6))))) (q (q (q (ReplayFast.packedGroup 6 0x2d2c05f89c913a2386207ec2c9187503ee5a58b4f0e12104401840e58126030a071c0e30b26175431740e381620bec07182a518f62c8404980eb16f9038e63680e3107a0394486843915a503960698b4b01c620fc3098839000a132c058846b191611d40558ae9169a1a74202840f00c203e436f827b0e5a1b7414784871a562502071ca95169a28140698ae91a5a02fe5a589bd116e228c39b899304f902665ab808109da13a2015c02b0ac22d42015cb510ba60c1417d80b10056020467b8b4b07160014265830105ee026424f80dd09361a742078b4d191606545394099860a0bec015808119ee2d2c072802b016233dc5a5838b06020bec00282f7060a038c05f830505f602c4015808119ee2d2c1c5800509960c0417b843f09d6067c04c85b2817f02042658c6b07160e6c671819f0b660284466809901f602fc44740e583222d32071c30505f602c40408cf716960014265830105ee03ac0738c8b092e11d204ccc8b032a011c07e4081802e00445ab84eb07f900ae0588cf707160014265830105f60bdc1828b510ac20f1c04c8b510ac20e2c00284cb05f60bdc0158b51000a132c17d801303360b842738e3b05ee0c041e38cf7000a2d445a682fb05c223245a58b4903362d3c5a885611696132c46a8795112a020431e80c2805700ac13b8067054a0e6a04ccb570b923234274800f033613b41388b810a1a2efc31c8c0f0132296c089810901c6237c072840f07e603ec28d44e9899609dc015c02b09d118f61d3819c85c30bdc18083c719ee001446a8b5105c2015c5a6856116960e2c40b8b4f0c7a2e2c265849f0936103c2e98a72878f2d441e38b7c8a5f27b429740b989da02e23dcc7b91d1a3a623eec6c9064d1dee13b83fb1afd16c626480a9070a203a07ac37b192a03d42d843eb873a0faa3afc85d0d622bfc3af41418282027c09f477996a2067c598475d9166295c375471184d21ca2380c90117791bd66bb8d8a816b2d2c4d680b48dd323743ee44038bf2100a13ac021004609d2362c9110872265a360c26915a91aee2f886ba89232d8452d84908d5702442eb46a39696182c37a467596ae17e441d84028b1f29246098a468a1f2d4c440872881032d3c54e808083c71da40f18831105e28d450f45059b92377a0f5cc0b1812051a0dbc3d51ced064658c8b8a81032d2c4d9865b036e06440f5407180e2020423844e980521012273c4e909ce0ef401483668a032ba44f1449787162d44447856101f21a7413d819596a2008c31e8195169e225461d42278c76089a24ac40d080e0ccc3504463899e38d2217c2f5196633ca1b1c7cf14150b064918adc800b00144868d7084eb12fc47840f381e62d2a002c0051696034c46a82b2800b001413a8b57060a2c8c27884ef0ace051a15bc9ad053b1ac437e427596ae10e448889ad133500165ab800508721a8a115cb4f140e320434b882700822dec38d81871b3d06d64f58d91144e23546bd400596ae0c1417d822b000a09d4513814701a603745a681b484eb16ec4f58d90845717342d741b593d626f448d88a3092904a66848c070ce9043605882f70d5503864878da28187011c5d440799ade2d445a78d5b0539001e5a884c900be10144c48c26800b06d42878079000e295c094810d000a1ba45ab830105f60bdc115850f00f2001c52b810d05ee0c0428786e916ae01e4061800701c2220452b8a05179e292452781a10ef6313c3ae86d90d8a30f415940e19102295c502827511022d5c182830105f60bdc1998c4f0eba0ce436c80290d8a038450285af0b760acc5308d2c84eb293c52884ff09da13ac3bd833916fa018436c86c5092d08ae16085cd056e028446641b5969a031c06e8b4b028d068e26486be82570acc4d688dd05d6266a094ca05066613fc527410d940a06842828a4881c30acc6a383fa800f1ba45ab85cd05ee0bec05886e916ae001c0da80e110fa093c1b1842f0186143c502830105e2043406380d901aa04ac094812d1696177c06f885901e211ac2388b510456313c05e84db16fa2d3c0418237104e1d140368081103a0a6a086c2f705f61ba45ab8007036a038443e824f06c610bc13a8a5900f2143c502830103461b9436086c511160434380866d02ee1d744038cbf0e8a236c72f442f8b9a0adc63d8d1a836b001c03c86e916ae143c18082fb05ee118c199875d067200a421782f70602001c3748b5700f2118c3ae8c4f11021b6436282fb036a030c2878a050a02182c3ba84968a032d2c67b8a490ef630f4159442f885e17342ef82b7119e211438a4497987a0aca231cb510a1e281418082fb05ee293c5288cf709fe140427684eb16960ce45be80290e02118c3bc860a81c3143c37480c3000e038452c8b57021a1cd20dac5cd092d043618082fb05ee14a427884ef067217845be806100522d2c2ef860b147210ba070caaf01c1001e3748b570b9a01e428785050342303419980b105ee1ba45ab8b2f155e2814524809301860c1418082fb000e030c0a340079696033c06380cb0bc20fec61380bd0b5e06d413a800710fa0d8c37281a301560184237846b044a102c08b84bb021a16e45b041b5955e038646a889d1331037e4888c3e818701e43748b570a1e0c0417b80e101be034c4168b4b01860ccc25f880b0b1e06d40d080930a12309c30588fd00c2) (q (ReplayFast.packedGroup 6 0x40c057cb57087213ec2dc8257052e26fc08b828b0b9a02a426082571a9606740898e73057a02bc16f8792822f13ec2dd8a05135a201435b8a95116e148c29b865f1b1d044e098833f06a60436563840a82133a6456141039e0e2d5c2508493093a179c2f88257015217345a8834f058e2fb402f82bb027e1a7c2aa82cb10ca040c5ae410196ae2d4c197810102122d5c13485cd015204b406c80d516a22f1c3bd41098b1a2d42080cb570cb2319a077c0ef04f503ee07d8c6716ae173405484c90b62095c46a8bd916a20d3c5e38d9b170a03ba07ecca316fd03ee5ab86f10dda1adc1d284c5019202a45a8834f00be3874077c14300aa04fa042cb51010a356c4318b531ab206f411c8a3309a503ae20f875081cf12fc1b240e585d62682071cab916a503160de8310816f2d4c2ff8bf6810b0b441548ce7073a334404280c9163e2d446b782f31aee218c2698d8b16a6074c0e78d810826082424c849d04aa09dc1c28c6081671ecc3d18a82812b22841db84c500be03bc28f4085810a0bca043c3850165021616882a919ce0e74668886316a6031c264808716ae1bc458f8b511ade0d3c02f8d771b16360c3d987a3016e038c16882a919ce2d4402f839d19a2218c5a980c7065e02545d58b7701ca0c4404280c481cb2d440ea889881c723544cc857715061c743748322818b09741de40b7873a3344154814119cd02ce1da8404810f2c7c0438d8b1ade35da043c2d1073a33441548ce7065e36046c18b5105e6218c05987b30f462d4c04380c704be0c441038b17041213241c2869b11be1012059c86319520256168839d19a20aa4673886316a6031c0198b50812719bc6d3407383de188a032ca95115a15ba01fca5d0af234ec5a5402b897e0f2a013c5af17a21232002c00516a2001c17d83051c622b6c4f58a950e2a018c696883f01a6037405f8b4c800b27ac5a88027000e0014265830105f60bc418289b3152a23547188e4f1a5a384c45b8d91130e04ec4c9865f030e22444458b4f031208040f0828917aa263c117834106fe018c293888e804f001c00284cb06020bec17882f7060a2d2c013802b16ae2efc2dd8065169e2d4446a8949152a22dc4d4873f1b5a23d44c2818716a207dc08e8b4f040208bc11888b70aba01ac2dd85b7084a27ac25185271116223c144837f007d019601380f716a100ae5a580d318d9009e5a580d300c5001e5a8800680233bc47798a071a6a2d04001822a800f009c5ab8a05000e13bc27885670bc22d2c60588d5152a2df45a68005139227444d981091406242c4978d1312762ab449340078022281454a806301a603745a58b4d1366001c3ae885d0ebe258c34a40078022018c003802b169e0c1417b802716ae01ac50282e900c603745a680d316960e9417d82f1000a2ad44c787151b4610a417a81b5156200042dd86d10acd01362528c5f07bd001e46a8a9500560044502830105f60bc400282f715120ccc10e8007169a013445b806301a62d2c4de8891130e080c24f898f14a61c546d18e23107e10a46c8862301662ac42dd818706dd018e242890f1216141a026ca05152a2a2400880c5009a034c38a879d197501365a589bd16960bdc180800710ba2d3439b89631ae5001e19980d901aa23cc003402b81ee2e9a014cb4b0cb6218c09d856b196500460088b4f01ee2e9a008c02716ae004421c89110909004618082f707d2009c5ab80b10b9a001426582fb00ce004413d861906fe03e401480e7111d00a6058802716ae173400284cb05ee0bec033830107d2004413d837f19620c142d78619022e11e40358029140a2ad2014c4e9012616e407f401186020bdc00888a90dce0ccc6f940118162009c5ab85cd060a0bdc035800509960c0417d82f1005600540088017070a03ac07380290ef6322c2d781170f2a223c5a780f907d209ec413807319da013438d82a306ba0474080402b9ade0e440138b5700ca339c15482391b6e2bb400587ad00c639dc3db80b10b9a36f47dc802b1eae001476e830105ee0c143ca8b4f1b7e0fa4641839f10961ee405b8287012613c404a8b811f160284413879d12ba32043df87c11d9234647748eff07821a2c6158f07087226444958958816f159c3ce879b11aa32ea031c0b700c61e6c3ce88d5197502de3ca8b4e80d715947394067814201c415e4065816216c4338406386020bdc1f480b1004e2d5c2e6800509960434050878911e2024c1bf86fe804f009c717404787d22d42014c38501d611ca013c2a5000a009c06a8b4d01962d2c035806700ca0a0c26580b106020bec17882f716a202dc0148019003a011c454805710ae2d3c0318863080e0e3454b89b313f61a443c780fa8053132c0718593005207c2071c4cb1a7e175431740b7816e2d42061c85910d22d8a014c0a10b26168c198402781c60dfc05e838d01ca009c07180bd06fe039418082fb05e20bdc1438093005203f40894029940a0a1c049800f02262bac0c880c2804f281418082f105ee159c13b85e1004e00a45a589fb11aa26cc19c85771772068417a855917fa267464e410996fa04245a640fd86020bec17b81210e9203f20c8cb0d0c6629ec2ef8921085d044e0418093140a011c22c85bb0afe16247038c2281cb0c0417d82f70ff21fdc3f88cb31772039413b4109916e288469680050bc2) (ReplayFast.packedGroup 6 0x208209ec9b30692018424586fd0e0a2d340a480c7027914e66f480051bcd14de2ea85a10c4114be431864f0df911664f6845886b7243456e401786b6005a28dcdbd0ad21f6a28ccc851582104a283c569176114162b48ca089f336a425144f59bc2359a276c79b150501ee119805700f50a7642e829c89d709e417a8c6e857b0fd415e8ac6860f2d4c2fe830689d33a0c33344e7877e3dc428c44e3922224342d444dd81ee1d6c5a7425d955e2c4a045c0d504ba022a26ac9bd1a61134e5a781c10a8e220a268c4bd080d133620984bd9d1a3a52258cb4d098a2d6216cc03904ed0af605085c305b20af224cc9151be1117e1bf84dc88770edc2ae8672886f173421c84708863231c13b4271882a12ec2074217833a09ea0ecc2eb0b9d0196258825900ca10dc21d8b53162e12641834065842e2d3c0ec843916ae10f41f084b1087610dc21883b704e209fc648875b075e13d45a5865f137a0192218c43916ae10f425887f70ff232cc4a8427184ee349c6d04217887212c45ab89ff0fee1fe407b827083b310e41a784b104b22d5c1f089ff087610dc02f84c903b206fc5a784bd099a23944ff821708be10141998430842f1a4c5f682170d3d13364128da108be101462544bd91be2042258c439087a2b4a1cec39d1a2e35bc1f5430796a603741a583068097012c5a844a5969a13145a68b5111362262251c77f0ad2328224fcb1f060a0ed46ac8ce719a20cac0624497969a339c5708664891b362c55582a888ff27244d289a0879f33fc55583ce809f0dfc0274479969a0d3c5954475837a31a222ccae9121a2d0a217c82708f211fc62f40af96a20d2c05744278b920e2c6d24423800a0c4a1b5c36b084e169a20fcda700f90dae3a88422849f0fac67f424980be0daa123c8b7135223d2122c249048e091412785150a5d0aa61548d171ade35920e2c3c71b3a07146ac431f916e2bfc601897281271eac049409b80160f7c3d68aed063d00fe04d803e85b70c1416d44139d623462208ceb11aad101e75887be880721e43dc43f390f23a6a1f4c84b0f710e7e6ee839e87230e446da42ef85de36d21efc2ef1b6d002e177800a87bb2b343b643cf959a1dba1e3cacd1b650e761ce8680876b0e743d242a985521a02024c6cf00910b460ab84870e75062e0c58b4a8497173416841d1899a092a0c0c1d10301071e48687de822f045c5a84113838e044a062c0c516a50e862018b5687371b045a943958aca1aea1b7c60516ad037e21c80de86db27fc5a1436595f62dca01cc3a900710d765d68b56811f1fcc047430186022d5a0f7c1ef16a50d5637d8b56804f2d5c2e6826f0882009a098c915026104be1a480ab025e1b7a1a9c02716ad094e12985aa867f234c4db4331824a2232191c903079d024e3d68092863f369c1a3409381260d1a188c8d515050c1615487a4860736f42b48504860327fc25842fb8fee357217bc3911b52002c6da87ac85e330f454542e181ee22e2168c5d519bd01be5a6809f00de04d200bc01704f50b265a9831909a90b1e2df8dc084ab19ec12a415d82ba138a151c9b30ea9028e5a684c50145088e19b833316a2088c5d28c4e850b0d5426886c684e332cc40842558d0e161a051cb4d00be028a125c3550b8a17c41d042398ab60e82115cb4d00be0db210ec06704f5082637086f2840728144ff829683e324342214055837a31a4058805483df1e544f7414396a215840cf8143069e017c414418d95fe353a0c0c181031a13c439141e196ae0c8c23341c594122d420dac993031104de5a688a100be0db41c286ce809f107c207404986d2392200bc049009e04da007c017001e004c5ab85df0ce906565b58e8d0f0106461a8806a82872d4402f85610ef104fe2b080e682132d4c3ca810882631fd43ab412d95d22a7a08ecb5317c2212208bc05f09f1044e2788d2082132fd45a94105865617aa081cb5710ce305461b4101800a185a07ec8591316030a07dcef112f23bca057cb5100be2dda042cb4f152e0c7a02ac5fd1911012e4148338800f2d5c2e68257000e130c5a8400781f633441ce810110ba218c6de808519921e941778db715da0e7c00587ad07ca040c4e28ec910d2216419780af000e03f40258e8d16ae018c2fe8de7072a0152057c9bd16ae173412b88d5015e31744cc853313a227242dd89eb0a2e364207ec07d0a5a33441ce800700962d5c07e8f691f163b74668839d1f72346408285691b5233441ce8dbd0efa36fc3b74105820a2d5c0898e1b00c504164bb8ef11de62cfc4c181550a723d5c2c1407d9d1a1ee43de8d691095015643c810880972d5c2e68257052e3392003cb570b62001c7c58edd09922d5c2e680a904ae3ee42c0859508de328c078807d1ed209ec4b0800300aa14b408b85cd0152095c6f38b87068a0c0c5cc85e90be604fc15e84bd04960b2c025871b020a18ea08bc395022e21e40898ef312ba355c4c185391eae160a003c12d16ae17340548257068a001c15e81c5088204742f1412d9bce0e5443c87b90a5a2d5c0968ca3071613b427f843917b20fec46f860e825b0e540898e8d10f23a645618f8b1dba3ee40968a0712ed04b67c58fb9072a21e4089895d1aae1f1a08ec2850b5d045e7c5839510f2044c4ae897682270f744ea40af96ae17e4057410381f60404431832f1e0e))) (q (ReplayFast.packedGroup 6 0x12fc06082b710ba1ac44438479008e241c4de859f00f60adc358885d001e0cc43f284790386030425f835f15de092c3cd81e115ea189c05582571afa11346cd407b8d320ccc556844d0ac6187c0fa8487196a23a4471869a80cf019c399865f07ea01ec13d42b782f20b344ff8699155a1f94577835b121a0adc6b8831113922a6428a42cd8f361e740f087e502f22d2c0e18955106e1f9457789ff06b626a46ba89ff026e272446a86030a2909d61bf8274853b28d45568a8883872434242417986be1f945a681a50456017c1a78b4b000a2174393879b0f3a070c0f0874308ee1212060c439087a1bca05dcd071bdd003e0078ba7169e27fc6368b4b053a01843f28aef06b611945848b01097e1d6c06081c3037611e40bc869906d2215442f8333155a1454316828b049a101405d8385037e029c23789790e4a1c6441a40c186ae31b45a58b4f13fe1d6c25f87e515de11943cd879d03c21d0c4a88e13018232cc12b81870b320a0c1668833064d0d5e4ff87e515de0d6c34c8a251b210c9e055877a85bb186423d842e859b1d0c62042b78fca17d214ec00f034a2d2a132cdd3059a374210fc02300420b720b2c16502ce31d2101c01900360b720bcc7050b2503060608b570fca27cc1b740c184ae03020b9c17902e623b20f2c85f15260f6a0d4ca95135239320c6c85b0fc61a9c3a9842d112d05d626586b9156d05be5e48c1c82db0014411415b952e24ca060c8b702de27ac54a806113522e9c46a87350e2a13b40b682eb02b60de433b835706ea393c060841b049a0e94242416f82de056e45b89a902b505be0b78b4b10ca06920b7c5cd135222dc57f81691ae6259c3578911121611bc05385df04fe2a542314169916e2bfc54a89dd135222dc0f88adb11aa2a540c4415b82f205cc54a80c191aa23da039c89d06ca145a007c07310ba003c060816902de39442fd86f2818301cc42e81a904060304039800f10ba2e9c5a78875137a05d435884fd12aa0adc39484a90b0205b43f183790ae20c9c659867703ca180c28e8d7315fe35ec0ad872b1c262abc3ea87fb0e8a1aa40c6420380e621746e6820310ba01cc00789bd0d9a373406084fd0bfa1ca425485810fc60c9c0f28707026d080e5ab81e10fca16aa0d4cb5703521bcc3f289130b4105be42e86610e5205b43f087e30b0a2e220b4c5f90b12160a09bc2eb1ae10306039829d02de06946e64087958a2352007c0c101ee2d3c2ae89bd02ea01cc42e8061001e0ffc0d2816f097e1d6c04382650e5209643f283a116ae177c6b980a7116e2bfc3578436801f03044de817500e621746e6829d001e228c6b9400f8b8a04dc3f2800e818301cc42e821f00e603040d2816f174e2d3c4de817510ba173427e843911aa255410187290fca16bc6b985bb1af6056c0b28d910b7e289c0b4898d195903064de817510ba03044518d72818301cc6e6829d10ba171406082590fb21f940f28b56843f2d5c3f289ff10a630d40b6879b0e8505be0b7821e853b235414e40c190ba0cfc71287291b9a0a8c2f680ab02de03022e2c22b000a1ca21bec37d1699170e1c687ca8b7f21746108d0c832b0654768448d9aee12322d5c79b10a5168617a88528b2706f40e1884e8b131f945ab4587969a0d3c4fc437d869e0df22c1c5ff0e5116063f0879b0df113f612c871086ef27ac27e42b78bfa198214ec16f171102c61a180b10625088619e827a843f04ac4d687070e1e0a743a981690d0505be3f0879b1c8901ce0b780730fca2d5c3ec87e30fc209641a480610aba03dc1708b4f0d6a22a41ff85cd043e10e41db84bf00ce088210fc0610dc62f142658719122229f20b7c073043e05bc3f28b570fb21f8c3f0825910ba07943828719187a0adc4d6816901c9087e03987e10fc630f40958b89135a1c640b481a50d6507965a68bc71125028e5a686cf014609da0b7c9eb00e61f6442087e30fc20ddc0b781691502087c4f881e486ef01cc3f187e113e201cc65680010fb216043f28b57069201841be41e590ba160c1bb81e5056d160e4d681748b0301cc3f087e3187a26b43aa44d98f3613622bfc3b70cf10ffe4d98175116e2bfc4808c3108662a544ee40c1864e0ffc06044a5876e12922bcca950c2a2a0a2bbcb4d0666088c04684090326005a151c8d5054515b671f851884773a0411d455b9b3a1dfa23cc1c3037a1c9a23bc439169a13041be80a908f2173435a84768ab326bc193452f97be0b7223bc385076611dc676888e899b2d3405486b500a629f21becb4d0982207c36789f886bf24343ef4135969a027c0a6813484770fcc26641f5937a0a720f0cb570e861bca0d4c9150de501ce03988d4827b2f7c13d4073827a2d3c1a4885d0d6226b43ca8d4d00e61c1444087190e1a14bc2ad82b313420d7c49b890b121a0bac0f086250fce2c8c5028a1680e7040c09e8b4f00e62d3c4f58d0880e72d344d681750d6221746a68aff0ed62a5c4f581a7100201cc0d4864a821f02a42e6810e827b23544d6813d0e0a1c6438686cd13a60d7c2ac8b56827b26b40ba86b1027a0df42b689d9116e2a542b78d71185a08ec0fa894f0c8515be57f890f05d61854719413d90ba05b4328813d13cd156e48889a08ab326b44cc89a112aa242c38b417582ea05cc14e4027804e177a245c1c3037a279a0a4c38b0992) (q (ReplayFast.packedGroup 6 0x1c52041c1f7140a005c5a98861169e0c840de826d00860d0c13485cd138e25541cd84510be617a42ca80cb0566132c4e782090e3608042a7899d01062a2457382d9184e011c05e8a730bb507de0fb88d4841308cc117823504620b720fbc01716a608242fe85fb03ee26a454a88b70e2a265c61c833182d615ba0fbc861169e010c00b8b53041217ec4f58aff0bfa2edc19081bd1352384c39a88b7132e061c3b283330176243c0fb8b9307860f54265819d0812176c413820d04e6230c16c4209802e21845a78b5306420e6a0f2c1e31eba05f40f2820883df33547c581ee848b0cc43c88244866309143cc8cba8653273c6324327939e240431442d58aca0b5212ec88913a2097216dc98d15750b561a68cea85a7240470842cf92160f32166c9b919cd08ae115839c85833e2c32242b785aa0ada156cc3d0cd2098a155cf830cd50aa60ea81d70d350a162dd8c3284ff21fc4448b6284df27d43d4420f8cd605b4107423999aa166c11c426d802e2d4c5a680c7069626e45a78a9d11aa09b42fd869b05a60c6c228426d802e2d345a980c706961172124c9ab10e62bf2122ca9d11aa12ca120cb17173908e63fe81ee846f2d3406484b084572aac37a422382d20bf2107c169075502961548aab014907be0be8f8303de0eaa104cf8305fa07be322816883533d740d441ed9df60e620f2c3bf1ee5078e5c187fe83532e0c7b9418d9dd63c020c0cee90f8905fe7748f008017002c3d6417d9f721e320b6cfb90f3d05a67dc879681fb27ac07e415b8ae213aa034c35100d1050646a81a881d703ac1b5412f88ea2d4a08bc2610301040e08183dc822709840894039801a00e2047c127011d040e1ce83c681a32c3c3114017802e2352052c2db1b15005e00780a5002e03245a689c4802f005c06880a513d6003c54a8d7b09da2a0c3ce8559169a0d3c262805f044615dc0cc80a281e727ac5468aad1511037629687c281a3005c5a787950e29005e007801710ca2d3200bc0a501a20d3c064800f01ba0254262805f16be21942ae801711360cf206ec3b7014903464308b4e814b003c480848481470ecc1dc80a2810f17c4029c5c70509003e05287e5010e003c02981d5121a040c10484f109de16941a180d10bc20c6c18940d1810e02943f28a0515de24345a38b091696217424186b1135a192c45a817b0b9e06ac107827d0ed2078c1b940a5801e03dc5a78b5700a6021c0078bd116ae0d0c0ea80050ec1021e04380f7001d021e06880a5169e1f94081805304d2014c043816d152a1f4407940d196ae021c029800f04d205a2052c00f169e014c5a680a50fca03445e9810281a32d2c0298087169e02945a688d5191203745c540a580a62d5c5a78005001e014c0ea8087169a0d2c3b04087801e014c2fd8b570fca040a039c4c900be0502035c0a50491014e03581ef001e2d3c068806b0fca014c41b89ed121a021c45b824515522354375847f00e5021e3f281030dc200bc2bf808681a30694029406b80d603dc00740c1899e22dc57f89a9152a18542b781b480d7014c035800f169e2d5c4f580c10dce06441d38b4f0aba07040218547065223543c189a903f602740c386c5045e08d40ce8b3d19b21862060cb5700d62d3c00783a70aba070402980430a8e0ca42f785e5021617345a781c111aa26a40fd809d0d8a08bc11a861908f606fa035c8d516ae03040c8800f0b9a26a45a78053013a1b140358d3d051228144d48b4f03821adc2918783008a061c0fd81f7045e0cd40df406b93522d5c362809d001e173445b8aff0382014c54a85a90e7e03443b286791a7a1514144806b04fe137465d406b84de09b42e681ed0ef601ac15582ad03c903060078053116e26a45a781c10a4a23544f58a950f0636b417c407b8e5604ba034c5d10471014e00780f71696014c5ab87e513ce03044ff879d15d60902029c00f169601a402987e513ce29b45758ad900f5014e5a7805316962d3c00781c110ba1f6428784a9169a0d2408b82370e4201ea029c00f0dce17345a5885d18ba014c0be8b4b13d6003c42e8a6d02b505f66a285330b76229a034c8db11ba01a20adcb4b135a192c451872d111622fa037c2770bbe05fc0be406994fe32b44f340538b9a2d34115805f09920d3c2d8806f00d1003e0ad8053001e2d5c2e68269152e2e5c46d876b15fe0634236415b82b6014a15bc2cf07e9092e5a6881f112507d64e489a5133105e676e817883db173413782ab0ef5079602381bf1701014e5a781e5001e2d5c02981ec837f08cc0df41ed95fe018c4aa88a683cb014c0f28aff13d6235439a8a951b221c5430184ed155e289c52a879d08520bac3f1847f106e2d8a0f0c0a100e20aea0dfc42f0c3d027626584bf0565014e0d28b4b10ba08ac002800f16ae2d342d880a9069e132402f8b4f0c96027402981bf034a2d2c42e822b0c9600145a6834f0992017c5a7800f16ae1f64254848b102613343a98bcd18b906fe0348c5d11a901a65a680a9069e17340788a7d104e064c261806904b206fc59641798fae05e477441c39dba1f147748ec9047505e625e841081831f843cd89e680f72bfc358885d13ce26b4325879b0f3a05ec0ec81ab1bd607b2007c00f169e27fc3f28aeb102e136c3b58a9711b6287c2368a250581003e3f28aef049627fc1ad81790386) (ReplayFast.packedGroup 6 0x15a46d48cd1076a35bc1158db11b7a37146508e811d2a0bbc3378da705ca13dc1f4852d038632dc16b84bf03c228245a58ae11f163b744de8a950276261c5598a831ab60ccc5738cdb07d615cc71586971b3608f40308ce703ce051c10f8df900f6357a051c8b700d227ac25f85610b920e2c073819f196220b42d689e50a1901a65a589bd004202fc5a58021054627ac2fe85f10bce17e44e28b51169a2a5402882a3097e017c034837d103e043c051838501d6103205fcb530bfa23543aa4069867e2d3415184bf152a1b243ee8be106e6371c17a828711be0ccc30b840506920e142348e2680a31e7446c8a82806306140dc40298f86300460b81e480432d2c4de88b70052172c54a806900a22d2c4de88b7005201a406b88d5004200a41dc8069169602fc21c803080a310e449589eb14d2264c6c8805111aa26f445b8a95130e18ac44840d7940a083c2d681191be102fe0a1890d137a22dc574894712d227cc54a8b4d017e234c46c8c11129a254c4c98d290c1605cc36b40bf921a26f445b8ae913e62a540da403589da0baa018c8b7152a2a8c2dd899303e63642014c9eb152a01a401083b91cee33441da8da905ca0bbc5a580291b7a0c0c2b487b701ae3b7421c84bf16a235bc504824b04d606441158ae11b4e36c41f48dc519423a041f984d10386036c1c98ccd1ace05e4018802916a2035c034824b004224345a589bd116e2ba44a381ed0d5a10ac4f58a95195e06d40968ccf13c6222c46988d9017e195c0b98c1110b200d40f8403189f60a5c2dd85b91eae364469688b7137a329410483c114b2182c05f8031065e356c0ff81e71f1609a20f8c2050a29036e5a885cd087238ac37388d515122b9c54140d781ae21945a640d7969601a401083b901ae2d4402f834f137a22dc4f58a9511aa2ad448087010c6a13b41b989870096251414186a50342066413388b103b2235c4a6850881af01a45a588b703e227ac54a83b916a20d3c0e08865137a235448084a5036a126c06b80db050907c60108b4b137a0cfc5f98e1683130c640f8402980d200841dc8b4b047200a421c84fb0b760622135cde70a7232220ffc1c10a4607fa0c4c9bd116e27ac54a88d50d6e18d44ac865f024e053c0c484ec84cb0844046423b916e26342148be10d4a21ec49387a680530e3c01441659cee3a0474a8da919a205945a5423988b200820f8c00516c907b648684d4828f3b44772818d07de0fb43c281ed04d501a6010806318da2d2c4d98b5111aa2ccc1518c5d028e132c1dc81c10d6e04ec32f8069088613ec29185b9041207ea0c4c2f516a207045f0815b1a861dd40f8818883e726f445b8a95130e23d421981f316e224f2010c3b916a601fc1dc802118d22d42107c9bd13ea27dc13c8cb317e1026645b890d15d206d2010c3b916a600840de8b5080432d2c1dc89b318da083c2e48239152a22dc31a80210592281428184ff047616ec5518911088202644cd423b91aa384c6c88959145606b45434239952a22dc31a88d5136638c427181b51bb22292107cc6d00423e2c46a8b4b1e0e33441da8da905ca39dc6f484f707722d4c18c82ef00fe270c5a68ce715c2083c0888da707d23b2409d82d30a5a356c03c8e8103860fcc1328de3199a359c0bc8c2b07da3d5c11c420f96962d345708ce719a236c40528b50804323545a58c6d00422f641d8402187722d4c0e588d5169626cc54a831913d6008452c813b18723644311865f03e238c2010c59b1ed231b45a583b90a422d345708ce716a6072c46a89b31e0e33441da8da905ca39dc6f484f706320bbc1df8edd1d923d5c09d8c39130e356c32f8597073a19bc03c8da71d0208ec1f483f309a206044eb8c1718561ff466a8f83041e00847ae8c011dca3b440c4852314de392c35e8e8d1d2907c60c3852303f1062646a88b7152a38c40f88188877f2d344d989011c1d0ee65a78b4b0cb626f435b431792be256c4cd40219ed2166c18b4019803200821d9c56709ad023e3b1808e87430cbc43189c2804300844608b9f1abd0e661d7804887273344673826d079d0de66a88b5286eb0d0c12888e480672d4c5be8032811f1e440474373867e0bd434d43158716311420742d9862a0b621b5c0b9084e09da1b2c319037a0802062c0c516a50d7e1c585c90a19039e2b0805d0772039a1adcb4b171e2d8a1aacda91ab2040c1aa43578b9a00aa1aac56919410d463ce84d8847b36a435e84f5043e08f428d42039dca080c150433d90c61e54426433599661a6a062c31901890cc62a88b5286432d4c2fd803285e30e1435f406b969a0d2c06a806a85cb0bbc0054255865e218c0ff416598b21af412a816516cd095673b8e811d2a09520a8c151059509566b386bd0a5e09520b2c28f02ca18da16ec3270c150b6618e8ac685af321428c821f04060b9465041e799a22d2c5a68ce703cd09b66688497169509ae16b84e684d3205411ccf69047107de2b48dda82a7054c12a41e795c20e4a05ec59b03c5005e00b8b57017a340c1358c6c817b2d3c00b8b57121a005c5ab8aeb13e62a5c3b58a1f0bb202f43f587e906aa28941788799152102f65ab86ef089e079c4918a25145e19a422b82f0811327cc2fb408381a6277c13b83690111005e46a801716a621845a7808304d2271c4aa89a9132e2a5445b8c390662)))) (q (q (ReplayFast.packedGroup 6 0x1dac50f8a9713d62d2c4d68be702f60dc41bb8aaf03562a1c5f787910285002e1538b4a800f2bfc5a9804b16ae071c2fe8b4b0d62001c0a38942800f2d4c5a88b4f00962d5c005800700d60084016834b037a13245a8805f0b9a02a43bd8199067235f2003cb5116a6002c1a5804b16ae071c2fe8bb7169e06f45a5802118ce00b4003825d03e9001e2648b57169626b45a886b10042207c00385cd0152011c1fd84df0c9603c4033400b96a6012c5ab81c70bfa3c1c2f485f3176e356c5a78b4b135a3b245a68ce718ce002c12e81f480173d5c76e8d6f19a20fac10f83b507be2d445048111001637a46d383e500fa2d2c57083e31d1a38fc28c81f1182e00843448b5716a606f46de83430b9a011c3318d990542088c7b48561142a2c140ee838b105a067c0bc8c8f023603fc25d8d0503c209c20facb4b15fe27ac4d686b111aa21d46c881f510d9078646f86c4838f012c5ab8b51169e2d4c0de83431c15028e0f0868503e5012e5a88b53169e06f45a589ad13fe24344dd82510686093c0518047009624340e389ff169626b40108c67187e265c6be82470216132c594819d0b3a164410e404b969a017c710804b033209a45948b8a84d324342ce8599169a017c0108b4b188a161c7028b7c81472d444ff8b4b169e06f42fe8b290145093e5a9825106322b520f7c9d7185607ba08ccb4b135a0464533424b85423b941258f570445092e0bf83e6849326b45a541ef9eae166c0f7424780422d2c46f83a5171506ce57d81b2848b04c46ae423d83ae17dc5a7423b935a25d417342159efe08520f7c7fd03dd04b64808b4d139e26b459d86c90abe1dd43054129910204a2028cd6f16962d345708ce719a204b46cc8b671ab6121446a890f12162aea01aca95090a2354028803483d3311404e81e914fe2374678423996a235bc11c412396a61b244f88123029e1e6c08e423994122d9a111cee5031a30ac4be8cd503c605b41078222845b2d4c2fe81bd04be0c641848638817b3b940c68c2b19aa02f40be83ab02d22b44107422b91aa09120b3c15702ce0c9a10fc3b504562d4210dcb51060a123210acf850cd505b67c1816c841f3e0c16042059eba1e2a0ffce8307e505f67c5817c830339640c041f3880e06020f8c52d030107b672c87c083cf101c3e041e59cb21f0a0f0c4070f8504466ce8110837f08bc0df408b8e5a0b7202dc08b00b5056e5f0815a83b30d945a741c586522d320e1ca9b0491022e05281c480ef0c640458d2f00ed06e646a841b150906ce4da8a930e0505e60cf85610459046608c8b4a82e7139456d4165920226b405c80c507f2265c5be88df070d054e0a18147929e0fda0a1c8dd135a30f435281d882772d5c56f8b030ded04b66d48b5119a20ed46b7822b1b62339c136805a8233193c4b540eb8ff20bea052c0a516a1039e0978b4e817f2d446b780be81832d3c0978b5080d301a45ab403f89de177c367803e8043008412c82571a05016e27c8a0906a900fe02d803e817f282412740699a3e039c41640219696008405f80c116ae27cc54a805111aa01a45ab84b511aa26cc54a89f315d222dc0da40db969e1d8c24440c1804202fc5a589b301822d5c4f68b57121a15f41b740c1817e00845ab82a516a200845ab89ed076e157405f8b4b1366175c486836f116e349c35686a501821fdc00c858507922a5459382470c6a0a3c71c8341156100c60c9803081af2d5c58589ed15d2241443b40bf969602fc5a789b30cb61ada060cae90d1902fe01080bf16ae31b205fc12f16a102ee6748b4d0e3e054a051cb57014624342338acb096e154a051cb57090622ac63b4099855e0ac4235407b869a39ca034c9f709d9008646a8b4b004222dc54a8635018100a62d88b7c80432d2c4de88b71d922a540108cd1076a36a417282ef077239dc0348edd00f62d4c6f485fd0bf613dc7838f8b11aa18d409d89871406356c1078579073a2acc04c8b511ade36c43378a0907d6369c746877f09460fa465b82d71d0214b40518ec919a20ed46d482e51cee01ec6f484f705de2d2c0108b530bfa235409d8d5b073a19bc6d383e90a5a36c41dc85fb152a22dc31a8a0316a228246b783eb09463a044de820f15663a3465b877f05ae0ccc2bc8cdb0132261c7c58f0700d23b740148a95116e2d2c4de802100f62d4c2fd85fd11aa280c1078ab302760ee431a8b51048e0854199857919b60c6435b865f130e17cc2f4806909e61b1465d81f5035a08242b980bb0c46086c030805f15f2222c13f8a3a80532d34674863b02ca315434b81791da230ac7728f570051028e28d8ae70b36275434b81791da230ac7728f57005101ee5a589bd116e2a5401083b9014601a403d80bf00f62d3401085fd0bf22d2c4f58b5100be2d4454a8051097e235424e8247156a101439a871509da03cc20588fb071a2abc175823a817f092c5a840a3890a235435b86351216243c175813b0cbe083c17a84ed17a214ec29283970b7632940d989e903f101ee5a880210bfa379c2fc8069097e179c2f88bcb1d920ee44f58e8d01463da403d88d500422d2c2fe833d110217e454a8069179627ac25f85e70be2294c4de83b9130e34e45598a8301e6197c1998aaf19b608242b9806100be28ec4458d910c462bcc0c38a3d04021b7c40688e680f7173410488d51cee) (q (ReplayFast.packedGroup 6 0x1e676e800916a200b402a8007169e00a4635844700ae33441da8da905de356c1ce866f1bce369c50489eb1ade0fac2ad85051d923a342b689d70126100c146805f0992008421c83af05d23da415286891eae0f0407f83ef1dca0a845068735156a1c5435f824d03a2336c1c28415036e0f5c6dd8e6103f501560048149004100b60108009169e2d2c0148c6b16a6097c016805516a2031406a807902ca021203cc055169e00240038b53063200a46358b5100f2097c06280d5037a28247838cd1076a36a41778d5b073a19bc6f48da70126008476489eb1dba034400484c9037a0084016802918d60dac2b080b9071220b42e4843f01ea027c11340d19ed23a3403e8f5700220a3460b8d6f01fe0fac615855b13ae14142b64085969626b43aa88dd07f22e840148b1500420c5c0a98127050e32fc178827680f300a45a58b0d121a2ba452f84e1171501565a78b53005231ac004844716a101365a8805f18e6142c0834009805231ac004805516962d346338b4b005227ac5a68129010900265a6802900aa1b2c58a89eb16962d3c0268b5700122d4c18c825d139e12ac48c825909c22b2409d89a101ce2eea026c055169a2d2c5a7804d1ed200a44f58c6702ce04b403c822d16a101e6574823a80ab00a46358021009a3da45a8856100aa172406d8079169600a4084825f13d62d34094838b01a22444220843f01be0c5458b817500ba2dfc41682d50e8e0de42de80dc81a32a5c7b489eb00422d2c30884cb188a04ac487876301a22db206ec5b9158d036e2e48439097e184203cc055152e27ac014808f166e01347b485c907162d445a6802116960374622843919160e0202ac02918d62d440268f6900aa03f42b08021021634d466883b5000e36a41778ce716962d3457080a50cde0b946ad810303ee0f9403e8e8d0d123c1c76e89eb1eae3b241468c17006a001c6738cd116962d345708d5b1bd201e46d48103076a0bbc052866f169e07dc783859b1d9215b44eb8c2b00ce300477280db054103f65a58b4d00aa00a4586808b848a2ba448687f314bd01560268f690b92008421c838b097e186c4788b50809b01346358028809b01545a68029169627ac094804d16962d346338055009a02160c78b4d169626b45ed802902ce2d444e78b530bfa097c13e808b0c0e07146638a3906920cbc0bb8331061e23540eb8323010a098a004cb57169a00a43658b4b110200241808e070fe21cc448f891d15be0d4407e867e81cf2d444d381bd15ee0d24372872f053a24c202ac04d005231ac5a78b4b169a319c014812300aa2d42026c04d18d600a206ec0291696023c12240db96962d345708ce7000e334411c8d9881832d2c6688d5b000e339c5a68ae100f2039c5a7404d809a01fe5a68b4b019a2d4454b89ad0052097401089eb11aa1c5430188b7150a2ad43cc879108360bac09b8ab108fe38e43b8835b056a2bcc08a404d93d601fc01a8ec901ba3a346688b4b169a2b8467380071b52356c0818b4f00421a2476e83b505de029433782e516a201e46f18057073e0f9403e856d051a275c0608ce716962d345708cd1000e01e45a88021169e0ba421c8d5b13d6366411c8de70a722ad412f83190bfa06f4109807b137e0132060c2a11dca0fbc1f680fe80ff3b7466883b5000e36a41778ce716962d3457080a50cde37a46d382e5068e3b2406e807d1d1a356c03c856d03e22d4c5a780210d1201fc2fe8f0704723664125407f99a20ed40038da905de339c5a58b4d15c202943378de91b4e0b941a38ec901ba01f474680790ada2d3c5a9831901823c1c03f80db16a103ae00185c281cf08e46cc4057897e00a44f580211de23bcc5038b3f1a6a260c1fa838111e2055402b838d049a1f2a06ecb4d005227ac5a58b0d121a2ba40988a5f09c203745f787af115e31245138b4481bb00a44868ae906da2d2c5868a5f09c22e2c5a7812f16a1036e76e89eb0042004406e40858ec60212043c257069e13242e683ca80572d5c0758d0280532d444f58b4b152a26f445b802916ae2ba424c88d51c060c443178d03146e06c421482db01ce3572014cb51004200a40438ba7169e00ac03140878052095c45b8b4b137a2a545a889eb00422d34031808705d2235438a8a5310ca03cc6bd84ed0f3a2b9c66d8ab5155e0bac2e6839504ea12fc21c810f08fe00641048d9b069209ec2b980ab051e018436f872d0e5e28f4493897a810f2d2c5a780db0f2a218c32d856b02f900a65a88257010e23545a98343152a2d2c39a82a9189e0c1c0cc815103d600a20a8c0c504562d3a043cb4d16a22d4c1a18257169626f454a89eb004223544e28ab505522cbc2e6810f18ba027400c899714060f2c48583c507862aec0fd8b4f037e17a4198402b810e0ba4015410f874a095c1ab40419ade09b2015c05f074a0d3c12b85cd021e09d4472802b0c4215540a88040800f2d2c003831e808310640208dfc82fb2a5419a4111969619246aa40dd9eae03740884007800e003c5a841799802019a08ccb4b10e206cc3b58a9713d609744d68aff065a04645ed88e11445019e0f181a900cd051e5a6872d0cda28e208dc3f503260adc15f406b8ffa30ac0354111982e07ba07fcf570b36078c035ccd500cf05f4107816905f9012e2748194800f001c0e18b4b10e21ac44f58aff152e) (ReplayFast.packedGroup 6 0x3dc1bc80cd135a2f6c0c7855d00f600841d3825d13d62a5c718853d06ee34b42a18cc70016181c4378029177e16dc29f8ac70522102c28b80610c4628843748763125a24d43e44041800e13c42778b4b019a2d3408c818f135a09744f58a970212055c663800b0c0e0cbc43784d70122159c02089c90a2e188c0c3876305260ab42dd8d4080832d2c4d68b4d031e055c0058a97028e266c175892d125e24fa012c00709e213bc54b8b4b159e00941d98cc680530084003855d169604240ea83a70a7a150c07b8379135a01ec047890d055a30f462e89a118920b1c5638ab0804f006c5a88027000e13c45a78b4b169a0084014888101c2010462e83fb187a29fc02e87ed02020732020c01b16a2009c5a58b4d169e00a400780e10042001c2948535008228142a384d30092299453c8a771a860274300819d04f61734144800716960d4c038806d0b760a6c0c3826f0c46056c44586490cda0bb2024c0290b9a2d2c00d8b4d01c22d440078027000e14a429a825d008213945028021169e151c26983530b76014426589c9033a01245a689c909962d2c070825d000e10a453682f5071a01643bb88af08d6018451080ab18a2145a024cd430c0209ec1448071191601b41c6829b14961f2c0c38e1902220122028c01b16a2009c020800706a616e42dd89bf16962d3407088810a5214d42728a05169e0704010854700b62d2c5a68b4f135a03840288021097e09d45a58b4d110228c4070800f000e00845a7854709a6180413d8071191601b41c6829b0f96061c0a3804880b70acc0958a7f11b62374535877502b60474696860d030e01ec03083250219014619783191a862f343ce879b01c901260ad890b11b61dc2014cb51000e2d3c0148b5280832d345a78007054a191c012402796a22d3c0038949004100965a58b0d0115006e003801b16a200841d3855d010d006e0138b5316a2001c07b8b4b135a33445a68ae119ce02941da80271bce026c1ef8aed1b4e15a46de8b5316a2003c6d489b11942100c2cd8f571dba001c0108b4f1ab6134c50483bb0a3607fc0128ec90d1225240b98c851ed207c40208007169e0704010854705d2006a020cf07182e3a343fe8d9905423b940c68c2b19aa05b41d5816905563dfc4fe8c01006b3bcc34b848512522602012cb4b0042001c48683a7169e07042a384d30b9a00642ae8949188a067427785a31b36209c13d80a7004a20ec03740278b9a2d4400c8007169a00a45a78b4b135a2f6c15c8cc706ea008401a83a70aba0fd41bb840b0b7638c402e8026806b2d2c4d68b4d17b6001c15c8cc715d20dda014c343031219f2011cb4f10d611f40c283248037001c01084d3169e12fc21c83950b9a095c1048d9b014e38a40fd4007800e31ac0144009837a08f2003c0070012237c0108b4b12020e946854007801227ac01080350036001c0118b4e806b2d4c1d280348047008400488df074a27ac5a58a0317de1ebc0d188af059d001e003801b16a206f41a5802100120ea41d180230be617a402f84c91786111c5a5825f135a237c4f58a0318ba265c48587af00820bd4350849506660dfc1128827046a08c403b809f08f615ec2384041837a0c642c68b7d0306284a011c3d9000a1d8200dcb4d003600240108b4b074a319a00dcb4b0012237c00d8b4f13d600841d289ad1406265c48587ae803700244f58021074a00d47468ec916a637a418c8b51141206f4010868919a22d2c5a68ae119ce02941da80071b520bbc04987bd0cde369c00483a51e0e26b400d8edd11be27ac2cd80411406265c02d890b00a238fc2b687af03e60a8400f8ee5031a30ac7ab801107da05e200dc2470013002463580288013006c5a880230011006e03c80631d92008400486891696001c4f58029169a01e40948b51003e379c74680c105422c746688ce715c202946d486090082156c65083b505de19bc0fb856d02463b74772818d012601f40f8828f00920fb4152801b1ed203fa024cb4b005209744d689eb07de03ec30e859711aa180c061873680372d2c0148b4d004200244f58129003e048c21c84bf1102006c147838b0b9204fc024888f14d211ac030860b083602ac52b82d10db222ec51f898f1322368c55e407980122d440108b53003e01fa011c0230036095c1a785cd01520b0a024c439097e0e2c2e4813f08d601846cb402d935a24044cd4009801200a44f58b4b005a2a5c08480490f2a0e3c5cb87d305d6236c19b8be317c200146fd84c902650126004802d16a2017c01084c91b0e05240248b4b005204241a589eb0e2a1e643c88b89025630f40a18a75016a06ac385813507ea09ec075888e80ab156c2824049805231ac5a5802d0212097c5a8800913d6008418384c10c62073c0e983370d7e09341c2804907e900b6014802d16960154364816f0e29015e6b78ce91ab62d3c6d48239017604f202ac02d13d600d4004802d16a201547b484c9169e017c5a58029054a33446ad89ad18d627ac01083af1ade0fac746805700f2128438a8cdb0f361e7417580850e6a2ad409b86bf049a01641c283f5036e10a46dd809f00921a943f787570272060c0a68448810b3b7466883b5000e36a41778d5b073a19bc5a7802918d6111c6f38da71412156c2828ec90ada275c0498403051a00843448a0d05423b941f783ed01fd))) (q (q (ReplayFast.packedGroup 6 0x704300874e8107243404140998eb6015a04bc0570eb6244421c8b5713e6015c19581c106d20a1c0c18ae9116e0dbc65587f9135216146bc81df01ee2a5404281f8812b015c432855d169a08dc064809500be0d3c056822080af002c06b804f0bf2015a041cae9161a020a044c1d503ae06f40448b4e802b2d3c25d84c718be0052048c82d06bd023e574896880c301845a8408b9a221002036ca9d11aa1a6c3cc8791197501860308a09169e01b43e688d513d6360c2fb80b317de1e643c887a1155e27ac54b862305d6265c4d186d280db01840278b5713e628245a78a97000e034c18d871f1b020fc4574825100da24345648a8311fe1f4c1a188df11b6051429b8ba30116124c046408b840e084457b406183aa28245a78d831b0208fc121808f00c22444486890116ae002c12f89eb01ee2e745718211019e032c6198b1b0b7616e4171868f06c612ec20e845e80c3025c0058061009e1532030c09713d6094400580211696023c0ea8a09169e15741d38061162a022c4e78c3e81172d341a5805f09921c4c0484061874e15745048b4f0f9e360c6c08531047e182438f834301161cf418e82bd08162bc4030805f041a24943614097811e075418d8d37000a1eea048c08d009a307c1b1408f8bfe23542fd802316ad00562ee8574801b003400a8e46811707540588ad6810f02e46e74085808a010c58340838fe2297a03ec5bb1b21013e5a8807d009e25545a7404f809e235403f879513d617da03fc07d01c62d42017c5b70b8216d401785ae80e32a5c49c404f80e213bc2788b510bfa01f412f843900fe0edc0698213095a129c25f831b01c607542a4855d01ee194c5a7804f0a8208d43ad808302bd01c61db807d04be0c6c06985fd08720b1c25f84a7010a2d442a480f7087633bc038408581c62d4203fc9bf005e0b1a03ec07d169a002c4e78b4b11aa1c0203ec07d000e01fc05b8b5080ff2d4403e8007088e291203ec07d16a2038c2238b4f11aa27ac408407d834e2d4203dcaa70e7e24fc3b383d280d72354035407981ee2d4203bc01700a101c6069833b069a1084631406f911e1a745d9406d84a22c92035c9a9116e06d2031cb4f16c2317c2a581fa80b7336c679405796a22d4c02b800700420eb404a84c501ee2b6c1708b5f169e13bc27883af1b761b3c13b84451ada025c41383d080af2d3400588648083335402040519696002c18f404b8016319c5a5404983da2b040f3404182da27f410a816905f9005e00b8b50807f36640258d69054100d622088188067305c764856d1b320a8405e402b9e0e1ef42b681f113ae00aa014cedd1d923c1c2b68a0d03e200a4015cc1700d500a676e8ec913ae05fc1018696804b359402a4023921a36ba00dc3190396108c33e400b8016008c1f08b510036002c1a78d0304b20092011c02316a2006c5a9834b04a20092011c00b16ae2c34317401b8036008c00380f716a10096003855d00420e9c085800b16ae2d2c486862f188a067429b401b801631ac0038b510aba2d4c01083a700162d5c5a5834304a2243400d4023801631ac5a78b5100462d4c0058b57169a2d2c5748021000e0e9c4ff81c10aba042c2a389ad121a340c015862f1a4e096413a853700320d24413827b03f60a3c0c2865f04aa19843518a6d1a59008e003855d00420e9c0058b5716960d0c128890d0037349c5fd400f915e2d52005c007001617ec5a98b5101ee3d5c5a8800700162d3c2ae81c10bca17bc00784c900be15cc5bf8208801f001c00585fb16a62d440078da919a2356c1ce8b4f1412379c5a583bb00aa006c0108b4d03d22b846738689076a0bbc049866f1b4e01f474684d3135a166c2fc8f070dc23b74764856d03e2305c11c8d9905423b940c68c2b03c6008c003800b17a22d4412985cd0aba00841d381c107160d9c02e83fb0c22026439c40239ed233540b682fd02d20aac7bf89fd180200d200dc007001617ec5a98b5101ee3d5c003800b0bf6379c66883b516a62d440078da905de0c0c6d385691b7a356c1ce89b119422d3c05f8ccd03fe35bc17283e50806070450480210a8e1b84764859b0bf23c1c2f285ef17a23b745a58689074e157464281f11d1a021c60b8d99169a339c1508ae11dca0d640c6878518561ed40f181a902da0bf40b482ab1efe27f41028f690f0e16cc011851110d5002e12b800b0036001c01083a7099200945a88149198615745af80f7071a0e141bf810b082a105c5a9803303aa0d2c03d811709e20de44e1871304f60c7416c847b05be1a3c2db8491177e2c342c740278ada01546d48860804b001c0058b4f0a4200845a88cc305c227ac4a4838d004a001c2788b4b00420e9c3ce879b14fe29b42148b89050600fa012cedd19a2356c1ce83b507be001c0058b4f0a422d440078da90042330c1c2894909e2283c6f380930cde369c03e8ec91d1a28246b783eb00aa15b40f883a709922d7c20d837f071a05247b489eb09a60b8400d82a51696151c344859b1eae350c300801104f6275c1e087fd07323c1c6158cd502da0eac0b482ab1efe27f46008ee50542366402b8141131a194408e400b804e006c5a8800716962d344d68bdb00420e9c2ae810903aa27ac00584f109ca00940208377111616ec27d843912220fec4cd805d00b2292c53b89968017001c5a5810903aa) (ReplayFast.packedGroup 6 0x63c6b282e31bae3a3408580271c7e00ac69a81811de203b4017845316ce223c0dc8cd28077003c5a9801704be2d445718de91b5235bc0638ce704360c6c03080551aca0e6c6ac4037801e2d4c5a8831b07362d445a9825f0aba0ccc4f58b4f0c620d0c5ce402d8006003c5a9825f16a22b8c0638b4d05a5003e5a9825f16a2000c5a5800b000e26b40ea855d074e00dc29083210696017c05789c3169e035406c81a1065e177c01680cd13d6003c2658059139a0dc458a804d149100de001800b1696319c5a64035806e00ec0104013832222dc02885b900162d3c1958013040212ec104403396a6072c629403196a60c6c12f81d503fa003406785df00ae23542dd89a900f500be0018f071d1a1a240194025969e209c047401d9ade086c5a78d5b0039000e0278b530006000200ecb511ade2824012400396a2013c5a9800301ee2d3a00cc4cb00e2085a000c02300022e9c5a740018032234c6bd833300020cfc50081250296053c00e8d910b76001c5a880770656060c13082990376066404f8b51089a169c1bf8439097e0e54052829f0bce0824114401d8032234c6bd8a01144e2632000cb510032053c0a581250002001c04f875b0861006600c8ba7169d006638a805300de0064037809d16a200d44f5828310ca2ad400e8439000e2d443ad89eb0306099c018401d9d923a34037809d006a013c6f38b51141201dc6d4879505e6356c6b7801d19ce359402a80810cde369c2b6812117c20ad466988651dba23540798007152a025c487847f04ba336c03e832b13d63d5c0178201045e011c69a83c100b601bc04e803510ca10e40908127026e132c1418b5100d2172430d85f10bce06fa02dcf6900ea0fbc772803f04721d040ac892713c10066432803516a2006404e80350872336c3ca800716a21d6c1958a9513d6243c55a8097051600c402d882a80a7014c00340479dba34d44eb401d80de027466d800701922d441a7804710ca017400e407d96a201dc504806f013a00d40278de71b5235bc03e87150f2a356c179808b00aa35941f58ce901c2334a03ec06f013a00d438a8b5100ee001c195804f1bce3a344f58da901021e5466d82f30cde021c6d38e3f00fa283473b8689013600440f28ec9190900d6617803480fb0234051406f85ea235454a869a806312fc5a88077000e095c46385cd04ee14ac1c280a10d3a223c239806f01f200c436d8a5b00f9029621c80508033095c2e68018813f30f465d409d921e121204dcb4f030a394a04cc9a911aa01aa04bc8d501090236764841280f722dc03d408b9b7a141a038c4190cb901ae265899880bb1734011405b804635c4265837f011a103c07c84851ae2016c4e783371699016e21c847280a706945a8402380b6014c0018023169d014e46a80710f361e74477806a80972d3c195818316f1003e045825700ae173402581910b72006421f89eb00a6025456d809700ba237c1d48d09001e2d3a02ec5b90b9a095c04c85b90b9a095c22d84bb05760b2c1408555081601741fd8199043220ca04cc88f089611841bf82bb0b4e0b140858555095e057204bc415082e214408d40538016001c045825715b615741d38b531a6e271c5a58c67005a2d34578805305b102565a98ae30686032c120402f865608cc6ea4013969e0704195825700a2012c01785bb140a317c0fd8aa91bdd0036009800d16a5003e12b800f0c7d023e04d8b4e8037006c5a9400983aa0022045c257001e311a044c25b0eb1021e3378093083d020e6b7807705ed02066b780771b520e42011c02316ad01fe0448b5680f3003c0434041801e0102019c00f006500ae007802a8053003c0144067801e019a03ac00f01fd01a6007806880e7003c040407190062d5a035c95116ad01966368b5680b731b45ab4057801e2efa028c00f09f5012e007894a807b003c1fe403596ae1fe448a86ee8047008c3fb87f900f230f440b4023801e0d7200ec4bf015201cc03280f101dd003e00789f3121a2ba401a801d11aa20445a9807f004500d654a806a803b243457489f3003a2b7400789f311aa338451286d4803b003c0038b4f0086005c195801d030e24344f981af135223542808ce119e6175c6bc805b14260724199819703f21dcc1ea864107062e2c3d88d71156210a200ecae913e6384a00dc3430b15003e00d800f16a62d4400180f7169d006e4868484801f1b8401a8b4d003a00f457489ed121a2d2c0478035169a0924027825f068a1b8400d8b4f001e07545a8400f874201c421a8655031605ec18686a50e9a1d2c5c58abf133605c40d889cd04f21b4c007401d801600742d881da807b00d45a681a716a100d601a804f009500d6370803506362d945a84035800a097c4e38b50803b032c01a4017802e0142001c0030972015a001cb5100ae231c02b800316ae17e404b894b0eb6177a001c07700ae243400185bb013a007408286aa803b020c02b890d000616ec04e8d27003222dc4f6803d012a025c4868d27000616ec00e8cab0902286201ec27b01ee209c19581c10079000e48680950132015c4638097116e2ba404f8187030a060c13b809d00060dec65584811719000e57489ed143629644868077065601d4001808a813f015c03b832b013e2ebc3558292813f0a545cd825906b9027612c82570ddd00f601e809b8656)) (q (ReplayFast.packedGroup 5 0xbcc04080171b522d3c0438e8d0cde369c71f8049182e1ff41d38a090aba14644eb8c2b00823004772803f0a3626a445b8a9511aa12144cc8361143a242c487801914b20bd40ad82890c9900160038001001213c42778b5103aa001407b8b4f001a002c139800700022d4418d80050012097c0ea8313000e2d44001800101ee2d3c2ae8a95013214d4291809703f60994012400d877a09dc01a8c288013001c0008b5115b6001c0008b5101ee002c003800116a20c6c0028b4f11aa22dc4d4825f00ae16e42db8e3103aa0c4c1a6833b152a1cfc47a8085030e0be421281d9002a0844293851e800f2d445a9825f000e008400485fb03aa15745718379001a2e7406785df152a235445b8b07008a015c71880310b6e16e439f8b4f030e076400a820b0422044c1de8033070a1012004c007000626a446a802116a2265c485890f001222dc18587ae80132d3c16680070006235454a8b071352265c48780091bd2005c6d4801d0e2a001c010802d0006005c6d48e771d1a23544d48997120237a4040866f1b4e261c54a8b07010613dc1f48f5714e205ac65d81ad0c462c3c62a802880132acc72a8dc2800f000c5a9800f0bf6001c5a88689007200240158b4f003e06f44dc8b4d19ce00446698c671dba3a340138f690ac202e42e483fb0c2213ca008cde90006005c6d4808116a6003c2fd8007005a19bc6d3809300562d445a789b919ce007420181bd003e1a2418d8ec91eae3c1c2cd89eb0022000c5a9800f0bf6001c0158b51169e26e45a68901139e267a008cedd00220a3460b802f16a22d4c00785fb000e2d3c4dc8ce7008606f46ad831b0bd217cc6f48017047233f467d816302c2018c08f80e9003500be0ff8c8513ae30ac0338c011dca3a3401f402d96a6097c0308d6f16a21bd410d849f018e339a015cb53001e17ec001806c80132d4c00785fb000e2d4412f802b11be0c6c4f580090686123a015c3a311be2d4c00785fb000e2d4401c868904be032c2f089eb00563da42b0882d033602244658091030e00b45a7402b96a6003c2fd8003000e031c6738b4d0566273c76e8e8d05fe08ac013cb53001e17ec4f5859b1bd2000c00b8da9010235bc10d866f1b4e024c003831b1d923d5c5a8801f003a0044015400f801e2d4c12f8b5115c6033c06580270ac220b4039803d00f20e2c2e48b1713d6066c3918b4f0a1a061c016ca9714b6188a013c00f16a6097c5a889c7006e00b476e89eb0b363da46f48003002e36a40408d6f001e2d4c12f8b5115c6031c673821b0cde369c0498689169a0c6c76480611eae00ec20185cd068602541cd843f07460e145a78d591256) (ReplayFast.packedGroup 3 0xc002800116a6034c46a8b510686001c22a4005800a002a000c0010045001e000807e800b00042a6400380ca000646a8003000226a43aa400191aa000c003800116a200245a781c1000a17bc2f2800b135201ac54a8525012e07ec36282088013001c00080f716a100164d488d5116e2a5436289eb000a32942dd8050800b2d44003800101ee001446a89a90d8a002c45b8513008a0b840094005800a379c00b8da9000e2d4400080f700162d3c1958d5b05c23b746b78adb1012134c04d804b0aae0e9c50284ef030e34d47b48a63169a339c00e8d651d92166c7ab80031e0e001c5a8800101ee))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008a0082060000000400004000000000000100090800000a0000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008a0082060000000400004000000000000100090800000a0000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008a0082060000000400004000000000000100090800000a0000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 55, 79, 84, 87, 100, 154, 174, 205, 206, 213, 219, 229, 231, 235, 250] 0x40008a0082060000000400004000000000000100090800000a0000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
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
    exact (j5.mp hpred)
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
    exact (j12.mp hpred)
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
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j7.mp hpred)
