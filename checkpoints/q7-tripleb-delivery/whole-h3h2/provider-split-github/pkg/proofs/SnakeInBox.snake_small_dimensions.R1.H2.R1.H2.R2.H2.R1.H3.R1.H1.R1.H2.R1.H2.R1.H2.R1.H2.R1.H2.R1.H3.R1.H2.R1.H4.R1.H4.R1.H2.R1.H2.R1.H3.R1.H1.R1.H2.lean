import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1762ac4d83b)) (.fork (leaf 0x1b61742d84b) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1e6394718a3)) (.fork (leaf 0x2022043c841) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e2344678c9)) (.fork (leaf 0xf61b43584b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1da2f45682d) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ce35c638c3)) (.fork (leaf 0xea19431825) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1722644a889) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c23646b899)) (.fork (leaf 0x1e61ec39833) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xbe15c0f817)) (.fork (leaf 0x1ea2d459895) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x2023045e8b9)) (.fork (leaf 0xfe17c2d857) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ee39c53867)) (.fork (leaf 0x1a224447889) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b235462895)) (.fork (leaf 0xe21bc3584f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023c460881)) (.fork (leaf 0x1622bc56831) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1da3746684d)) (.fork (leaf 0x1ce1bc33847) (leaf 0x12589a))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1e638c59873)) (.fork (leaf 0x16e2bc53827) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1021e434859) (leaf 0x10e615266))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xea1cc32863)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1822f45a8ad)) (.fork (leaf 0xfa1742d81d) (leaf 0x11a804))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1da39452865)) (.fork (leaf 0x15623c45883) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ae35469893)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1de2bc5582f) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ca19422825) (leaf 0x123816))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1be3746d85b)) (.fork (leaf 0xf21dc33857) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x1722dc1c837)) (.fork (leaf 0x17e2e45b897) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1aa334628c3)) (.fork (leaf 0xe619c32863) (leaf 0xc4581300))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1aa2d44a893) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ee3646b857)) (.fork (leaf 0x1021c43786d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16e2d4598a3) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x19e31c4784f)) (.fork (leaf 0xf21a433829) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1762b4558a3) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ba3546685d)) (.fork (leaf 0x1f61ec3585b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1de39c578a7)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1b616c2581b) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1da394718c5)) (.fork (leaf 0x15224444809) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e2344668c9)) (.fork (leaf 0xd618c2582b) (leaf 0xeadce252))) (.fork (.fork (leaf 0x10c14b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1622bc5388f) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b232463889)) (.fork (leaf 0xd219422825) (leaf 0x122814))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1c629451883) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f23646a899)) (.fork (leaf 0xfa1d439855) (leaf 0x105e04262))) (.fork (.fork (leaf 0xea15429815) (leaf 0xee19c1b827)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1c631c61883)) (.fork (leaf 0x10aa13) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e23a4738e5)) (.fork (leaf 0x13625449883) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfe1bc3584f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xc214427811) (leaf 0x5a034)) (.fork (leaf 0x1e22c457831) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xe21a433865) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1722c454889) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfe1ec3986b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x1de33c5788f)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(bitC h 36 0 5 (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1de39c71867)) (.fork (leaf 0x11218d) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfa1b43584d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x2023fc7b8df)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b633c6584b)) (.fork (leaf 0xee1bc34867) (leaf 0x124818))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ee3cc71873)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1f637c6d85b)) (.fork (leaf 0xfe1dc33837) (leaf 0x133836))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xde1ac2784b)) (.fork (leaf 0x1ee2dc53837) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x19e324638c3)) (.fork (leaf 0xe619431823) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1d239464869)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1ae31c4b857)) (.fork (leaf 0xea1cc29833) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xb615429813) (leaf 0x15222414809)) (.fork (leaf 0x1e62d459893) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1d21e434865) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1f23dc798b7)) (.fork (leaf 0x17a2b45582d) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x2023846f8dd)) (.fork (leaf 0x1021fc3d85f) (leaf 0x13683c))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x17e2ec5b8b3)) (leaf 0x17a2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x10d1e3)) (.fork (leaf 0x14624c41803) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1e234467891)) (.fork (leaf 0xf61bc3582b) (leaf 0x1298a2))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1101c7)) (.fork (leaf 0xda1a432825) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x10f1ed)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xba15429845) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1722d452895) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x19631461883)) (.fork (leaf 0xbe15c2781f) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1a228448889) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1aa3144a855)) (.fork (leaf 0xfe1bc35867) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x7)) (.fork (leaf 0x1822c457891) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x398370680ce18823026) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xae12423843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1d22a453889) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfa1ec3983b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x2023e440879)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(bitC h 48 1 0 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x10e1bd)) (.fork (leaf 0xba1542681d) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1d239c71867)) (.fork (leaf 0x19a2b44688b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b635469853)) (.fork (leaf 0xfa1b435865) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x110a1f)) (.fork (leaf 0x17e2bc4782f) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b6334658c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1f63d479873)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xee1cc33857) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xbe15c27847)) (.fork (leaf 0x1722dc53837) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ca334648c5)) (.fork (leaf 0xd619431843) (leaf 0xc658523e))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1d239c54869)) (.fork (leaf 0x10e195) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ae34c63897)) (.fork (leaf 0x1021c434831) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xae15429813) (leaf 0x14620c11803)) (.fork (leaf 0x1762d4598a3) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xe21a432829) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1762bc5588b) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1021f43d85d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x17e2ec578ab)) (leaf 0x17e2f45d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(bitC h 29 1 0 (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xba16c2a84d) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1da3a472865)) (.fork (leaf 0x1922a444809) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1a233448851)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1de2bc558a7) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1d232462889)) (.fork (leaf 0x1ca1b432845) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1fe3bc678af)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1101d9)) (.fork (leaf 0x1ea1d432855) (leaf 0x107607262))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1622b41882d)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1021842e851) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1d239c72869)) (.fork (leaf 0x1a626c49883) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1be3646b857)) (.fork (leaf 0xde19c2782f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xc214426849) (leaf 0x2102202402803004)) (.fork (leaf 0x1822c456891) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1a233c4784f)) (.fork (leaf 0x1d21a433865) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x15e2b4558a3) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xf61cc3583b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1822e45a8a9) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xc217c2d81f) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ce38c53867)) (.fork (leaf 0x19e2bc4788b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e636c698c3)) (.fork (leaf 0xfa1b43284d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x2023fc60881)) (.fork (leaf 0x1622bc568a9) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1da374688cd)) (.fork (leaf 0x1ce1dc34867) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x1f63cc71873)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xee1cc2b853)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ce35c648c7)) (.fork (leaf 0xe619c31843) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1e23b4668ad)) (.fork (leaf 0x13225c4a889) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1e61dc39853) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1e2344678cd)) (.fork (leaf 0x102169) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1da2f4588ad) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1e639c728e3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1da394668c5)) (leaf 0x1f62fc5d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1b617c2d853) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e639c718a3)) (.fork (leaf 0x14622c41803) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1c234467891)) (.fork (leaf 0xde1ac3184b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ce33c63847)) (.fork (leaf 0xea1b434865) (leaf 0x121892))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x1b22844c889) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f23646b899)) (.fork (leaf 0x1e61cc31833) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x4207c0e81b)) (.fork (leaf 0x17a2e45a895) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xbe16c2781f) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x16224446889) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1b23544a855)) (.fork (leaf 0xe21bc3384f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x5)) (.fork (leaf 0x1e22c4578a9) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1622a453889) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfa1ec3986b) (leaf 0x134838))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xf61cc35863)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x17a2d45683d)) (.fork (leaf 0xc21742a81d) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1de3a4738e3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xe21b43584d) (leaf 0x12b826))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1f636c5d87b)) (.fork (leaf 0x17e2bc5382f) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1b633c668cb)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ba36c6589b)) (.fork (leaf 0xfe1dc39867) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xba15426845)) (.fork (leaf 0x17e2e45b837) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ca354628c3)) (.fork (leaf 0xce19431823) (leaf 0x11f80e))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f23a473869)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1be35c69897)) (.fork (leaf 0x1021c437851) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xae15429843) (leaf 0x11620c05803)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1be33c4784f)) (.fork (leaf 0x1d21a433829) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1762b45582b) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x102a03) (leaf 0x11462126a))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1622bc568ab)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x108133) (leaf 0x1ca38c62865)) (.fork (leaf 0x15226444809) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1c234466891)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x12a824))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1622bc4782f) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1a232462889)) (.fork (leaf 0x1ca1a432825) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1de39c6786f)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1b23544c859)) (.fork (leaf 0xf21d432855) (leaf 0x106605262))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xde1ac1782b)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1c632c61883)) (.fork (leaf 0x1021842f851) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1d239c728c9)) (.fork (leaf 0x16625c49883) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xde1ac2782f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x6a054)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1be3446788f)) (.fork (leaf 0xd219c32849) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1d22e454889) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfe1ec3583b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1f22e45b899) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(bitC h 24 0 3 (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x10c15d) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ce38c638a7)) (.fork (leaf 0x19e2444788b) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e635c698c3)) (.fork (leaf 0xda1ac2682d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ba344668c5)) (.fork (leaf 0xde1a433827) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1b634c6589b)) (.fork (leaf 0xee19c2b837) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1a233c2884f)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ae33c648c7)) (.fork (leaf 0xd619c31843) (leaf 0x120810))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1e23b4728cd)) (.fork (leaf 0x10d197) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1e61d439833) (leaf 0x130830))) (.fork (.fork (leaf 0xe615429813) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1762dc59893) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1a233c668c9)) (.fork (leaf 0x1d21a432829) (leaf 0x128820))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x17a2c4568a5) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x2023846c8d1)) (.fork (leaf 0x1021fc3785f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1f63cc5d8b3)) (leaf 0x17e2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(bitC h 45 0 5 (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1b61ec2d853) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1da3a4728e3)) (.fork (leaf 0x18628c41803) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1a233c48851)) (.fork (leaf 0xf61ac3184b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x112a23)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x19231c62889)) (.fork (leaf 0xea1a432825) (leaf 0xced96242))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1e23bc678af)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1c23646a859)) (.fork (leaf 0xf21d439855) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x15a29416825)) (.fork (leaf 0x17a2d452895) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1c631461883)) (.fork (leaf 0x1be17c2b81f) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x340580a012223846010) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xde1ac3382f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xe214427849) (leaf 0x4e01c)) (.fork (leaf 0x1e22c457891) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1722a452889) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfa1ec3583b) (leaf 0x110619430))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x2023fc4087f)) (.fork (leaf 0x1822e45b8a9) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1ba1742a81d) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x19a2b44680d) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1e635469893)) (.fork (leaf 0xda1ac3282d) (leaf 0xf15db256))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x2023f47a8bd)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b633c658c3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ea3cc69873)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1be36c6985b)) (.fork (leaf 0xee1cc2b837) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xee19c2b847)) (.fork (leaf 0x1ee2e45b837) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ca354668c5)) (.fork (leaf 0x1c61ac32863) (leaf 0xc758723e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1ae2644b893) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1be35c4b857)) (.fork (leaf 0x1e61dc3a873) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xb615429843) (leaf 0x12222408809)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xf21a432849) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1da2b4558a5) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11562326a))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x17a2ec5a8b3)) (leaf 0x1f62f45d8ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xba16c2a81d) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1d239462865)) (.fork (leaf 0x13623445883) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ae354698c3)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x17e2bc5582f) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1d234464889)) (.fork (leaf 0x1ca1d432845) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x2023c4778d1)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f637c6e8db)) (.fork (leaf 0xf21dc39857) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1aa324628c3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1e23a4738a9)) (.fork (leaf 0x16a2644a893) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1b235c63857)) (.fork (leaf 0x10116f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2402803004003004)) (.fork (leaf 0x1622b448831) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1be33c6388f)) (.fork (leaf 0xe21a433829) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x15e2b45588b) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1f61ec3983b) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1ea3945a8a5)) (leaf 0x1822e45a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x118a2f)) (.fork (leaf 0xc217c2781f) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1ee39c638a7)) (.fork (leaf 0x12223c46889) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e636c69853)) (.fork (leaf 0xda1942682d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x2023e478881)) (.fork (leaf 0x1622bc56891) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ba3446684d)) (.fork (leaf 0x1ce1dc37867) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f63cc59873)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1f636c6585b)) (.fork (leaf 0x1021e43a869) (leaf 0x10de14266))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xd219c32863)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ce33c638c3)) (.fork (leaf 0xe61ac31843) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1722644b889) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61ec39863) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xba1540e815)) (.fork (leaf 0x1e62ec598a3) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1a233c66851)) (.fork (leaf 0xde1b43584b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1da2b45282d) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ce394718a3)) (.fork (leaf 0x2022043e879) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1de39c678c7)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1f62ec5583b)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e639c718c3)) (.fork (leaf 0x12622c41803) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1a233c64851)) (.fork (leaf 0xf61bc35863) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ce35c678c7)) (.fork (leaf 0xca18c22825) (leaf 0x121812))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1da3345686d)) (.fork (leaf 0x1b22644a889) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b235c64859)) (.fork (leaf 0xe618c29833) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xee15c1b817)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x2023045e8b1)) (.fork (leaf 0xbe16c2b81f) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x14224446889) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1b235462855)) (.fork (leaf 0xe21bc3582f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x20238460881)) (.fork (leaf 0x1822c4578a9) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ba3344684d)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x15229c52889) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xde1ac33863)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1ba1742d81d) (leaf 0xb4561234))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x15626c45883) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b6354698c3)) (.fork (leaf 0xe21b435865) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x17e2bc5388f) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x19e334658c3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x123896))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x16a2b4548a5) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ba36c6989b)) (.fork (leaf 0xf21dc2b837) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x20230440841)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ca334628c3)) (.fork (leaf 0xce19431843) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b235c4b857)) (.fork (leaf 0x1021c437869) (leaf 0x12f82e))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16e2d459893) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1de37c6784f)) (.fork (leaf 0x1d21a433849) (leaf 0x12789e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1762b45588b) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1f61ec3583b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1ee39c5b8a7)) (leaf 0x1f22e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x1da39471865)) (.fork (leaf 0x19224444809) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1a233464851)) (.fork (leaf 0xf61ac2582b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xa213425845) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17e2c45782f) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1d232463889)) (.fork (leaf 0x1ca1a432845) (leaf 0x122894))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1de39c678af)) (.fork (leaf 0x1c629c51883) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f23646a859)) (.fork (leaf 0xea1cc32855) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xda1ac1682b)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1a632c61883)) (.fork (leaf 0x1021842f85d) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f23a4738e5)) (.fork (leaf 0x13625c49883) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfe1bc3582f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x5d03a)) (.fork (leaf 0x1822c4568a9) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1be344678c7)) (.fork (leaf 0xf21a433865) (leaf 0x12689c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1d22c454889) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfe1ec3585b) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1ea3545a895)) (.fork (leaf 0x1722dc54839) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x10615d) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ee39c71867)) (.fork (leaf 0x15e2444788b) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b635c69893)) (.fork (leaf 0xfa1b43582d) (leaf 0x12c828))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x19a32c4684d)) (.fork (leaf 0xde1a433847) (leaf 0x124898))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ee3cc69873)) (.fork (leaf 0x16e2bc548a7) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1be36c4d85b)) (.fork (leaf 0xfe1dc2b837) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ce324638c3)) (.fork (leaf 0xe61ac33863) (leaf 0xc8589310))) (.fork (.fork (leaf 0x10613d) (leaf 0x1d239454869)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1e61d439853) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xe615429843) (leaf 0x19222424809)) (.fork (leaf 0x1762dc598a3) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1d21a432849) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1da2b45582d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x2023846f8d1)) (.fork (leaf 0x1021fc3d83f) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1ee3cc5b8b3)) (leaf 0x1f62f45d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1b616c2984b) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x10f1e3)) (.fork (leaf 0x18624c41803) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1e234467851)) (.fork (leaf 0xde1ac2582b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1181c7)) (.fork (leaf 0x1ca1b434865) (leaf 0xce595242))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c23646a899)) (.fork (leaf 0xf21d439865) (leaf 0x131832))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xda19416825)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1a631461883)) (.fork (leaf 0xfe17c2b81f) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1a22c448889) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xde1ac3384f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x87)) (.fork (leaf 0x1822c457831) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1622a452889) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xfa1ec3585b) (leaf 0x110619268))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x2023f44087d)) (.fork (leaf 0x1722dc5a839) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(bitC h 48 1 1 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(bitC h 34 1 5 (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xfa1742a81d) (leaf 0xb6565234))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1de3a4738c7)) (.fork (leaf 0x19a2b44888d) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e6354698c3)) (.fork (leaf 0xda1ac3284d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1de2bc4782f) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b63346588b)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ea3cc71873)) (.fork (leaf 0x16a2b452825) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1be36c6989b)) (.fork (leaf 0xee1cc33837) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xde19c27847)) (.fork (leaf 0x1ee2e45b897) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ca354648c5)) (.fork (leaf 0xd619431823) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1e23a4728c9)) (.fork (leaf 0x16e2644b893) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ee37c6b857)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x18620c21803)) (.fork (leaf 0x1762d459893) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1d21c434865) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ea3545a875)) (.fork (leaf 0x1762bc5582b) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1021f43d83d) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1722dc5a8b3)) (leaf 0x17a2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xfa1742d855) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x11e23445883) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1fe3ec798db)) (.fork (leaf 0x17e2bc5588f) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1b234464889)) (.fork (leaf 0xea19422825) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1de33c5786f)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1be3746d8d3)) (.fork (leaf 0xf21dc39867) (leaf 0x132834))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1622bc1882f)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x19a324628c3)) (.fork (leaf 0x1021842c821) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1b235c63897)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xe214426849) (leaf 0x610a212422843084)) (.fork (leaf 0x1e22c456891) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x19e32c4784f)) (.fork (leaf 0xe21a433849) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1762bc568ab) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ba36c6685d)) (.fork (leaf 0xf61cc2d83b) (leaf 0x13583a))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1da394568a5)) (leaf 0x1822e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17e2dc5783f)) (.fork (leaf 0xc217c2b81f) (leaf 0xba56d236))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e636c69893)) (.fork (leaf 0xfa1b43282d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x2023f478881)) (.fork (leaf 0x1822c4578ad) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ba3446688d)) (.fork (leaf 0x1ce1a433847) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1f636c6589b)) (.fork (leaf 0x106a0b) (leaf 0x10d613424))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x20238440861)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ae33c638c3)) (.fork (leaf 0xe619c31823) (leaf 0xca58d240))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1422644b889) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b235c6a899)) (.fork (leaf 0x1e61dc39833) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1e62dc59893) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1a233c66891)) (.fork (leaf 0xf61bc3686b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x15a2944682d) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ce394718c3)) (.fork (leaf 0x2022043f879) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1be35c678c7)) (leaf 0x1762cc5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1b617c2d84b) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3c43a8730e41c630851062)) (.fork (leaf 0x18622c41803) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1c234467851)) (.fork (leaf 0xf61bc3584b) (leaf 0x129822))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0xda1a432845) (leaf 0xcd593242))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x10e1ed)) (.fork (leaf 0x1b22e44c889) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1b235c4c859)) (.fork (leaf 0x1e61cc29833) (leaf 0x103e00260))) (.fork (.fork (leaf 0xb215429815) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x18e31461883)) (.fork (leaf 0xfe17c2d81f) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1a224446889) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ba3544a855)) (.fork (leaf 0xe21bc3382f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x85)) (.fork (leaf 0x1622bc54831) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x105145) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1722a453889) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x2023c440871)) (.fork (leaf 0x1722dc5a899) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 113 [114, 115, 117, 97, 81, 49] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0xc21742681d) (leaf 0xb5563234))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1d239c718c7)) (.fork (leaf 0x19a2444688b) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b635469893)) (.fork (leaf 0xe21b43582d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x10ea1b)) (.fork (leaf 0x15e29c4782f) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x19e3346588b)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f63746d85b)) (.fork (leaf 0xfe1dc39857) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xea1942a845)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1aa334648c5)) (.fork (leaf 0xe61ac32863) (leaf 0x11f88e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1d239c64869)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ee35c698c7)) (.fork (leaf 0x1021c434851) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x12620c09803)) (.fork (leaf 0x16e2d459833) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe21a432849) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1762bc558a3) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x104a07) (leaf 0x114621440))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x17a2ec568ab)) (leaf 0x1f22e45a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1822f45d8ad)) (.fork (leaf 0xc21742d81d) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1ca38c52865)) (.fork (leaf 0x19226444809) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e234466891)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xba13425845) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b232462889)) (.fork (leaf 0x1ca1d436865) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1de39c5786f)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0xfa1d432855) (leaf 0x106e06262))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xf61ac1d82b)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1c634c61883)) (.fork (leaf 0x1021842e859) (leaf 0x11e88c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1d239c728a9)) (.fork (leaf 0x1a625c49883) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1be3646b897)) (.fork (leaf 0xfe1bc3382f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x73066)) (.fork (leaf 0x1622b454831) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1be3446784f)) (.fork (leaf 0xd219c32829) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf61cc3585b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1722dc4c839) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x17e2ec5783f)) (.fork (leaf 0xc217c2d857) (leaf 0xb956b236))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ce38c63867)) (.fork (leaf 0x19e2bc4888f) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e635c69893)) (.fork (leaf 0xe21b43282d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x2023fc78881)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1a23346288d)) (.fork (leaf 0x1ce1bc34867) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1f636c6985b)) (.fork (leaf 0x1ee1dc33857) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb215c2a853)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ce33c648c7)) (.fork (leaf 0xd619c31823) (leaf 0x120890))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x117197) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1308b0))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xba1340e80d)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1c2344678cd)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x1288a0))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1622b45282d) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1021fc3783f) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1ba354668c5)) (leaf 0x17e2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1d239471865)) (.fork (leaf 0x13224444809) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1c2344668c9)) (.fork (leaf 0xf61ac3182b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x10314b) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1622bc5588f) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1a232463889)) (.fork (leaf 0x1ca1d434865) (leaf 0xcf597242))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x15629451883) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1b235464859)) (.fork (leaf 0xfa1d439865) (leaf 0x105603262))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xde19c17827)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x19631c61883)) (.fork (leaf 0xfe17c2781f) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x12e25449883) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1de1bc35867) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x5602c)) (.fork (leaf 0x1622bc48831) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1d22a452889) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x1da3345688d)) (.fork (leaf 0x1822e45b899) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1822fc5b8af)) (.fork (leaf 0xfa1742681d) (leaf 0x11b806))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1d239c638a7)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1b635c698c3)) (.fork (leaf 0x1da1b435865) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b633c6588b)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1f63dc79873)) (.fork (leaf 0x1111a5) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1f637c6d89b)) (.fork (leaf 0xfe1dc33857) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xda1ac2684b)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1aa33462845)) (.fork (leaf 0xe619431843) (leaf 0xc758730c))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ee35c63857)) (.fork (leaf 0x1e61ec3a873) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1322240c809)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf21a432829) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1da2f4568ab) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1021fc3d86f) (leaf 0x115623444))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1ea3cc5a8b3)) (leaf 0x17a2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xba16c2681d) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1d239452865)) (.fork (leaf 0x13623c45883) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x15e2ac4782f) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1d236464889)) (.fork (leaf 0x1ca1d432825) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x10210418821) (leaf 0x2023c4768b1)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1be3746d89b)) (.fork (leaf 0xf21dc39837) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xf61cc1d833)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1ca324628c3)) (.fork (leaf 0xd619c32863) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1e23a473869)) (.fork (leaf 0x1aa2644a893) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ee3646b897)) (.fork (leaf 0x108a0f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xc214426811) (leaf 0x640a813024043084)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1de33c6384f)) (.fork (leaf 0xf21a433849) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x15e2b45582b) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xf61ac2d83b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x17e2dc578a7)) (leaf 0x1f22e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x2023045f8b1)) (.fork (leaf 0xbe16c2b84f) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1ee39c63867)) (.fork (leaf 0x16224447889) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1aa34c4a855)) (.fork (leaf 0xe21bc35867) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x2023c470881)) (.fork (leaf 0x1e22c4578ad) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1da3446684d)) (.fork (leaf 0xde19c23827) (leaf 0x12581a))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1e638c69873)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1021e43a859) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xda1ac32863)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x19e31c61847)) (.fork (leaf 0xe61ac31823) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1da394668ad)) (.fork (leaf 0x1b22644b889) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1e61ec39853) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1e62ec59893) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1c2344678c9)) (.fork (leaf 0xda1ac3184b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17a2b44682d) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1e6394718c3)) (.fork (leaf 0x2022043c861) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1a233c668cb)) (leaf 0x1f62ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1be41204345927207321a1c1eb0b85096e12d8b52867711b412543399146218446342f785ee0bc40e5433183aa0b9443a88ee865f1294256806d09aa0742165c2fd05950c9e5a7862b0e7a1c32190cb010f690c6e0ef876f0d3a1a5218ccadd15890c4612d8b9f04a90c3e1f483e503a10c3658a8ad715022cba183c00916362a3c57b8b3485db20844118b6285d723ac5fe88ee85d32b2c6068ac685cf280c50281cc85cb23ec47a81d485c72d4c2ec820d034a0942170c62b11f6232a16fc4610b110b6e4bb82da85bb066c4a782db92f60752165c2f903950b1e3328b4d02020b16091812503a10b0e1c0837f0395066e4a5819b129d0af61b8836d03950aee5a68429010a03e2045cb4d0852022c07c42af86ea0dcc0e542ab9f923f62112c2251c510aa61128e26854f089471242a5844a388a151c2251c4104460888d3e8543044469e429f822234ea14ec1111a710a6e0888d36841308246984299841234ba14bc2091a590a561048d2a85270824694420b8416344a148c20b1a210a3e1058d0e851b082c686428b8416342a144c227197509fe1138cb884fb089c65b427b844e32d213bc1331931087e10f8c8884d7087c6434221844231ea114c22118f1084e635822904263172127c22918b105c65a4817080b32d2402c4045968a0112126c9c518062722125cb5715fa220c52142498146091e2248114848724c44f489c284831cdc5e88734846f0dec0e542358d6a1cd2118c7390d461c2a117c1dd0cc2249c32d422b9c76221471e42259c3a000470f421d9a2a1aac68b421b8f861f143e387c903aa245448b8b62804f0454013811a842b0214040420b9a0e077c68442099a4a1b0469341f19a2a2e3468b41ef9a82350c0cac1950dbe2d3a088cd3303c634d2005c00b19c633ca005c22b0222089c65e8219195e089464f821f191e08240f8820b042a086c0f7800b1fae3f5460f400b801630b20f7c1ef1875086e10d8c44842b0854629420b8416318a0f8c1f118e5082610e8c808223089c10c8133043e08846678cd1197e330465d8cab195a328464d8c8918f60444109820918b6317462b8c4b02723122088cc6b02223192115ccd319c108a61148c4703b23122114c2091895089e65881e1196508660998225193904ce11382290432084c1048c6d18de319c62d8c5d18ae312c0998c488453088463e4227843e322a112c2250442087463f4225843e3232110cc75000631da10fcc8303ba321210ec1f1043231c20f8c20b03e23182105c2150416314210ac21b042a310a10dc21b043a3f547e98c1c843b002c615421b83de30e210cc1f10426317a0f8c20b03e2313a105c2150416310210ac21504323f4c7e88c1a8433002c614421583de30da109c1f1041231320f8c20b03e230fa105c20b04263f447e78c188427002c613420b83de30d2104c1f1187a08241058fcd1f963052105c00b184508260f78c3083e307c41048fcf1f9a305a104c00b184907c661981ef969230ba005cb45184100260048bcd001507b60048bcb001507ae0048bc9001507a60048bc7001507960048bbb0015001e0048ba3001500160028b73000d078e0028b71000d07860028b6f000d000e0028b6d000d00060008b6b0005077e0008b69000507760008b67000507660008b65000507565a58b4716bd07465a48b4516b907365a38b4b16b5072e5a28b4916b106fe0058b41001106f60058b3d001106ee0058b3b001106e60058b37001106de595800a836b2c3c00541b3953e002a0d6c9f5001506ae44f80068347227400341a19136001a0cec899000d066e44b80068333224c003418b9122001a0c4c88d000d061642a80028307213c0014181907e002a0bfc6d5000d05f6369800682f71b3c00341798d9a001a0bbc6cb000d05d6364800682df1b1c003416b8d86001a0b4c687000d058e341800682bf1a04003415d8cfe001a0adc67d000d055633c800682a3194c001414b8ca2000a0a4c647000d051e3208006828b18fc00341438c46000a0a0c621000504fe30f80028273187400141338c36000a098c0070c320012097c0070c2e0012096c0070c2a0012090c0070c260012086c0070c220012083c0070c1e0012078c0030c1a0002076c0030c160002074c0030c120002073c0030c0e0002072c0030c0a0002071c0030c060002070c0090c02002a065c0090bfe002a063c0090bfa002a05bc0090bf6002a05ac5f7001102ce2fa8008816317bc00440af8b820022056c5bf001102ae2b280088153158c00440a78ac2002204ec45b0011026e1768004812b0ba4002409385ca0012043c2df000901fe16e800480fb0b6c002407b8556000203cc2a5000101de14f800880eb0a740044073852a0022038c291001101be0c0800480db05fc002406b82fa0012034c17b0009019e0bc800480cb052c0004063828e0002030c1430001017e05a800480bb02b4002405381560012026c07b0001012e03c8000807f01dc000403580ea0002018c071000900be0378004805b01b4002402b80d60012014c0690009009e0318004804b01840024023805a0002010c0250001007e0028023000d00760028021000d006e002801f000d0066002801d000d005e002801b000d005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xa5a135c1ef1a91093e127829d052a0a3468d424f83de351a114c27b093212741358229049e12fa2e9c043169917467bc84e51ef513a676e8edf08b213a22e5cb530326089a249c7390925171e5ab85a909c5125600084948b87077405080808b83135c21842ad80020ad423182ac8b7f0774042836901010cee22f833a8423081c108423184622d3a2decadb13fe2b122dcc3db175a0f722d8c3df17020f622cccb510f362f4c3cc43ad875a047218dca05063502e60f080b88987130c5ab45838f2e2d422c0c79516a115f63868b4e8af3000442c457783d22a822b9ca4516ad15c65268b5683d707ac589456f800a22822b6ca4316ad15ae5258b568ad307b42f640fd81fa2d32183c9ed060d05c6360817088bb000415641df800619320a6c1df029907960f2845c8acf078c36b456583ba020207bc0f7169904060808b4c81f303e45a640fb81f62d3207fc0ff1699158e0ec803285df001417744cd899a2d5a265c4cb16ad13262648b56839307245a741c383862d3a0e2c1c5169d071e0e38b4e8ac3077c34a455f8e122d3a26fc79316a1095e12b8b5284b309645a9431186222d4a26dc1dd0cb5002600485f8851f136c26f8b6084fb1f141b64043808618b45a74221851e088467f8cf719ea04ac5a6422184fa2d346698cd7044232fc0618cc08ab30a0412e41c183822d3a06bc301060a072a069c0d701a6072a2abcd750e8235da235c46b0395153e00485d50bf1151e0ec88a70c72189211ac7390469151628e8bb30a3512fe25f8c6887fb0ff47ce453787fa3e6a13ec27d19d9127624e8c9489331264652453190da27844a5452196a2198c5a887c70f2d144e436895286973a341a58e8e8a2337143e58dc68a1f14b4272845f0a39141676e897d1dbd140e46788cd14fe2d3c0218b4c8a031d3c0ff81d5000a074227fce0304a63802278cdd31b8a2e846e344eb9d1a23f474744e9931a2d8a273cb4d01f22e1407b44e5952a153c5ab44e385ae1332248c2e509220752267cad715a62d8a263c51d175e1452262c97912ea2d8a143c66504ff2d340808b7701f909de31488c684a70a1c5a9422796a6098c1e5421996a6098c129820b841e08340e542098d7e1cb20f8c4c716ad01ee0ec862480cb019403d81ca82671adc3e287b88223249c49181cc820b04645c0811e81bf0f9c1f18b60801707c426281110412087c691820b04fe09dc00581330432089c6818d0519a6041465f8cf51922037c5a64105993232b42678cbf19ea041465044cf997632a465c8ccd19ba338c677427784ee33246698cda84ff334c13f8cdd19e2002c68244c583de35320f8cd611abe13146a781f11aa1131610f8d1f05320a84148c1ef1a95087e14884c504fa33c410f827f19bd1316680827d19c633aa13ec21f19a6336a110c2131989087e10982771995084e13e84c5099e087c11084bf0425133e24e8c96898b126465344bf98ca18ec63340079c1e001c70844bb9c92001472544b99cae22c472c44b59e1e113478644ab9ede14bc7b8449f9f7207b47dd42899f8200247e1427f84ee33341448499043232aa13bc27f093e127413b449f893232a224ecc9116a2324c33241ef83de2d4a115ce3d04562d5c16c8e3a89371aa43c9449999420294651449783c2074224ac2d106020ab2249c6b50e65124643388ce891f1f1c3e282e4890f23fc243448d96a21aa45a88adb104a1e62245c79916a112263548798890f24140ea448396a22b743ca448196a205bc0b5879488b71e445a8420184022d8222ccedd1dbe264a11bc377046d021e1ea808707b5115e3838b4e832b06545a944558a4a14c45b0425196a6080c0d285df05020942229c4d509ae0742227c0c50192072a223c47f08fa072a21ec9131232075221cc86d13aa249456c894a886f164c2338588886b3d4c52c8f548867263c4ca81d48863055c1ac442d89ae055c25444278a3a2ec428b441989ae055c255441796a60a0c0c3831088272d5c16784d5099a2e3c263440d93ca27b45b14409859e0fcc1eb440588da145a11ccdc50472371a201c75b0eb22d8a1a2c93b06890ffe45481cc87fb3e5c7cc8ade87f71afc5ab43f594b629845b143ed9af636421f5c4730a9614521e7ca97078d0f364418a9306a90f2e1298b528793291c5fe8a4a878f14545df8518872f152c1cb43c39f0607a47c243c1973a094a1dfc281023d0ef645289ca87773b741f58ede876f3d4c7aa8a6714d207521dac1d50767219c4a943b1907604621d7caf115f60d7a1d6cb7f02310ea67588ec4874f3c640f28f1a87373e8c1cd43a585ca23321bac3751f590e6e1ba8faa86371b6435d831a842308441cd8b50873b2bfc35b8a4287371f143df439788be14520bbcb4f0e0e05dc382439187222d5a0cecb5710ee06741c8ca45182629221c7c73b0e690e2e39d873f16c50e1e0f4838687133d4c26c8f54870f148c268853f0ad50e1654d8514870723c45e888ee86fb26145b143759f4e07ac7d443738d7e290a1b8caff0d7e1ed21a6c8a506990dbe5a9820706a50db63df8bf30f6d0dae54184670a2d0d863968be50e5d0d7e47b88f916c50d764428b5686b72d3c3828be50e050d662548ba7095508ce6e282331b8d0d564748bff11cd095612a8b5286a709445a9435189922eb4265434d926227a44e643478dde) (ReplayFast.packedGroup 6 0x57e0b4815f129d1c165a886a31042122a0b1c95302c6252a381c6b304f91bee430857889a72d5c2d084d303e11be643781488def080c10281ca8deb09e412a46eb91d62fec47646e98c562a0c346418796a6098c0c3825486632f4419846cf96a21f1436746e79aea1d1c6bb469996ae3d0c1c4861f1e963d6c34c46e59e02278478146e39c5621bc716469589a61a52370c26704c22d8234bc6970ac105160a287348d37185c32186191df2186c154869a8dbf02941ea46c78f861b1a36dc867119e06844a946d783aa124443386d5979e2332335c7c50cd51b4e3548b4e8913098c5a7826909122d42368c66501f11b3e5a8826904c6122c3518b4e8d9b15840e646cb82f6122a364c1d505b621d44b946c78f922d8a362ced51dd1020e04185648d870c0c33b46bd96a60a0c0cf835286df0a041b746af85ca0754356c87511e11a865ec84568d37187c79686991e723d2c7ad46998c4e12d41ba85f505220e6c1504417882e2d4a34ac4d116c1105e13184168423081c3418bd504211a4e3e381d48d231b6436e81cc8d1f36946dc468d91922fdc465468b8cc2136a33cc54d0cf11a2633189548d0f1f1c33787ba8d0b21840e646838d661f143de468182fe05d43de43b590da05264638149119d0b7616e82db0cc60ed233fc1930cfb14b4213467b90da2ba44a54679833e145233bc19f0aaa145213acb5304c209d412b42118d66084233ac6630ca919ce26f815f091514c657485308cd71adc3de466985b225bc1ea41c9969e070c5c581c88ccf13942a588e68cbf06940d382368cbb2a4c104465b90be21c42bc46598886030420a43c987922d5a03dc62900f5119623284630395195e3308ae90cab21b4320465383aa0b9443b88f08ca31a9c2c0464f94aa295c0ea446b88d211aa159c2b308b9193616a845c88f70adc22e447988f611e40e5464b81b2110c20a46498a561012323c3090616072a322c9ff140207320c2c76516a1060e0c181850ad9190e7748eeb07763b447598ebc85730adc15c864193aa252a186cb5709a6168426641ed93b207b4411830c8c7f2d340808b7d01f518f65ab85b502da130a31acf331e9118c67998f44854f3ca478282a68c5f3b84779462d852e3b4a2f9ceb91da517c675c8ecc8bdf3a4c75445ed800e39f22f5ce691cf912e67348e8285470a8c25c45e99b9637822f3cdcb1bcd179624f8db48bc336846da45dd9b4236ea14dc29b1b2107be0f78d6c8bb735546b645bb83de359a280cd551acd13fe25d85f31dc512ee14b85f11d9d0a5e14b85ef1d750a5e13d85ed1d5509ee11584ff1d2908ae00384bb1cfd001e115827b052e001c719422b845639aa13dc4f904f617ac6fc44f989f217a46f144f98956179c6e644ab893e17846db449f893e17746d1449f8536176c6c9429b85260a6c6be429383de0a4c6b4421583ba004c157821483df0a2c0f78d568067003c00681d900aa0bdc019408183ba03140428205010111463a381f70a010ff641181ed13be2a045738b2e80931144024408f8b76023a127c5e509f1011e2f280468427084c673824f095633f2145c2130516127c67443c387860ff225fc4bf07f917de1e185f68c4f12fc2fb46259ea23d82311cf4f1ec118867a88f5e8c3f3d3c7af461d9e5e3cfa30dcf2f1e79186677e84988c2f3b6c77746159db23bba309cedb1dd9184676c8eec8c1f3ac4763460d9d123a7a305ce8b1d3d18267458ea08c0f0a9473a42259bda0892302cdef0449180e6e18dd68c0337046eb45ff9b8637622fecd991b59002e0058d888bf7002c6c342138bf6084c66345fb99863362144cfb105110a867d7828885333ec47da42919f5e3ed210fc21f1ae109ae10f8d6e8017087c0058d72844309ac6ac421f8bf60a4415082990442087c69045fb84d635722fcc26b1ab50a267d9828886eb3e941ba43fd9f2a0ff22fbcf9307f914de7c885368beb3e3c29b43c39eda0f0a25fcf6b078512d67b384be893b3d9424e44999e161262154cf0905510e9e78383a7096a3c4a1d3c3a71e3d17ce76585f19d6e17be75385ed9d2213fe73d84bb8456399a152ce3905490a7e71b829e853b38d414e44b99c620a5a115c007097212ec717822b1c7d12ee25d8e4c897312e472d42259bfe089214acdfd05290a366fd828c854737dc13d40078bd60a8c0038df509fe3812003c0071c2517ae6ef85e99b92179e6d985e19b3e17766c785db9af20a6e6b2829383de354a145ccfb049d07be25581ef05360a4c68c8cf9051507be0f78d448957339424fccc319a908a662b822885573154114428985560a2424f8fbe85130a247e342ab855612ac24f8fbc89570a247e243c387863e042558f7687870f0c7c544bf897e3dfc2558f74897f0f0c7c4449d893a3df42558f72893b0f0c7c34499893212d478b4499874e3c8a154c2a9096a3c52154c3a71e410a9e15384b51e210a9e1d38f1c854b0a94153822b1c8d0a9e25d8e54854b12e4731429f853e0a941158e44854b12ec729429f8972398214ec29d053e08ac721429f8976394214ec4b91cbd0a5e14b829d0456390214ec4bb1c9d0a5e25c8e5c844b089414b84ff1c190a5e0038e1a852b0aa414a84ff1c150a560038e18851b0a9c14684ff1c110a360038e1684f70a9413d84ff1c0d09ee0038e1484d709ac14f82211a3a))) (q (ReplayFast.packedGroup 6 0x19945a2808c8bb717e42ed48598bc62b2242bc0970235215612982810f2d214e57e8acc822f04745c4811690a32b74564484f88ea11dc0e5484d888e1172425c86d15d22552424c47316ad211e57e82e8908b0b2c421c52b0a2d11e677c82a885a711e4169484195ba2b1a38bc73d0e651ac62b487168d2f1ac434b45ab840e16aa07bc0ff170e03da238c46f08e2072a09ecb51027a137a134cb51104a1aa409e8268907f111420a40d181a203540e540c381862d3241ec6190c3520ee21a8b5685270a4c3f683ed03ce358a41bc11b16f6047a41acee510671fac77a83a68e771cf439d483187120edc5ab482d9d1a23f474747bb9d1a2ed4747462f8c5e0a9a1ffc8ab07fd1ab64f486ac8f731eec5ef87b890572bac5a8445b8502046a07ec0fd169904f65f5845a826f1a5409b813d08a5025604a81d0905336c42888db91b9d0a2e5ab854d09922eb42654239969a334c1454233847208cc5b048278e721acc39a477b96a21f1436943218ce21dec1904823925e24cc0e644db926619c426d481f834e003417e8039102d0a3e0938129051e0b12278cdd509e236c46dc481d86ce16b421b481b84b22e1c1a9481985a20d9423d47ab924a1eaa326c4750c99205e0e5844f0ac51b7622680268a8f1b742a346ab81a215920fecb4f04c6070a0fcc1f903fa2d820acc1590d562d3a2b2c09f0ac9205605d80bd0395053626c84f316ae0744533814c90271fa479c44cb96ae15342654811822a2e1408b480f85b216c2406c3db17520f62405c2bf03a1202602883ac90072d3c29a8802900f11341ea480580060fcc0e84803808207020f8cadd09bd053600181d480db2d5c0b0814d00da07c2400c8810af11ffe4f483cc804b0094082424b9526092a3fec2530f79063e0b0818f02991fee3fc8027010e07420d0c4eb1d2d05264678149034207523fcc1230132046a3fbc0f900ba03ea3facb530bbe03343b5478b86c6033421f878a83ff35d46bb81f703fe07423f9c0a307a91fc60e0806903851e7e093812916c10ace1b282d505651b9604d81d08d3702842df45bb8bc61764562419183220702145c78d05150a6e0f181d4845308746b18b4d0452334c2dd83ed0f260a6a2e8c5d10dca1e7c74e8eaf1d2e1a6a34cc5d10d3112fe2e884be8c331b9430c42a78f3e1b94153449d8ba212721d3c6e5074d17e610e85f885471b8c1514007843a1b8c3cd80071d050a76371829c853f1b8c14f46078dc6181a135c21d04d5088610e822083df1e6c10e81ee843f087410f42978f361b8c10e82971d9908ae10e86e30f3608aa2f6c79b043a1b8c2f645e5843a1e6c2f244ab843a1e6c25544bb8f361b8c10e84ba84f71e6c10e86e304f63aa23f7c79b043a16ea27cc21d0f3613e23f6c21d0f360a6a149c21d0f360a4a145c21d0f360a2a109c21d0f36084a24fc21d0f36127c6dd45fd801617f2316c21d0dc61e6c31646278ba2189a1e1c5d1078517de2e885f6896b174425a461d8f3e187230dc79f0c350aa637282a889331b9477f84988fd71e7c79547e98f3e3cb23f3cb4d024a00ec08047e582da05323f1c1cb046e1f8616a83d48fbb070401581c68fb7117c5ab47d9834a069c0e547d78a362e5c28f41198892046c08c809f00aa072a1aecb4f04c6064c0e042d985b20d7207ec0ff16ea03f23eac87d0df51f4e4a68bf7129d1d6657f8ad90eb11f46060811a8f9f2d3c2be8bdb08ad19963328b508f9b2bfc35f87bc8f6f2d4c14080bf04ad1ece3cd821d0526155c1f647b18a6a064c28cc517178614623d7cb5304c6064c12d47ab93aa27123ccc3750bea0e6c3cc47978f6e2fac3da47679146229c0e645fb8ece2d42005c21d0bf61eac6b187a10f2e002a3d5c26b00151e860f38d4e8f3f3c942368f26843b345468b879f043a2d423cfc159169d1e6e1148b4c8f333edc14447978442087a3cacb53017e0a0c0c347938aae35423c8cb5705ae0aae2a584c284d309a415584de8f0706443c14395872a0e3407c478f96a21f1c36981550f751096212842b16c1105e5a980bf082d0f9616783e50b611e3667b812b19e906660cc856a8f17107420a414b829604e40e640cf819e03344e2478985ae10fc1ef46f993aa1be23c3c0550f0700dc2b14781960216dc1ef465196a21f14328477f96a21f14353848a8efb220c5274583969e29fc354835a82f3137c0bc858285a70b4c22e44038806077a3bbc45306a106660cc856c8eeb16743b647738f961b4a3b6c58b0b111dae5a98263032609523b4c1930ebf14b428b475d8e721acc12046d785ca1b5a34dcead1d863b5434d475b85ca075443488ce8eb327e4563475795fe19aa36ac6d5119d1d5627288ea8dd323ec374434f869e07422d5c5ab0b111d4e5a787390d4608c45e7857c8e771ce40ea472b96ae059426b83508e531a542ca83428e4f2d443e386630da51c8e5a888210f861662390c5970ad11b4e5a8858117b2160a109ccd304250aae13186d316a108a6155804304511c7e7368e808e3b03f401480f883cf35d40f38d768e373b741fc8ede8e3300ec0e447178d2a12b238acf351e8d1c4e05181148e232d440af86630905082614882a0828b082435f81448e1f35d43a78d768e1b36746d2470b823a021c162470985060952383c1690f7d10ce76e84331dbd05a60ae8155129d) (q (ReplayFast.packedGroup 6 0x1f4a4b4c6db03a9126e5a88ae909351cc66e287cb1b8d01c61a98071079512ee5ef8730843b087425d8ec90a0a18ba4b3c28101b20d4a35cc379083e19622b0c6b90ac109ee25684a9105609ea2becb4f0e721a8c2be43f587ea15da09ec13d16a125863cf8104827b2ba4354813c92b3358c4ac495f8eca2d424acc7ef12b1256e38d81d107e73b741f98ede92b30fb43c98292900b3b7476f871b100a10ca4abc7470e9e07522b8cb570c9e15c41e488770d6e07524a7c6b707911db656e8b508b3f167c3b6492d8bda17ba494c15306b9243676e83ef1dbd2406172889a90ff299c0ea46f5923627a44e5425f96a6097c37a47e98c5e08743cdc3bb1d651b8e3e387c50d8e24040ea4699858612522fac5f5073513fe2c5858f16c1016631d8058854f24b41d38698841324b443f8208852724a44868292843b21fc48689290fd20a9c371879b043a13fc77945d190fe24b42e84229921a24a411447b3925224343d9494d925a1a622f7c87f0bdd001e494890d0fd2001a307c87f0c1d0ea643f83a883df24340f7429790fe243449487e9052d17b648689290bd9179648689290bc912ae4868929095512ee43f8929121a1fa425d47ef921a1fba27cc90d125213e23f6c90d12521fb2109c90d04250fb649483ec893f24a4486849e8bfb24a42fe400b9252002c6cc8dae8c5b21fc494890d0fd218b21bac92d06e90e6e496839a928b21fc756493f9252365a49ec9291b291a4e43f8eae89bf1f14349427b82b2137a115c92910fe243411585ef126a09ea3ccc92d0bee1e622f3c5e70519017e5a78041169e054c29e81c0805f017c0178094926f21b44824851924a214249ac7bb1cf124b64968b571f3e2c2c7d0492d9f3e16dc7d044f19b7e13c2365c17f0d9524a66c585fb1b1900b601681d0922721dc48948ad90263d2a411c8ad115e0732097c12f0242193c533852b1045248e5a9828101a2095a48cc429123117a62f482a2923b0b0448e408181420da4040491d8b2612b22e1c1cb089e0b0c2e14919807a0c9248bc46b0fb2145a48aca9310ee22bc489c63911d9208e2c982c108ce12b212ec2810326098c05f85d904b915e60e688230af108e611c890d997e030c660490b8e9a3a12483c4670bb219fa482c9d512a5240e29584670fad23be2da80a307ae0b6416782d7058a23bc47648d5813223520c8cb4f006e064214dc3f3131e0a6a477c63b023923760218041119900ee5a6812500751fce2da87f29017202c18788dd03a123a61f480990b71237622982ee91b7028c46148d9851a373c6f248d587f216e22bfc5870afe0f2a469c365039523161b388c091870f545db83d691830c3c1f283db0132074245fc02f022d22f60a984a4851b1fa414642a38fd20a8a14ac7e9052918163f48604844b1fa4112422b8fd208aa2f6c7e90bd909ee3f4827a9177164c23084ac916f0b5c1c148b595ba252a232c1cb02a60d6214dc29b03a10d66232845306b11d562a58754916702fc095811a85930b2422e48a787b60f6422682d911e122860668b4c8b2316442b4489f8146116a01dcb4d007618fa44ec45f0a5a146a029c3df00a60f5244dc2eb0c6e194a44ccadd123e2b1a18cc9250631225e5a7804106b922562828ec88e1b374c27885110e19224e12a83c10ff9224638d84330006114a248c2e5092218ac34647178c6e1c5a447c5350326145a446c8af0c72239a25bcb570ada303c2b944359e8212dc7a142098fd23d045ab85dd1b9e37941468e6d1d023a5c7568ebd1da23b9441983a71e9618942f085e9054617ac2f785f10c5e3cdc7a38f5d096a0f0c1ba8209073614dc24e8f571eb210d4798863090f33d4c7aa8a6910f105660ac8b508d9b2d44330877109bd1a7e4ea83bc855718dc39e873080cf2d5c155854b00ce1332155c2ab16ad03a607280e90db21a7c35c86cc877b27a41de4097812e20da445c76f0ee2073221ece8d087a3a3a444c6a30f8a1ce42b3488784c62d3c57482688fd337cc1378df0843f1fa410f88851ad5087e10f8d82910b35d46bb8b9b1ac521fe7528ea3125121e67a9814d1ea921ce5a88adb09bd1b3632286cc832f065c3c34871969a10a402084e6902b205410a486b96a22b743b286d28e03110c01346fd8dfa1c0426f41e79aa2176c5a78d7f1b02079c6b1850087832d4c1e0825486df0dbc5a9485f90c204442bc485d95fe1d9433586930f79216e7728ee70a0a3b242f8437d93020df2361c9250d8509665a983cb17120962361cad90c39180e2ef86c28bff180c2ff8dc51b8e36f45d08db0904b2d4456d86729033081c3db461d958a2fcc566461b8bc60f2a015c4a9038e070401584528c33186430e44998932187214ec4990c350a36146829c84d709ac6c147e9843e361230ec7e90c390e9e3f48f3a854b0e9c7708ef6853f0a7c37182a51ced1fae14f8e728e9b0a7c73843a7874e1faa154cefb05511d26219874d0e9213a2137c81904de2d3240ccb4f104a2d42169c01505a5084606b81cb08d620620c7c5fb0421053e0a7818e8227044c010810b0c7d1e1e05e87868fb72a6c54987db0a3d1f5645187d48cd316dc334446388c60b5423d4215801a0852159c2f908ea0aca2a3c6290a8d053627a814c856f11a41b282b70929206e40d8b528f0703243c140db840a036c1bd85c2811b) (ReplayFast.packedGroup 6 0x864107820d08fa0eb2089c4e516a2152c5a789e1169a08740fb84bd0982152429f8ae910da06dc08984fd0e1d06de4ea8b510cf61994574867510da207c5a78b4d16a6098c2a589e1043a07dc25e84c1114a2f0c2728259017e17ec106876b0fce094c4bb874309fa06dc2268a07006e237416188fb0c491d0e3b48b528e1f2d4c1318259017e1dac12f825312ee0d9c2d880df07321642312c29b0b6106de12986bf16a2273448086a70f8a295c3bf86830ace06dc51f8af3160a1d0c1af8382843b064c5a941f79e86152c7788b4d09ca278450b8f63043a2d3c5a982631bba22942758e7916a214445748d9b1b6235441108d631ad627544368259017e083c106876b0596094c73289770b520d9c11c85011032369441489831cda3a044d58ce31d9213ac6a88221043e36a46de8dd307f21d347428e9b127a3b5432183bb0016180414f860d0c1e184423c849907ca1e345a782631ac6334c11485e10bd217ac2f7879b10660e9c7a586250e1e18bc14b8d751aee17440fb88f511ba27fa10ecddd16a214445748d9b1b6235441108d631ad621b4759881f0cea334c11c850110323694414898309d639e46a88221043e36a46de8dd31bba0fe43f58e851d36229c0058601053e18341d48b4f16a6098c4528ef10f1a096405f820f041a1dac16582531cca39b474089ab1d7a3b5c30b88171d92190c76884790932338c10e4a17969e2f0c4f0852d0a2d282e10682ca94130c7c18e84e6940f19941918101021210224bbc8a513aa27a40c7868989f219364bd868889f30b9432686ae843b358c6a88b4f052613e42f088330bd20e9c2f58f4b0bde189410e870e902f25dc0c782e503aa193631b86ea8227044c5e189e10a2d044e5a78b4d16a6098c4f0886d0c9a271c29788a513aa268c12c820f041a082c089881693ff02fc1f282c50a61254631b82dc87b717744d9438d81762542150c38d07320f6a148c291054124fe5ab86bf127d27f635a857293ef1efc5ea86828e8b1d0c3a28b6293eb18ec39949f3842614024f8ce8513d73a6c453470f9e6e3d1c7ae84b507860a4438782a08fc33a1474d860f0c223a0445389ab1daa1f824c9cb511b3614444c9470f873612741c48f56843b17c410e870f0c5d278e1b380df07b527862ec8b528a63040407d863f0cca14c24a8c09f023924fe5ab8b09110612da3ccc63b0e5d0c8e3f882c6850f24f43cc409d90da19ec40f8287058e1b44093828f013a0b3c19182ee920b3b5c77441fb9aea07ec6bb485f83c60b1240fc9d5120a20565e9895088a311446ba47798026005440a4693915203c442f40e981e21de407446058022003c40f429f8c0a0a7a112c225053d181e302860686eb0894303429986ea0a62148c3750521183e349860e927b1a4c76148a78d263b02135c26b127d087e10f893e852b37ac14a48199b0224f22dbc5b716162d5a2e1c6f70b851f9640688a68d4b1a945a7425d840e097236cc81916a509c623685e30a3902f61378270806702f401946978db21a5a1a8c35116ad053e23b814e88c70d9423144ef82b21f92276c4ed09de0b123e8c79f0fa1202609288088d1719c4345497d92fa3d4a4efca5f1ea92776337897293b323ec31b88f293af0fb42ee4945911622620e2c1c716ea07120f3c1e71279063674c894480bf2d3c131818d00bd26ce2888dce82bb05744aa409d813a26ca4e9c0a50b711c3e373870f08650e062248380931f219c4c7890493a318dc39944a7895a2e2c25349c98bde216a4cac9d113ca2732240c663132a1f4a0bfc82b0b26252a0bdcb5115ba12042b5817b02fe120a475c63b11d5125e7a98f55076e13d42798496866b0cd422e49c796a6206c18880c9041508264ad8208938b00d407c49c3874e3d2a4dfc3ed0411128e2548bc1094526e616c88c2936f2d4c2278226834306844a249b596a6033411343ef9dba3b7c1f789b387ee2d82372c36301be16e209dc13b026d12c625984b109ae1b923f0cee91d7a11e47688499106a0a9a1fccde905290a6e1fc829a812b16a40e582c30fc100c60188094935b35fc49e499f8502096a1c0c381133d11462288d7685a70b0c16981ca93573a5c4a249a9808207f24d2c50107d9268e0218041118d08be3b1822e83f33b7476f895b07ee0fbc0fc499f813e0f524bec97d1ea9034e0698564933b0fb46d3499987da178229bcedd1dbe1c6c14d439b8a6e0e6a4cbce6f1d010a6e4ca829a932717842f4498b906626267368ee51d02261e76889579d2e251475e45d19aea35dc0ff81e112ad0a367648dbd0e1a37a414a874d1b72373c3058e851bca3a6c14686931cda183c74085d0930b3b4441a49839bca0a324c0c3ed1b4e36e2372c3df00a61b92168c2d107a91e6676a86170c8620f423c861f10263d2c7ad84b50f311176168845c89f335445a78ee510b61c6c1f985ef03fe17ac151c4f9054525f627984f503a1201e4368ad902c51a9639c86a50abd19361bf864c8f373afc768885b0f363b9234cc6a30b3102ce16c880680ff028c03f810501661e7a1d6c699039500ce01c803280ff0eb403f881092df028c408407f816a1e7a017c44d13d2046c162802f00fe0f5a2f6c5ed045617bc1a58e648e0f1f1c383418b8bd617ba0c4c18b0312254a4b6cb510cc6057c36947618ec21d8c0e6496b92f6)))) (q (q (ReplayFast.packedGroup 6 0xa9c1528cd30a22101c43688a513aa10740668b4f04c60d8c73284eb1cf23b246b18db11aa21c84671878d04f223a401d82970dca037c08e81ff02120b3c177863f11fa140a0a6c52d0ed21c84184830b080e0d8c13c88e900761b94025846480232d3c5a980110f6200ac5a6401180222d32015c31f063a2d3c29a8b5304c6225c05f85cb00c20b2c01a80f880232d3c2968b4f16a639947b181931bba2f0c0078d510442358c6b5851712ee05345e18b4f16a6064c2a582631cca3acc2758ddd1cf2003c7c68ec91ac61fd4066825312be2d446cd8011169e2d4c0c980cd16a22b744af87f504a62f0c4bb826310da27542058401080e10e449b86750cca1b4438e88dd04120b92008c40b0802101c0af8f311b623544110821f0016144430083750c1a0ea46d48dbd1ba60fe43a68e851d36229c76a86151ad6066c5a7842d12be1c6c4ad880500561c743e28010833708e47748501053a20644a68da5102620a415489831311053677882390a02206405f876b12be1db45a8825313aa152c2758e791f1a1394764814d0d7e13041b884bd0eae2bfc38380a512022b1c2268a3713a60f5a0a6cd510442087c0058dab0bfe0dd43068db11b7a1c341fc874d169e366c2888eb307523a1474d88a71daa18546d88da51052260c7368e810fc226ac76e83f31d7a190c4c785d11da211e41f68499054e17840a6415f89820dc425e86de829b17a441985eb1391047620584070961032604f85b8816b0a6414440b381320472057c5ad05861622039c0731699026e184896a80e7003c4f08b4f0f2900460ac8482801f003c4f08b4f16a6064c2c3825904c62d32007cb4f16a6064c4ea80b308ce14b427289e1001e004403983ad169901ce4f488a50a5a2d444ea807316a62d444508b4d0b961dac2fd8253031e1d3a039c9cb0186026c0398b4c8137119c5a88add0a9613943c384f90b26198c3e384a502b21d942c040118a2e109c4f4809a801f2d3c4f0800f00222d3c05783ad169902be05989dd169e003c5a886b30f8a22944f089d5169a16a45a9819308ce098c05f82590ed617ec12987bd0f7e02945578575139a129c22684b307a9004600883ad1699026e4588b5711062c2435f856d013602bc5a98b51114201cc5a640af9572273204dc9d90cf613e2039cb530b961dac129818e80232d345a88b4f16a6098c0c98b57017e09643b585fb04a61d5a007cb4f16a6064c296846709ca27840078517084e00440398207103901ce5a780b308ce14b44f084e5001e2d4c0c98517084e00442c984a502ae129c5a88b4d16ae02a42338b53032614b421385171162139413180bf04b21dac2fd8253016a156c2ae824f0af60dc43e680a50f8e123c3f280af01360fa40a6401191622d5c4ea8b4f16a21db45a6876515fe1afc5a9819304c602fc12c88930ed615ec0af848f10aa226c052844d0fca00441ea40538e3618ba008c2d913a5003e5a780b308ce14b42d4854916a6064c4f08b4d04c608740078011006e03240c889b7138e07f40ac85fb00e6014c2c988bb09660cbc2d84053969e2d4c0c9826313c202cc2968b5115ba2754029871103aa0014191819a843b16a42a48b530326119c2968263043a164c45d84b3017e16c412f832e843b2d4456e89d504390cbe1f183990d6108765a982630b52064c2968b5100a602fc10c82d50b62263c24081d480a7152c45285a908ce139408380030c6e23ec10e88ed089a0b6402982590aea0cba4eecb4f16a6064c4f089dd06120c2c4b58b4c93bb2d3c5a984670ed11d3e272854b114a27a427c8b010d0d13de3a7872e829b053427b49d3914a263c24081d50acb0b942b249bf8ed2083c5054787902e0b943c349779162145a38ccb4f12b607e438c496b96a6082c4da45e78a22179a14ac295053d120e332848292a30a6c2dc483f8d0e13e240bc66312d51e1e37589d512a11d0e0b1814912a51c3e18480d30c8d0876172821c816702cc5a689e10f2a2d3a344cee5055119ee16d89dc8c4b030441f46178fd63a122c8cee7055102ce5a78b4d01660eb22b2c63711d90eb612e8b5284db09b42c842098d66082210ec54b0eaa0e0c31b818903a9082647d848f0536274c3df41f793d21a240dbc6b30f8a27da059c0b316a22d344f08b4f16a6064c4da820f041a191c0fb87f482bb11fc223811385861592059c11316a22d344ea81b7114a139449f8367169e2d4c131819316ae1afc574886d13c202fc12c876b0bf6094c0598bb1075902ce0ae80b2836f37740898ef116a214445748d9b1b622d346a882211ac635ac4ea84e513c23acc33d86750472140440c8da51052260c49f8ec904122d3c5d881b6841313ac6a88221043e36a46de8dd31bba0fe43f58e791d0a3a6c453800b0c020a7c30583a91daa185c4528d631ad608e428088191b4a19945a78b5304c6064c7b189d510da1e3405f82590ed61f9c107820d043a13f41658e651cda3a044d5864308f2126410481e30dce256c4df420985ca237467187f104520822059c2530bf62d5c35f8aff06e21d5c2bd84b7014a02cc480415d8cc61f1c0ae41f7841e02fc13181930ed207dc223415d82ba1efa1d6cb5304c6064c3c380bf04b20864107820d08fa0eb210ec0bf04c6064c0fb84470ed107de01b8563021614c20dbcb5304c6064c3c380bf04b2) (q (ReplayFast.packedGroup 6 0x6c626f87b8835f06c40d780f88f3721bc36a42ad85021bdc1a9428d810a1aaa139c2d5055902f65a785350519023e05e808f04e51e1e56d8ac68ef321340e5476d97e61eb4245449b89362d423a7c52f0a2d1c860ca85168e1b11f423f8585136d1c1e6b18b4f1a9e155c4d246f98a7e15243cf46e590c62002371c76515fe0ba208dc1290876046a166cb57059a074225bcb57152612da36fc5d916a51ae624f898282cb2d5c0e8845302c91ac677388328d0307a406f41f183e22d42260cb4d0fe20b1431f40fd811203f2048c0d70981020e04880828cf714b445e40b3824602ca32bc09f0ef1190e5a88ae90d9a19122f7cb4f0a5a24a21abc8a50921086e1ab890f0435125623e84948bcf36946df870c8b632d5c549893e87d30d9416a85b081730fa404c812301710ee616083b88bcb176442c449f847217e46b589ad1b4e127c4d98b508ba70b543f945d1883a18922d3c665010a1f4a2c3c4ab0bcd07160e28b4e8adb11b42338ac68ad7338c3c687ee8abb117c2a6851c833739940cd455b924e195a211c423169914ee5a88661027907fe0ff8557169d14260528114805b07243f8802c844f17ec11344fd8a761c8227dcb5115b616020f5c4cf03d50d5e363891104350a2653f8288859b114c16684cc869f0d5c1a7420986ee0822265c3a90c2113060cb81ca8937198424d44bd8d8e1e72088c1110e8512d648d8ae312f224da259c73d0abd0b7656e82dc89072b74197442d8df210b2232c91b0c9907ae0f58b6282930ffc0a444358a5e147a216c2dd05b6205220ac12903c910167b184b482cb059426540458ba601121f8c5a716c109de5ab85a90f210446602892702220ffc13b43ed93aa0ffc4e540978246025a1f1c44912dd0f6e4ef8f5287ab10fc20a43ad88ce147a1cfcd9b1b4a0f6c5a8439994061f52197cac918262b12191c12310ad0bbe3a689f0801f003c2a682ee863b2d4c13189b5019a17ec449409b8616026a177c2ef124a01ca17fce9b0c1d0bbe007892516ae2bfc5a78b5316a21d9456e88590f2a2d32153c5e90a222d4214bc2970fd10a665a885e50a2217a2146c9a9169d0a2643688c6850f21b4468402b96ae27e4015424f88ce19f2114ca13118d0876233884484130bfc22e41fd817e1daa007c925001d066e73c84eb0315060e2e5820d041e01da015cb5715fe1afc1b887cd028a056c015415f91fe1b8a08ec2fb0d7102c63328a08813b10cc77240778596223a008cda51051003e04e8011001e13945a98b57161201dc3b688590eca2d4203bcb4f0a5a2d4c0c98b570d7e2c245a680771162060c4558405128a2d4203bcb4f16ae2d445a9819316122b743b28ac708da02fc33e876b04a627a403b409d969a01cc04e80111602257c3b68ac8813b2c8c5a78b53153600442a58bc313d202fc3b488b1169e1dac129895f16022d4403bc1b7107d0046008800f16a6027403b8b4c813b2d5c57f876d10b21d945a8407780ee1d945a8407780222d4c2f185df0a961e346a882211ac635ac11c85011032338c2758e791bba3d8c0078f8d1d9204740088b530bbe178c4ea853f0b9a13ec28480b1001e2b64361885916a221b445289cd089a09340618b4f04c6284c4d1853103fa1fc403b81370f3e0b141f882cf05de1e0447e8395013a233a08ecf3107121db42dd885918263d0c6d88d510442087c6d58dbd0e1a002c2ff83f9053e18347788b511b36369441489830fd63a1474d860f050e26ac7408e6f0452057a015c56b03321a040ea4011969a003c00884e500562d3c5ab8b53032603344af852d15fe1afc13188930fea094c1b8815b16a22b743ab8ac9158e11b42028427116226c4480402b969e2d4c0c9800f00222d5c57f852d023a39945a88add0eca2b1c0158404823b2d3c00784e5002204742968f3116ae1afc7a08d631de22d3c5a98263032637747b18aff1f1a35441108d6b1b62087c0058b511b362b74288876510a236a43008ac7162a0dd42368405084e22c473c823909d602fc280889310321f243e187c50f8e369414689011ea63d5452f840c829b0c242348516823b2d5c4af875880232d3c5a98011023a1ec45a6831f169e14d45a98263112e02fc2e5806105760b2a08ecb4f0a5a004408e8f63169a37747328d510442087c0058d631ad6152c45282390a0220646d585ff06ea3bc42758b4f16a639e45e1800f1f1a13946d880bf0ed6257c129819b001e152c4af87591d920eec6ee8e651aa2358c11c85011f1a05320cdcf3107122d446cd85111b4a0a347a18435097a1f341b884ad091e02941c9839f0fc9057e6d88992829b13ac73c8d510442087c0058d631ad620646d585ff06ea18346d88dbd0e1a0fe43a68e851d36183c3088ef116a2366c2888da51052260c7368e81135624f476a8ee908f2126415388330f3617bc2f585e90bc21e346718228823b2d340088b4f16a6064c2a4853f1786098c3fa80cd136a10740a6801106c6107408e84fd0cb104760078b4f16a6064c4af87590a9600445e187f51ec637742a4853f1f1a145c5a88d9b1d920eec2758e791cca36c46a88221043e002c288860106ea18346d48dbd1ba60fe43a68e851d36183c3088d631ad608e428088191b4a20a44c18e6d1d0226ac49e8ed51dd204743c68ce3045104762f085e90bd617bc3cd82a90932) (ReplayFast.packedGroup 6 0x51c47344f9914a13e209ecb510cc604f2329c6df103900a62db85a9158d00960148024877f02fc16283be8ac3073434e85608bd71d9449287588b131b7c2398588831b26ac0c689350bd5189620f862485a3112416843eb834e0faa231c2e505d62a4c31b865281a7087c11c85f8802b005400980d284ef1b0435f884904ed0c2618484628f7b2d5c42787908f17177c3c547b585562f7c38b477784de095a3b3c2910bc602d235bc2fb0d6d1d4676e898d1dbd01ce039886f12951d2e5a985df0f291cae0c983c08e4b358c2ab806e82fb179c1fc417582fa05d439943558c760cfc1aa47078a7e15245b04701889a204237dc7070bc10d0645f83408c17220c549888c8c130d9c0e5820b0519171e304860b126a3a122d5c5a911890b460e582c305a1140611c85008a3714d428d43df8b8e140a008cb531bba00444c142bf80fa024c1ef406f9ad626b200fc40f0cb1007656d85b516ae27e40374019803a007c00c8593057d118623085aa8d6f177c3d8469f83da0d7a343c443113d19f607d87f7005919de39e81de8cbb36f46e9460394da29bc5b144e18d66222226ec0c312361a7a0e3cd751aee1d2c3a88b6280df16dc2d68aca80d701ac03781c6828f051c47844b783aa137c33787c085932d5c1f686b5096e12b2158c59305bd039617380e4851f0ac4164416f851e1374270879e82d705ac0b744af82a612ba2e3cbf9119105be0b7848a8ac31a442b0457d8b6a1f8a2bccb570a7e1344253456996ae152c23985c688e311c40e582c308bb0ad422e42df8b520b7a0adc7bd02b61ed2276c1930821115e0ea873b028e1cca216c0cd1699104e3148288875b14ac1d643fb8e7a18cc39943ed94d227f21e6c0d70a290ef61058588873b13b43cf4011840e2d446cd801086fb099c2b4433d839a21ec2bc4335850225ba121c25304a9084629784e50a39061e2db85a907f61e5a0c0c68705c905de297842682cb027c380404f96ae117c2a6872b08260594162804f0209050e225854e82830b6445b413f96ae117c3bb41398ece1bea072cafd10a62fbc56140e3867e0cf203dca93126227a403d88af0302050449889e900f6038c5a68b53115e220c57e8b1b162a2c8c0728193033e2d3c31c88f30cba124c47c817681cb2d4c05f888315fa03945a980bf11062bf41418185030e09545a78b5104de18a409c81430a5e22e42ae83bd027e239c1ce842705ca0cec3928686827318e447940e58c720f3435f88f30cba039419d82530272109c33e881b04aa14bc2fd826f02862d420c0c9cd13a905de41782e50cde0df44b9414391f2115c0bb82e50cde1a1c4b9818106f905064f4807b115e050c0a082431646220c4738b5301cb151c35f8b4f067619fa071c93100f62d4c45789e901c6178c4e689d481c724c45a68b53017e038c14087af169e18a45a88a93115e220c4f481d91036095c0ca81a504de18e41e6857d11e60b94301869b0421038e5a98b4d15fa17ec1038b5101c6178c42840e396a62d441018205050222bc44189e91262076405f81fd169e2a4c35b8a9316a60a040fe80bf03b208142358b510dee080c49880a300f622bc44189e904de08f442280e316a6076437b89e906021fd2071c3c70e9e038c5a7862902ee050c0a0867681c71efc17280e306ca180a071c1d908d622bc4f4833501c6039409f83ec866b239c108833510de246c4ea842c8f7f23cc478863b06791ade1e08195033e18e41e688f309260b94108860395ba205a19ec33d022906a6236867e80f706a430189c10d6e180c4e081a9115e18e403d46b78c72151c32e8b4f0f7e2d321cec6b7073a0e4455386ca83532a4c30189c116a627a42ef88af110605040d488e70606200433b83c690032a4c0a0893113d222bc44188f311ea23ec57e81d512f619bc4b946779106239c33385470d6a2d3c125846d0cf901ee5a985df00f62d343ca8b4e8c0724c44f489d5115e273c09f8143169a2a4c4f48931139e030c5a985df11062bf447988e711f623d4181867708da180c33f8b4f092607543c582db12e605a456e8b508cef0c0c5a985df15fa24c440a86bd0cee0614400481595fa24c440a830316a6177c44189e915fa24c42fd85cb169e124c0ea878b12f625cc0b48bef16a120565678add16a120062c28ac28feb18e41e647f38186096a15fc461057d0f8616b844907c10afe0e88453057d1fb6007851c8f6711dc28a459d8a5a170207ecb4d058a03f40e84009888200221f8c59d07e118f65ab82d70c791c1e11c87068ee71ecc1498b4e8e1f152434a46e58c760a0408a44378dbe10da135c26b1aea087c1108d511a9e2e646bb45878b0e2d42156c2ad16a5127e3f6849e8d731fb435c4565821a15921cec39d16ad1a2e4fd86e484db10ac13640bb92421a2a041c0bb010502e604480b8892b0dfc24a450984a614221ccc92b0731065e18281968d27039c349401b803e006c0ff445b8cca2b743b2877281f3010c07c44119526143c5ab440f86160c245a986f7080e103c205841104a2028c387892308b603ac5a64167859e059c16247e981461c023f0c5151726147a3eac52b0fad0aa642d82a88e0f256438344c989ca1cca253cb57099a2e4426442bf857e129a2acc87506a904ee5a68b4f0082130209bc6f70ab104d609b813b026a114a3dfc2530fe9))) (q (ReplayFast.packedGroup 6 0x1d4645984028e9320d40cd85f28d331f1434c45538aa6050a1dcc59307710cae199832b0829084e3d0806e820f3b44083895683df084c3d081ee8e530bac14846159e6a1852375ce7909d61832318c94712921b52152cee5054918863188f58874f0e9c31046279026188230ac8131e99180676b8eea8bff3b5430a45f79daa3baa005c00b0c0115962b285fe8beb002c2ff45c59f1a189a2a7cf8d0bed0bae7c685f4816f02dc39441138dd60baa006c00d02250dce2a4854e81d7259c5a9405d81d601720dec37316ad06e60de81b881e303b4078442b8b9a10aa136c5c504d9158623885608497092c5ab4471847211c2327c7270dad07be0f789ac890b193c24281d48e5b0ea4309417f8a7a05fa1eec79f01fd060658483dd03011c4e01c808a8b5f14bc28e41c5894207122a1c5230a8614722cbc6cd039910ae294859708560df22a7c5af0a9d1c2610582b088b314ac2978356880711643a885370c5623ec20142ef9cca39e427582ee86af27541ab469d8c5623ec4684679891e232a136c53304d919ce66982988b4b11643a885a4813b027441945a58e8a1d222c5ce790c2e162a175c2eb11da11344dc41a19cde3a040d0459589d624b2083c107021a10f22c5c4eb13d5161e31b875a8ac70d9c187880c828f220c0a3455d8cc224843e9449d95ba247c4aa448590d2288a21bc9d70e9910b60c68ebc884735ac39643dd961219aa0b5c16b0ce607521ebc44d0e250ef63e386d6873726ac2ee42dd923e0b721b5c5950959034673680d0867326744eb40d18bae0342060c4670ebd024e1cd8f63093901f603e809301810a2e4928ace83a71f6c27c41cf8b4a166c5b0417f85820c92085c1031b3a179a080ce6d0b0d015e31d805681bb121c1c140c187ae2ee41ee401586ce10da004c7090012164c4308925169a2d442ba882b11461b7c00089d5018205fc0b18665002a172c06086df169e1b541728b530fb21d9436783ca80130e645ab85a906f211cc36f800100120c2c1de8b52804310640e8400996a60de41cc8b570b52000436f8473077a037434e8763070a2d442fd80090e12228c3258939084600845a986df06f2192c211800107322d5c34e87630b5211cc1de87090c76073c5a6402180421b7c1bc864b083a2d32010c86115ba2d3445a8163039e1994010810106d6124435986cf04860d82080cb4f03fa098c0858100839f03742b1878300862d3c1b5833880130e645ab854d08e616a436f86790b16163c5a68b53033e10b42ae8523090a0a2c0e981cf0012258233ccb5700021b7c1bc85a916a611cc33c830b07791d8e10787d88e1304745a644b99cde12e216fc2c305bd19ee129825a86e72bfc1b9463d86d2234a2fecb53017e1c222f0c5df08ce1d8a12dcb5304b62e5c12b40ef81e603bc19243418b66050a180cb4f0a5a1f7215cc2390e4a3542104c2d70b6a112446d41f19ac617f2068c9eb0bc224d4740408d88d619ea03ac0550491017602e8075011902f615c8208811f1bb40f8408d811e0232050c26f0795009e5ab82d70a96117c05e876908a62d4c013844900a2028c1a0402796ae0b5c2a5845f0c7a02f43b4845316a60c0406b80a108920a04068802687d70c141f54653840e194a3b9c45f0a960bd43ea4769969a025c5a947638c8e1da21cfcb570ae60e7c43f4239847226b440c88850a011d365a8851111b11cb64d687a10425127e4cc87a1093d02f65ab854b094d01a605e806910051cae1ab86d7037e1ed202bc0570e590e062d482d707011a2e22689e90b55091e02b824682bf057c26f465d90da2754467462593d224cc4b944f993d213e2307c26f0485051e45882f513d2051a026c04d1389084e10989ad103222144f945fd8cb235ac40c87251aa227ca2fcc471133a155c6a8417d8bfa05f20f7c65903dd178674e88a68bbb3a7449e45db9d3a183a2e3c7eb0b8d175e3f58e868b5b1d342e345878e9a3a1a135c26b1b55002e135800a843f087c6d54565843e002a2b0c7730bb9127e3b985e088e31dcc6d342398472176a1eac2390bf1084e10985da837f14bc272851e8377177c32f83d4837306ec0dc81bf06be229436a433d8ec2158209cc823067903c6078813885ef0bdc238445d893e161a04dcbb30135092e502824a87db0c0c3c542f385e6189200fc363003d0bc6178845c85630d9c1584143850a050a1cfc3ed16ad0dee2fd87f2830f16b40c3428d86d20a320fec1fd16a50d56083856481ef03dc5a6429589ca0d5200ac37b002902ee3b180ba852722a4497868a823b175c08e42258dc62d5a0fcc9f90dc505f62ff817c83eb098c39541e783ce08e42fc821f1bba07d411283f90bf2087c2ab8d9b1b52179c4d68cd303f1034e0698ddd0fea36ac11283f91b36179a0bec17d0449079e671878d1aa2088410f821303ce1fd45a78cd305260e7c32e82948cb3084c2fc437786ee196232ecdab1b4e13c2081cdb10a221972044c1230112040a3fbc21f0feb002c6d585fe83f3338c3c681ee83eb002c2ff8d9b1b5107ce0fc81f303ea0fba3f1c4e50a9a1cb238bc0a50f710a9e25582a68d772a4c38b424b8d76092a1d9c35f16c62a2c478429b85ca1b5200fc41d003d005e0f1801703aa0a6c1d947c186be103447842d1832e0b4204bc0bf0502025a3dfc0bf10111a761bc82de828f) (q (ReplayFast.packedGroup 6 0x120e41e82a287b711e417541859e822d5c1db843303090896236845f04490cc603d82e6865f24c42e0430585d618547a083890a9d0a0e4928482843b1d9456e821c845f2b6c182401f8bbe007a0f0c0bf0f5e080c04841db914a0c1c7a98f5507b625f45328a6903c21034231419f96021e1a0c2c6c50b89041658087650b3622944f48adb0efe160c27c862b0661013e082892515ba013c0c285e30eca0cba0c2c19f0e9617f4082804f169e2b740ed818508da1b8a0c2c555033e061456e8427098e14bc10e41db820a013c56e81db08da1b8a0edc74b169e013c082819f050617f44928add030a0cbc37186cf0e4e1164452851d03b6118c4d787010a8e029411782e6809f12f43b28add124a17944ea89250bc616dc2ef80bf0506013a25ec74b169e2d5c22f84bc818f1c7c06344bd833e17f45ab87650a9a2b74263851d0a5e0876367821c809f22944e6804f089a1fe21fec6a9049a22941fe886d132a0a240dc814b05da12f23a5cadd124a02fc14187950e961d942f185e50b6e27540828925114a2b7419789cd089a1fe4027434d93aa0d32072c77101c91dbe52b84e08727119c421408d86d20e4c046863c876b11b43eb42a3915a189c1da41ff8d8a17dc38d83f31da207fc15147699cf2185c2ed45c58c3e17123b0c4790e511aae23c868b8c2a1a2a2e2c5c508f21aac3b3454f874e0ed6024854f07691a2e148868b07123d02183c839060d10364f28765081a1b1c41787cc85d7270c31185c505d602d23a6c83505211cde24c898b05211ca624c82908d170e9c39442919386188c2e2829105d70bac02484050d161c52355c6ab05d51ca62e280490e511a666cd869916a10a8e4ab82a3132d1aae45680488d3320d43b486588d171ab479845f584d617d2109c21304d5108e211826a8ccf01cc3f0433986721d32305c9e90c1501d61408074818f0e6c06345db89d617e2237ce79132e16f21bfc4b908590bc6237837f05e1173e2e788950bb5196676486b10be2144424342478146091c4fa824885ef083410782f6834339e40d046358fbe298c2b3405390f2014c3104613890e17c22dec4eb0735117627584e884e70eec2e740ed854e12e2065c37f04e5031e3f98478800f11741538e6f000d02de06580c7016d039e07380ed0b79084e1ea82130571108e0f8865908450f0e7ae83c2880b3d74202454f9eb6153a024cf5b080901160248044808f011c02246119e6e3d1a2ffcf350c69175e73785d68b8b3d8c2e244bf9ec612fa17fc2ff0bfd176e2ed85fe87530ea42ff45f985fe18422f6c5db0c21177617f86128b9f176c30944f1933a13c20c6c18d0bb916ae0c68ebe89d326ac75f449f88da145a07cc0f91699075e12981d70e6d121e2f68594862319fc27441ef83de0c420dec1bd16ad07060e08b4e86532f1419442658d322d42009c49f0df50036009800c8403173c13241ef83de17e20bec17d0dd5053e24389090d8d01b65ab82b306ce16a423986ab0fb2131c28b84e5059608040a7806d06b60b6453e8a77081a199a187c7610b3508062d4868b0b560c3c224880f11cd07ee6ba8d7703f6080209ccab70ee21dbc445886502711ff60d381a5056618f437b86ab0fb11a5e44586968f0f1d943c3447d95ba1d9423e47e98f6a13840ea45c196021d943f441ef83de0ae229ec53d0b811fd66d8851112591786107820d0bc10f5e31d83d689d314b40c9851d09ca13e2250c82f09d1070629684a1038119164178180888b2b6c32282e8859b026416640d9888a036428447bd8b4a13a44178734860b27e442340d7860a1ef406b47f39d920eec36247bd80c61ef23f4c7e915851fae2a5845f0fc11fa66088ac88a272b6428947dd88be19fa0dec2e703791cc652e84e089fb249456e8ac710b206a2238c4711b7103261b480c883f32b6c0fc4437937a26c4231441b88e60842132c41b04ca13f2188c4370aae1cc46a883108cdf2a4c7aa8831144e0d522cdc66f0f8e1ee22c4c58d0b361622291c5410a461f5a3eac3bb12091f4e5ab8a57129d03562f18b5280eb035403a47378c761cda3d9cd7508f207cc36243378fb2035c1e341bd837a073208ac337066604520dec881037905d60ba81d48ed31c6c3b447a18fb2051c421402b96ae2a4c01541a183423af23c5ca930d7e0d82220c44106e51e0e0d287b28ed30fcc0ff475f8d221d7235ec28101b21fa22cace790b2908a650a82288d5b0e2441d45bd96ae21f45ab82e70b1f2d5c54981bc8ac32c0454988830d7e0b9c52744f78c6e13da15cc3d50571154e3b28520873b0e740e84543927216f2290c9311602216223ecb0108f912b64fc83cc894b2c0444c447f889a23ba23ec91f1591105e3e587fc879b2b743b28aff05150d261a48918876b0bac3b3439d859e202a194c47d08fe0e745a941e5865207921cec44f04310df62c7837c8623158446c421d8e4e0d5a0f4c3ef03d213a2109c213047104f60af86ac820b04145a98283017e0b8c0cf85d90d7a15541078467079904165a985d9082e2d3c5a980bf05061d7c188826f103617ec34c821d13aa119c452813d04ce150c56e857b0aea07b4290855306ae0b9422c8a7904221b5443784a5095a05641ce85990e4604143e4840d11d504f609e8a7f076a1d6a10ecb5305061d7c40d820f041a08723afc19f16a5) (ReplayFast.packedGroup 6 0x3bc476485011302236406883a90b8204940c584790bee3b441bf85e91b36160a2e0c3891e623bc441e861f1bba2d3c2ab8d631a9e088403785011302236473286c508f222b402484bf0ece024c7ab8715106a3b442e0837e83172d5c1c48f431e623bc441e861f1bba2d3c2ab8d631a9e08840378501130223642758e65115a120c0248569097e39e43b3871f0126255c7ab8ed10e2a1ac42f8818b0b8317a46cd858289431d940638b4f13aa2bfc18d84a1114a0e6454989e9110601ec4ec81cd0b820b722dfcd631a9e27cc5a785570a2236c42f48d9b133112860278b4f162a2c6c3c68ce31cca031c7598d4f0442358c2ab806f043e042c6ee83f90a2230342df88d901a21d9456e8aff0ada1afc6d8800b0c0e16b42f18f311de23b241d4883d0b8a12e42168ed10bee11e4310862d1cf21c6c76e84810c121d5c2708a5d0941182621984590c121aea38dc3890c4e013c6ee8eb30aae14446d88e651de2358c41a86150092366c25f876701263d5c2ff862f0be2334c115462d9e620e2431384eb1d923774759804f169e155c6a785111b6239947788d63031617c435886150092366c25f876701263d5c2ff8cd3052d18867788ec91cca031c7598d4f0442013c6b18b4f0aae01bc10f810b1bba0fe42888c0d0b7e236406885e3162a2c6c3c680bf0b8a12e42168ed10bee11e45498f311b62002c30385ad075220f43b28add15fe15b435f8f410c4239e431688351dba1c6c2d2848110f2120c55c858f11c21ccc0ca84270e021912316cf41115a188c2248a93017e1afc38a840507861d9c0498f570e4e0eda310cf4109d63bc47328d630a2236c40058d4f04422d3c2ab806f043e042c3038ddd07f216b47598c0d0b7e236406883a9107a338c56e871f12ae3b442fb8479115a188c3108edd0e36120443c8049097e1d9c0498f570e2a1ac42f8818b0bd2366c2c146219e8222b43118ddd1b623bc441a8715080a0f0c3b380930c4218bc2f88673031518260ca84268b8b37742888db10bd2366c2c145bf969e358c6a782210aae01bc6d88501130105ee7988389107a189c7648ddd1ac6353c1108b4f0aae01bc4568049097e1d9c0498f570e2a20d476889570e3e23646cd868e824b13642708890818f178c58a8b1b018e2ae4557817a818f17145ab83891e8639940278d630a2236c40058d4f04422d3c2ab806f043e042c3038ddd07f216b47988ef10776049476480c70b8a2d5c0928ec907760e247a18e65009e358c2888db10016353c1108b4f0aae01bc10f810b0c0e37741fc85ad1e623bc43dd85011302236408085f9090611e43f9839b097217a46cd8582818f39e42758501121626042fc88d9018e120a1a7c5111b62002c110806f043e042c30383f90b5a17b441e861f13e626642f4818d0d8a11e44568049097e1d9c0498f570e2a20d43048ed082f739940278d630a2236c40058d4f04422d3c2ab806f043e042c3038ddd07f216b47988ef1077616fc6a78221009e358c5a7855700de087c0858ddd07f21d9456e85111b623994778817b0d7e2d3c233876515ba0adc05f8555084e1c04322417b9cf213ac4528501121626043c688d90e3e0e6c1a78ec90fe611e4266862d0d7e0f2454987650eae298c417835f0c6205ea316c7270a9d16fe5ab8f4307120fac1588e790022366c275850112161c7c4cc839b0bd209cc0cd883d0b56187c3ea8479115a012425f876701263d5c38a883519c61e34669862c8a9f2294231835705ca279453c86310d8e21aa266cef11cca14446d8800b1a9e08845a7855700de087c085860707f216b473c85011302236438f890b09d60e6c139883d19c60eec1c486271b3626642f4819b0b563b4441a8615009212fc3b380931eae17fc6698296869f22944f4854e86672d5c34184e10b6e13642664125877617145ab83891e8639940278d630a2236c40058d4f04422d3c2ab806f043e042c3038ddd07f216b47988ef119c61e342a6874b169e303405f85c516ae2b7411285e30a962c0402787650b36229419981e30f8a06dc3dc8253014a20dc4358123024a18c41a7839c866727a445282b713aa11641ab86d705ca109c28f8bcf0c6e1cf436a81950fb20ccc0ef89430f6a237c4b980a50b7e0914459474b91b239e4080871f09d60e6c2ee848308f22414274819b19a60a62304c5ab19a608aa2e2ce65009e358c2888db10016353c1108b4f0aae01bc10f810b0c0e37741fc85ad0bc63cc47788ce30a9a236408086091d920eec2e28b4f15ba02fc35f8aff044a1d942f182b70e9607743ec84270e0219123a5cadd0dc6280c0278b4f06361d944ea83ff05ce1a443938a930c721ed424986d68b8b39e43b484eb0e3e20f41cd87f30b891c063e286cf1125191645286e913aa193a304cadd0dc617f657f8765114a0cc44f48883152619c431289d902660b6a2e2c4790d1620d476884e9033617a46cd85828b8319c409942af86de0b8c0d382ae88c33b241dd898480eb0adc04087d9017e01d415642af8b260abc23045839ac62d3c6a785570a0226622a7c59b0d7e2a4c44184630a9e1df22aac1a7034a18221f5c2b707d61c222a7c38314c619141af454d83e2358c5a78d4f0aae27cc4c043b790f20edc3fc80b30e7a094c3cc454785fa0be405f86f70f5d0396492828300f6039225ec6c508f2))))) (q (q (q (ReplayFast.packedGroup 6 0x96412f81fd08920a1406f80c901ae1684212832b16c10a4e38f80b2849f038c5a7819304c6001406a8b1516362b6c3b28ab9155e1c3412788a5061e0c9c1c782930b3627a417284f9070613941af438f81aa00140718b4f04c6064c58a8b1b15722abc127830f0e1a16a45a7826d0326098c296851d0a7e152405f825f01be0fa438480370382003a1afc2d90b5225c426186c10f2e02fc12143278d6602fc380421b914a1d940c982630d7e2a4c05f825f03fa090c3808893050a21540ad87c90436029423187e50d021032187c8a50eca2d5c3e986bf079202fc5288a53048610340ad8462849f038c5a7819301aa093a149c9e9114a0a4c3058b09061e118a069c1f11bba034a176cdb11ac6353c339411194fe2ba44ea886d02210a6e39e83fb0c6612ea123ca7f048e1a4431486a4848f1a5c0e6413184ba04c2071c00515b6038c3b280e916362c5460684e10d52091c07180050eca2b6c58d84e114de1f1435484fb0e0a229434f8630848f156c49b89d510da0ffc36a81ad0e46180a0dccb570a96138a0a4c62b0965038e071800515b6303435487650f8e2c6c53f88a513aa21b432e8663109606e447b879d13220bb2096c55b126e2754436814881c7001453f835681a7236400885cb0a9901d657489d510da1192002c0d5000a034c19380d30a0a035403a810d025a20c402786e7000a3cc47328ef11ac60a6c6a782211bba1c9413585f506ea2c5458d80e31e86338c3c6813113e6366c278833907f204042d684eb048e12e40c685dd090611e448284e9004e066a193c29b169d091e6ee8d4f0dce358c66982a681c72b74351873913aa1ad418d8afd0c6a02fc14088a513d21bd403d888307322a4c0e681510d9a1894410897501c60eca098c0bf055d034e06a8005048e013c06a80750dce00147988e651de2358c6ee8b151636338c05f81f1084607d46cd80d31a9e179c4f983f9067216b408082af064e013c05f81f5055e37746b18ce3084607c46cd85e707f239943738d4f13e60ce408080d30b5a0a043c68f310d461ce47648131021a3bc435a863509d62a4c1c788a50eca137c391886b06be18c21c7ceb313d60ea441e80e31cf21c7c4ab8ed10bee11e434586b10be2066c66982a6864f13ac10f4247969e045605f81f481c7028c08a80e3048e06541e342af8502081c1b78777032a1d4a0fbc4eb016501d60fb800500ea2d3c14dc4dd03e901d6027855703ee141448d800513aa3cc47328ef11ac6377456e88a5017e27a437a83d5057207d43fb826b1a9e0dd428084f107f216b417f8b571e86117c1c4829b10de0c9c4ea81f7000a229402786f505fe2d5c1c48f431cca377415c83d50fee0dd42ab8d6304d602fc0fa8d4f0a0213c41fc85ad1e623bc4671878d0502366c19c810119a60a9c25c818d04e620f403a819b0b561f5423c82af05450c9e75982dd000618dc47d86e90eaa14740ca8cd319c61e3414086b91b360344153872d097210b441e89050c3e11e415188ad040e01243bb84bf064e1d9c0ac809309523d5c2298715012e1d2214dc64d05350bfe4f488a511062a4c1cc831b15fa01ec4ec81cd05b6054431242df89d60e6a10fcb571e86009c1c480b31cf21c7a0fbc5e3000a087c0278557114a13ac2f1800513aa3cc47328ef11ac6377456e83d50eca02fc39281f504d61fdc6a783750a0213c41fc85ad03ee2b7435f83990366124436b81c90d7507de5ab8f43004e117c1c48e7912160a040518d9b0c9e046c19c863711f618ac39e871f03be02cc459820706de0b8c226844b04ea069c16f814103ed087e5a780bf03e907de2bc84fe83931a4437686ef0d99014e79886b10e2a10141e187670126014c7ab41b38eca2b7439340c78b4a2744219402d8e621ef200cc82f071d00162f1804f1ac614446d8800b13aa39940638263032614b46068b1516362b743b28ddd06ea0dfc73c84eb114a10441ea80bf0c1a0ae4121821f02160fe4485800516ae3d0c22f851d0032178c0638193181a2c5458d800516ae0e2422f8f4315ba0dfc73c8e651bba0f5402784110572087c08583f91216098c4ea88a5017e090c6b185111b62002c1ba84eb0c1a1d947988ef103661d9456e8aaf0d061e3c327802d092106ce6cd87270d1e236438f80b3036e0c4200cc00f10de366c34788d90e3e07dc1c48f311de2178c275839b0b9e20f430f81930a5a146422f851d001e01e413180bf0c36090c3b28ec901662abc2ba82190d06106401b88050d8a11e44568049097e1d9c0498f570e2a20d476889571d6600641d1867c81673b241cd82ff090611e43f985f71d66261a016c6f30f6900160c9804f04c6275456e837f114a02fc12184110eca14b457f86bf0eae1f341b8856d02b6062c17284630f92029428e800f089a103443788cf11ba06cc0e4872f09ee18ec26f80b3022e0014016437f920e089433f418b809e1afc05f82430f1619ac0ad86370dad031e0278d630a2236c40058f311cca3bc45a78d4f0aae0884037821f0216181c0638eb31bba0fe42d684a116ae3d0c1c4818b0a0a338c3c6854d11b20344396883d0c3e16fc25c842d120a11e44568049097e1d9c66980931eae1c5441a85f31b3608aa0c5c4a116ae3d0c732804f1ac614446d8800b1a9e08845a7855700de087c08586071bba0fe42d680c71d66) (q (ReplayFast.packedGroup 6 0x11e424c82eb106a3b44274819b0532006c0e388c114f6268c1ca41099bba02642758e791cca013c6b185111b62002c1ba860d00a22d5c1c48f3100ea3d0c7788ce303e2108c08583f91216024446c8d9b0d1d038e79883890905035e238879313010266008826300a2001403a80bf0eca00ec04c85b710a102665ab845f08920b5c2a58067059a230a03ac01100a22d5c0c985d904c607f414280bf04be16a4239826d0a5a147429f80df07d21c2401b863f0212043c4f1405180a21d94002828280c702e420b87f880a3004400287650bb2098c0c980bf04860dc405286bf15fe056c3e6875704da0d9c38681fd04be0964142820d041e15ec0288adb13f22b3c16888a515260c1c24784630436044c4cd8a7b0b0d01463b285d904c6064c1218371014a1afc57f815b0f9a1d5c1368367120e229429684630a3a2a4c247844d0226278c31d80a908621c2a008c0110dbe00140288b4f0eca150c0748adb13aa24944288afb15e20ff2028ce65009e358c2888db10016353c1108b4f0aae01bc135810b0c0e37741fc85ad002217342ea86df0eca00147788f3100a2004436f8765000a0a0a028cb571e860e2422f8ce3017e153446c81010122112416b89d510a216dc0dc87911186136409a86c1014a02642708453000601441d888a5077a0db2008c011009e358c6a78221169e155c037826b021637741fc8e650a2236c466985011302236408080751e86002c30385ad07763b240028ef119c61e3417684b9031a17b43f9847909320bac41a8ed10b56366c11540298fb20f2a008c04f1ac6353c1108b4f0aae01bc135810b1bba0fe473285111b62004466985011302236408080751e862d5c00586070b5a0eec76480051de2366c4cc85e9097206342f687f308f21264110806f0a02260446c8e651b3626642f484b907763b2477886ad07d6187c73c819b09d616ac76888351386012425f80b501263d5c3088ce30f1a0a5a008c0751e862d5c732804f1ac614446d8800b1a9e08845a7855700de09ac08586071bba0fe42d68765000a3bc4798842b0712117c03183891e6239946b185111b62002c6a78221169e155c037826b0216181c6ee83f90b5a0eec7648ef105620fac0088d9b1cf21da408085830e3e20f42f482df0c3e066c3f985ab08f23b4445688350051018e0318d631a9e08845a7855700de366c347406391b2040442880bf0b6e024415b854b05ae06e4031830d0286134414687d904b201c41cb86e101be109419540919cca39e4275829280c716dc5ab845f056e11242a582d70f22230c031809f066d00a60248715097e00a203ac765169e001418d8aff00ea1aa453f8adb13f22b3c49d8939068a091c34886290abe1cf424287c70f72055427d407595fe1d94002885100ea02fc57f876515ba02445a7876515ba1c9c0f680d715ba119c3b282b70aaa109c393845881af0c1c2a740918d061b3c33d40759e62013c5a78e651ac614446d88d4f0442155c037826b021637741fc8ec91de200446cd810119c61e344f989990bd212e416f87f308f201d47a083eb099901d67328ddd009e358c6a78221169e155c037826b02160fe400881011b62366c67189f3133214442f484b90f1a15ec6cd8f310eca07b42ab83bb1d9239947788d6315ba1c9c1a78f531eaa20c443c84f5000602642b181da80533d5c04980b4800b038c5a7800501aa02fc0fa400581c62d3c00280d5032600a4574809100ea246c06b8ae9123601d40c980d5025a064c06a8765155e0c9a096c1e50a5e04b40c980d5084e065c194412d89f2106c2d840d7833e1d94580846d14020c9c096817704310246002802910da275457480e3169e064c13180d50122035c07180910f8a001435389d5169e064c06a88a5038a03545a7819310da098c4d181c081af07e46068b1516361d945ab8937064e06d42968519116208e435987c50d4e21b44ea8ae9044a286406b85670a0606b43a2423983f22d5c5a7852d0a3222c457489a3044a035a10cc21109f1079643689d515d222943a141c58a5e1acc2338a190b5e159c00787470389070623380d7969e14b40e087ec81233b24002802910da27545748eb301c62d3c0c9804f1ac614446d8800b04c603547328ef101220014014886d13aa2ba40718b4f0326098c06a88a5017e303403c8742812307e460688071e86377421e83750572084c08583f90b5a024400281f916ae038c5a780d50fb9024673c82ef114a0b941d4874311ba14bc3f888051b361b14347847911b21cda03ccb4f08ce01e42d78219001e00dc0e0402981c62d3c0c9800501aa093c6068adb0eca00a4580859b033e0c9c23683108053001402780e3049e07e401480d51aa2358c6ee823904d6042c1fc84eb1cca14446d8800b06ea39e43068ec912160eec2fc8ce30f1a3d0c7788d9b0d1e236438f839b0fe611e424c8291106a3b44274819b0bd2334c37d40798b5e1d3c03c800e8053093c00281f916ae30340718b4f0326098c06a854b0052067c23682710a2a149c29980bf04b2097c0fe828516ae037c04880d706d2012c1f0409181be11241e985a10f3e10945b081e5022d00a6002824f03f22d5c16b876515b630340718b4f061e11b423b847500521124048809f11850c3e06a80e3169e064c002824f03f22d5c2a58515084e14cc2938263017e) (ReplayFast.packedGroup 6 0x17c46698594816b02fc0028765079a0a0c236805080ab01543024099885e14e42e4837c812b083c32b4091944e1f02043c38307ae23b203cc12703d101d622785d90db20dbc44381a70cca170a019c2f100660bda039c63b0252045a01bc253023200dc12d402d805a031a033c2f9019500ce3b1803280bb0e0416940518bb2060a01ec4670a5617640ca87210a3a0bf417c85490a7e082c37083ca806f0174006402188ce17644df85ca802f25b476e83f3086614dc00b86cf0ef600f4163401196ae114c22f813f02ce129a005c6c1027d0016010800b000a00440138765050500460058005002227540108925114a0a0402889cd089a019c5ab83731e863acc76484eb1cf239946ee83d5009e358c109856506ea183467181f11b36179c1fc82ef0752033c1268add1de200dc00580510b6a0044010892513aa001445289cd089a0a0405188b3019e1b9436e889f13da3b2477881ed08061b1423c80e310da144c4038a7f05c2102442f875a806f2d3c6a88263032607d4280837b0b9a16ec01b8f3101c61ecc04c4067804200143b282828043002c2ec806715ba24943b285d90016081c00889d5000a229405f89cd089a0a0405187b702621b94459821d12da0b94010864e80cf04545a74021979e19da005c005002200843b2892515ba187445289d5049a00dc7988e651bba013c6b185111b62002c1ba821302060fe42d68ce305062d5c1c48f4310a216dc23680511d923acc7788073000a00440108765124a2b7430e88a513aa093401b8e651bba013c6b185111b62002c1ba821302060fe42d68ce303e20a0c42885b708da01447598ef100ce23646cd868e80e72d3c2a688d901a204041d4809101c606e423c81250d89019e0c982631e622d5c1c48f431d92399406881010752024407187dd05ae06e423c85d50b9a019c36281250e3100de4ea84390a8628040a5822880473acc36285f7020e10ca010c92513aa0014027807516ae00845a7802304ee15a426a84d7114a033c4e688d711ca238c16286d506c221bc1298495006d008e0118e651bba013c6b185111b62002c1ba8021169e353c110872504d6042c1fc85ad002207b42ab805100ea2d5c7a189251d92275475980051de239e417784eb114a265428083a9139a26044f688d90e3e255c768860108f213ac5a7876515ba14446d88e65009e1c9c17284910daa29fc53c817b0d8e3b7c4a0886a806f0b8c08c40239cca37740278d630a2236c4005837500422d3c6a782210e4a09ac08583f90b5a01d45ab80110712155c7a18765124a2b740288ec913aa3acc0028ef103c61b3c27084d919a615a42808e7905de260427588a507522364067871f19c6255c3c682991da2066c30085f108f21ac424c89c3074e012425f80b501263d5c38a86111e6218bc21c828907e6010c163402180a201d45ab8011124a17644ea8005009e098c0c9824d114a030c4e685cb0afe090c226820d041e00842d4876508ce2b740f186b30d0609f455880a502a2025404386690e16076401b80f100460cf41638666804302e42e585750afe22942d48467124a2b744ea852d0a3a003c039886f057e199440f87430fce235403c802081731d9456e89d50e4e193c1ab850f0de60aaa03ac76515ba0144002804f079a01d45028aff0d7e1d9456e85d903c61d5c3e286cf064e04cc1298839105e064c0d381a5014a02fc12d8b4f058621ac2bd81ed0d461ce427086610ff618d45138a2514ba0ffc22487c080eb01d40028011079a280c5028aff0d7e1d94233892515ba17644ea82630326229429687ab019e14740c58893001e01cc247886f0296233203acb4f0e4e07b41e68a030d7e24944ea88a5060e26541ab86d714f21aec363886b0cc21a42028c005003500be5a7862b0e7a1a840174011800a00441a6402f82922d3a00dc9e9114a275448d89cc802300bc798801b002200140278d631bba338c3c680bf050207c402886531b3601d43d785fb050501d677883bb1d9213ac73285f506ea39e430684230bce0fe448585f9107a2d3c6a7855713e60ce438f839b0fe611e418288351da213a40cd8cd3054d01467328ddd009e358c67181f10bea0dd42118011017e1e340178f311de2025c104844910123d044be865300a2366c5a78d4f0bce20b42ab89f307f20ce42d68cd3020203b405940518502020415b81e0805f006c0fc86530021006e5ab801b00a20044002845f0b3a028c14080bf114a16d43d782170172275449289cd0dba00bc1ce405180222d5c028800500360a0405f87af0406028c13188a50b6a020407e88a50d5227543618289082601d207ec9d5124a273401d844d11860a8416a82cf039603f42968157032101d637f86428037013c5a78ef11cca004400d8e7909d601442ab83d50e4a358c6a78501042613c42b286070c1a01d479880999bba0fe46cd890b0672087a03acb4f000a01443b28a7f0d5207b4452865d0e460ebc42840518ca6004200dc01104122d5a008c075000a042404c804f017e01447a18b570022098c6ee801a81af338c0f88d630ad6035a00dc3bb1d9213ac73c8e651ac614446d8800b0426040c303860d07f2242c2fc87650a862b6c3c688a51de22754436892510a20c644e689950b6e2bec5788a0119c6334c01d844d07fa07c43f780d71aa2236438f839b0fe6))) (q (ReplayFast.packedGroup 6 0x8c3b2892500be1d647a1853500820d740c982630386013c6b18ce31aa2079c6ee842302060fe437585111b623b2402981f115ba3acc77885cb0f62366c03082cb0d1e00d446c858b075205643c689251ac6334c0d7827f0196276c091871108a1017e00280bf00262d3c011819304c601a40f38ddd009e358c671842302060fe437585111b623b2402981f11d663bc479883891b361a3c46c858b075200f406a85d50b9a02d438c8f43097900f6002805f08be2d3c0c9804104c602fc2e587b1098e01dc0078035062e139a011c5d900a1004e0298ddd007a004c01140798eca150c074892515ba284c50784e10cea249432a89d5114a1eac172814b050d004e2f58f430d52013c2ab800503ce358c671842302060fe437587650a2236c476481f1017e1e344928add1d663bc46cd87230d1e334c46c856b0026162c2f483a903423b4430084790932027406a85d50b9a179406382eb15f6353c41a8263008214c40f68078813b334c3c68ce30196353c13187b101621952011c03d1bba014c1c48f3103ce013c6b18ce30846040c1fc86eb0a2236c473c81f10f1a3bc46cd868f11b2185c0688f311de23b240f3804f1ac6338c211810307f21bac759851103e236c46cd868f11b2162c1d4883d0eca2b742ab8e79017e1e344928aff0dc6179451484e119a615ac06180131a9e17a41318193132e068412180231da21e2c23c8637013a1a2a068cf4303ee265c2f48cd30df500f60688f431d66013c28880bf0bb236c467180d31bba155c6b1800500a2353c4f98d9b133217a40d0842302060fe42c58e790f1a039466984870be6180476485f10b22079c37583a909323bc434c89c30c461d9456e8053124a0e2402484bf0ece024c7ab86110c5e3b7476f890d07ee00f453f89d5005e005a072c0d11e863b2400281e71bba013c6b18ce30846040c1fc86eb1d66144405f85d91b62034c2c583a900a2353c4f9855700a639e43c68ef11e620e2441e861f1b3626642f481a11da2180423c88ad009212fc3b380931eae1c54669865881a32b7400280bf0bb201441cc87650e4e03444fc876f0d52156c53f84850d2200ba068c765017e176456e804f0e4e0c1c764800503ce37746b18ce30846040c1fc86eb1d6614446d880d30b160ea40288d4f13e6155c029878d1de23cc41c4883d1b3626642f481a101ca3b4458a860108f2189c06888350c2a012425f876701263d5c2ff862f0be2334c2ca40e59d6614442ab8db113e6366c4cc85e903420e247988aff1526108c08183f90b161d947648e7915ba3bc41458a29146e138421e8cd303fe121c23c85f30c4e0e247988ec91cf23acc6cd8699090e18542f88049097e1d9c0498f570bfe18bc21988a506a9034602786bf15263b7476f890d005a0fdc01e4053817e2d5c02980cf01da37740278d6319c6108c0f880bf00a6033c6cd85e707f205f45ab80a300f614147a0878d1d660014778855701a2039406a81f51a9e27cc19c858b0e5a03c46b18cd3054d03c60788139045d03c679881a1120a11e42418f531eaa13d427983bf0c761ffa076cb4f016a03540fa40d196ae0a04441807b15fa092c5498add0bb20dbc1cc8207032a222c0e6877703ba198424d86cd0fb205e40ac82b50a56128c35f86bb05b60e7c3368624819f2d5c441807b15fa013c1258a93124a2b7400287650d7e06f42c785e5064219c4312846d0a56094c09982db0ed6051c5a787210f69032e6cd8ec91cf23acc15381a11da2180434c87608187366c7648e791d660a9c0d08ed10c021a6435540538186014c0658e791bba013c6b18ce3084607c46cd85e707f2035405f81f51a9e27cc5a785570672185c0be8b570f1a2b7477881b30dc607e479880cf19a60a9a067cf4116ae39e44cb81f7114a19ba065c0d5017e07d45a78281009e2d5c5498add06de081c55c8aaf157a06543bb86bf03320f2435d86cb03660752029c0c316362c5406a804f16ae2a4c05f8add000a1d9435f80e715fe014c371846d140a14ac067876516ae2494029875915ba3cc40f38ddd009e358c671842302060fe43758aff1b62030c06a8eb31de2334c02785570a223b247a08b571cf202fc3c68ce31bba358c06b88d90b16185c1d4883d0196353c14c8997034207dc7688f531eaa180427a8a6908f220143a640cf969e017c1318041032601dc44982430386077427b81cd10ba057c48a40cb96ae013c35f8a9304c6064c44982430e021f1c1b086370309014e06180d5017e00140288b4f009e2d5c57f80c31572039c3b280d5017e2b7439380cb19a63bc4759804f0a2202fc06180d51b62338c069800500a2353c2ab878d1bba358c14c81a10846040c1fc858b1d923b44300847903ce1bac1d484990eca2d5c56e87271e8239e479888ad0c46014c6cd861281972d5c54985710f6a18dc0ca86910f16183c29d405183261c3402840c396ae032c0278b57016a2d3c06185d9017e0dbc35f81950d761b645ab8a93124a2b743b281b30d9e07540ce8877072206ac40f40cb8eca0a0a063cd9b1d9239e475982a703423b44300869907b5030e0f38ddd009e2d5c05a8b4f0aae338c0f88d630846353c4f984f107f21bac7648f410f1a2b747598ef11b6214443b284ad0a9a1c9c79888d90b160ea441e8d9b133217a40d08ed10c0211e4456862300a6) (q (ReplayFast.packedGroup 6 0xb0449281930a6a01041318429017e022401080d5016a2d5c22f853d0036001406a84290082098c05f86d1058224940c98535009e00c422f802d10e100c644e817f13aa07b445284e511fa27344ca89ed08be2b743b2886b0d8e179437e87a30e7e15dc3d3873509b21bc413d401b838600d444e817f13aa229400d84e5001e23f4018847f139900860198005000210a41318041017e02243688021009e0b0456e819309da07f40fa822704a6089444784c711620bf4007877b0dfa1b4c3938037162a2c6c0098b570a7a0c5401d839c806f0014000842904c6010405f808915ba008411282c1016a214423e8b570b6e14f404683e50076074201ac45f10e200b61608535010a0eac45e82ca80271f243e1878b0c6e07540af887711e22794206838b07e9003617c8041059601344db400180260014000800d050214ac17a8add07c6089419f87d680270014000800d0502015417a80bf0bb2119c481820705c615042a88275014602bc08d84fe801b000400680050ee602fc067400d800200d4000800d005a004a01acb4f00672b74002877316ae02d406a837e805b00142f5877316ad004e0068001000a1dcc5ab801301aa1d9414140139bba013c6b18ce3084607c40168d9b0bce0fe4000809708921efc4be80051e62155c00680bf0f1a079c77881f51a9e27cc19c85c71b36155c0f88d6313e60ce421185e707f21dcc7a08b570a560bd41a58add0eca08941418a930e422c5458d801319a60a9a016c00500021dcc7a08b571e62013c00684491ac6338c2118ddd1b62040c288876515fe0fe427e8d4f0a9a23640f385c7009e358c67189f315ba2a4c35f87650a22155c05f878d1de2366c3938999076e17a42eb81f719a6001a009c6bf1d923acc2eb89eb0752120c23c802d0d8900360008005017e176402882770bb2112417a80bf08ce14ac17880330132240c42187210fb2003427285410aa2069404f803f006e1dd402b879f022d00060098b4f017e0004029803503ea03541a64035800a02fc5a7802315ba154c01e40138002012400986a90eca11f43918b1b0069004e000801301aa0d32009c0491bba013c6b18ce3084607c40098d9b0bce0fe40be85570002141402980bf0f1a3acc77881f51a9e27cc19c858b0e5a366c2ab85051d661d942528cd3054e0684482847901c63d0c1988a290176138417f404980260a040008053017e17641b786d905c600144928add0eca1c9c36781a713d2019c3ec85c3114a169c00bc2e5002d004e0f38ddd009e358c671842302060fe43758765000214446d8850500a607c43c68eb31de2366c34788d90b161cb402480010a0a00140f38ddd009e358c671842302060fe43758eb30a2207c46d88d9b0d1e23642c5872d0eca249456e8b010bca155c02980bf0f1a3bc40288d4f13e626642f481a1120a11e424c80130a22366c6d885571ac6334c2ca401380261aa4391834d163600d2009cf310712189c009404988fa2c6c66986fb0bd201243548723006901263b284a50a0a3acc0d0890508f2038c2fe8f42806b27a44928add096a24dc452869f002f25741c14013871211cc3b2892515ba2c042f2859b13d2141475985f3106a185402484bf0ece024c7ab87151e862a4c18d839900f607340ee86610ce2019c3bd87a10d910006029804f1ac6338c21181f1017e1e344928add1d6637740028ef11d92004c14080a31b36046c2f3817d07f201840008035002e035403c86c2802f3b246ee8013006a000405f81f51a9e013c67181f11ac6108c6cd85e702fa3acc1fc855713e60ce42c583a9017e1e344928add000a3bc43b285eb1e86334c15381a11da2180453f89d5114a21b423c8499052220d434e801680c32d3c6a88263008214d40c981f504ba1ebc4f9806903860d7406a85d50b9a17ec0f98159016a151c2f2845f09963d0c28d853f046601842c586c508f2126417588351da206842f48cd30bf6098c05180bf0502046c6cd878d19c6013c6b184ab03f6088c3d684d30b020b3c16340619b36334c0f74035806a0354000804f0aae37746b18ce3084607c40098d9b0bce0fe40be80a305023b2402980bf124a2b747598ef10eca17941418afb1e86334c2b583390b160ea44ea88a503da038c4e68479089a1b7436286e50ea100d6000804f1bba338c0098053017e1e3477881f51a9e39e46b1842303e2366c2f383f90aae27cc19c86171d66162c0be8add006a334c153405f9e86038a01acf311d923acc1d4883d071239e44cb81a103ee3b447a1860115261b8c23c8a29146e1a2c2708835086622941aa40018026028c05f82810236014c2ec836f040e1b641718195034e09d401a8add0bb20a0405f82070eee1aa4366847305c60dbc0d380af058609d40ca80a30b6a00143b280e900ea166400082f905aa174c3d487a5039a0f642258639015a11543f1851e806b013c23982070bb202bc1618267050202fc3bb80a302360014033859f0b861c1c33283ad06821a5427f852b0eca21ac13d87a90f4a0c4c1208741070d004e764804f1ac6338c21180bf0f1a24947598ddd000a079c7788db1020614443b283f90dd6004c5a78263008214d40c981c30046017c3ac8f43006a03542ea85cd03e6334c26580d711b2162c362847909320bac41a8ed1034217a46cd86fa806b001405f8013169e) (ReplayFast.packedGroup 6 0x1417e82f9003a03546718017005600a400b801d01aa001417c82fd175e00345a7800104c2004c1058467123a00ec26380a91036094c0104013802e3cc4778800100560eec6ee804f001a2d3c2ab8d631a9e0884037826b19c627cc27883f9000a079c3758ec91b360ce43b4883d1cf2185c288878d003a035417c82fd00261bdc6d889990bd2265c2de87f308f21a2c230845d19a61652009c0171de2000401583bb1bba013c0068b4f0aae358c6a7822100de09ac67189f309e20fe400281e70dd63b2419c87691cf2185c3b28511003a2c6c58a80d505f20bf4458828d0fb211ac156881b098e36c412984e5133217a44cb85bd0fe611e40168aff0d7e1d5c3c587cd02b618dc3e187c90026075443b8034805300a437b820b007b3bc40278d6313e6155c110806f1b360ce473c85111b6226642f4899704d613c41fc86170b7a1fcc23c8f310776079c3758ec90ed220f43c6868b08c21174669859480530a34014403594f21f02015c0170eca144400281e71bba013c0068b4f0aae358c6a7822100de09ac67189f309e20fe4375878d003a303417c82fd1cf200047788b010056082c37b8d9b1b620ce44cc86170bd2265c2de8273006a1f640ee8add158e0cc45ab8f4301c611e41dd890508ba334c2ca40358002007406a8c0d002e00ac00282fd05f21bdc01a800505fa0be41058b0108560b043b28baf04c208f411d803d03ba012c56e856d158e131c1988b57023600ca01ec23d0eca2c0400282fd05f21bdc2cd8065098e2b7427286cf09f100d63b28b010b36090c0db8add0ada131c27284f880671c3c1b587068057007406a802b000a007406a82f905fa000415680810fb100ae000828d0eca2c042cd800505f20bf43ec846b1036131c12984e5036e13e200bc511000a079c6ee804f001a2d3c2ab8d631a9e0884037826b19c627cc27883f90dd61e3400e80d505f20bf473c80011de2005c76483bb0056082c37b81f91b3636c47a183391332185c3b485e9132e16f43f984790c320a4401184608057000400b83bb1d9200345a786a915b61d94288800503ce377402785571ac6353c110806f04d6338c4f984f107f21bac3c6801d181a035417c82fd175e22c473c828d0fb20ab430d881b014236c413382690d9e12241298285104a15346cd843d0f861f2446c89990c2e1da42f4899700662ae422384c7005600d41b386650852000c31b878b16ae01b42c4853f00860f7201ac4df0cb61a44330402b8eca013c384802a80673bc46cd85bd0fe611e430c8e7903f23d0c148846108ba334c3fa402388ba334c2ca40178eca00140068b4f003a303417c82fd1162000458089e90046082c37b819f0b3600d450a8a0f063e2754270808b002e1272011c005003a035417c8001007a00043b28adb09120a344f4804f0b62007458d8b1501aa001417c82fd116200345a787d9109e206c263825309ca00cc090863706c2008c3aa403d87960a343ec4035969e09bc0824033827a137a011c6b30eca1aa456d8b1b162a035430d80a1091220940a7816a803b00346a78b4f00023774011801d007a001417c87d9010a079c02785571ac60884037826b19c627cc27883f90dd61e34778851103f20cbc5ab8f431d92334c1dd87fd0d721da46d88034803b00cc011800503ce3774027800d169e155c6b18d4f044201bc1358ce313e613c41fc86eb0f1a0be417e80011de214443b281f9065e2d5c7a18ec919a60eec35c8769006a36c437b8281003a00dc04080a3091a0b2c3e5816d045900f6000800505f2155201ace79044201bc1358ce313e613c41fc878d19a61ae430b829908de265c3f984790c320bac230845d1b361652019c00d0046001417c82fd0002176410583cb1036099c1428b4f000a176417c82fd04160284354876510e619940ae84c706ce001417c82fd041610a42568b570a7e16243cf831f01ed008e0028ddd001a0be400080230fb200ec3b2803312622c0456e8ac88067020401a40238066143401180011bba00343b2803d047e00fc2908adc807f09bc00280350d360b2c3b28add050621445ab84ef0ed900f601180051bba003417c82fd006e00d423e403b85f2155201ac04f19c636c40f386eb0eca14445a785571ac6353c110806f04d627cc27883f91cf2153446c8617006a0a0a01bc6f7133d00d62758f311cf23bc45ab8f43071202cc4cb85e91b36160a019c023000a00040f38ddd009e00345a785571ac6353c110806f04d6338c4f984f107f21bac17c82fd1cf21d941568db10a22153446c86171b3626642f4846f132e09cc23e80319de21fcc23c8283005b017c5ab4023800200140068b4f05f20bf45d785d908ce082c1a984c7123a01c412980a90043082c2ec842b009e1c2400a8b57030e0fc43c580a5087601ca00dcb01036e166c188400d800a000405f8023001a035405a8b570036035405a8b570b9a175400280bf0046249456e804104c6000421485070a1a1d9423e85e5072a03ec15d85b707ca05bc16580210589006e2e685d501aa02fc4928add0326001429a804104c610a43b2847d0bca117c438839501f616dc3eb83ab07420f940b786f90276116c1a1400d800a006c05f802303f22d5c3d88193000210a4131804101122b7429a82c1044a21c401d800d0756114c257402182c20d4200dc0050002)))) (q (q (ReplayFast.packedGroup 6 0x197441083ae800f3cc45a7878d1bba358c6a7855700520fe475982ef1cf2399448584eb07123d0c110806f0bea0a7c3758511006a2d3c5ab804f0002065401884430bbe033414080070146007c37286bd0d0e0c8c39c86b30992004201acdb119c6153446c871f0b9e255c6698299033617cc300829d05520a8a005c09f08862754452865f032a0d5c36b82e5179e000c39e863703be04ac459838d048a075c041800a80672754452872a80632b743b2872680432d5c0168001034e0c243ec828d047a091404f80010886021420e8001019a013c273871d00422042016c0010cbe177c20f82fb0c9500a6110806f04d6366c2f3402385f6210a010c04700b6016200fc45903a500762ef82f300aa08da00bc001019a177c1e0840f03ea2d3c18d8017003e000200bcadd124a27541cc868706de1d9407580f3050625b41028377086e1a8c0164015834e077433087d908d602f2009c2bd0ba1003618181ba800f028c22180cd04a2177c0d380050afa081406d80f50f6d00162ef865f0c95000600280010026001c1b385d905ea10a4295846705e2145c3b187d9002a03140428215078a0ee2003c00500260bd41a5804f1ac600346a78221169e155c037826b000237740f38ef1002e14443b28aff0d7e07e479882c10a561dcc1a48f410042001c0008013003a0012003cdb102060fe43c680bf0892366c34788d90b8e338c03189f312fa26642f485d70166334c0034021800a0004009801d017e1dcc067401d850202fc29584490492227c0408055017e0bd416082b708d61f643eb8037065a03ba00bc013000a1dcc5ab4013817e004c010801700022d5c027800d169e025435f8aff0eca0d9c2ec8a93000a0b0429584670b26210c39081a7034a1ed43bc82d90b1e15cc1648aab025e0754393401780422d5c00b800d1a9e2d3c0008ddd0eca00c400281e71bba013c0068b4f0aae358c6a7822100de09ac0108b5719c627cc27883f90dd607e4000878d1e622a4c7a08017002639e414080a3003a366c19c861700461d9406a82828047008c234836508f60b640148cd3095500c614180d519c607e401e402d8fb20ab41e081d904de165a014c0050a560b045498e791de213ac4528355010e23f428889190bd2125c4cb80b2804714ac160808108521f6448b83c1078e00e430288a5064a18ec47e80ab022616cc2d186e08043004c0028001004211cc2ec82b305621d8c421402183ce3774027800d169e155c6b18d4f044201bc1358ce313e613c41fc86eb0eca144400b800107763b2473c8023000a14ac009845f0fae14fc000842b05820acc0108281003a00a40008005001a2d3c009852b0042146406a876505662b6c35488510eda1eb413784fb0e2600da014c03301c20984093807f006e227c31d844d0051008e6d8854d11b2185c2ed802d07763b240f3804f0aae358c110806f04d627cc27883f90dd639e430b85db0f1a144477881f91e8600c406a8d9b133217a44cb846f0fe611e430c8022806307e47a183bb1d92079c02785571ac60884037826b13e613c41fc86eb1cf2185c2ed878d0a223bc46698299132e11bc3f984790c320bac230845d1b361652016cd9b133217a4237803101aa00f2011c29100461182014c52b058210a401c8325114a23f43aa4017800a14ac009804f00522e5c3ed8195000200345a7876516021ed4016804f001a2d3c00280170a56004c0148b970fb606545808765000227a422f87d7006a00140008021005100d62cd80350c76117c295842b05820acc3ec828d0096091408f811b024e00ca016cb5701ce092c30588830d7e07342c785730ce218941da81ab005a06c201ac7b50ab205d43f4402d834e220c01681a513d218f404087d908f60f4414a8334805b020423540298026001401485d9072500a600280130eca00a400280130a56146406a847c80532d5c441858f0c92148456e401d8146046a00bc005000200a400e80170b61007601485d9003a00345a78adb00260f0412a83cb04a617ec0c7858516020e143c784f88053007456d89310026003400280010852013c3b28b01065e14840cf8b15163600b40ca81a7034a00d4014802d0b62001401080008053166c01d87651602166c5a7882101d21aa44f4878500561ee4014803f0ce221d4411838312c623fc0d181ea80771d940278b4f01d20cbc0248931033e2c6c58a8adb0a4216c435489e909f61944020800500860aec15981ca806b00b40ca800d1262067c1978b1b162a1d94580801d000a000421480350b361d945a786a915b621cc245802b0f9200ea024c8231376136a020cb4f0d5200a401f86c710ea037201fc46d169e1aa439d855f037e28343f4403b86b61f3c5068a110e7a0e2c39d815f10ea25fc2b740358b621d940068b4f0d52000400288730cca1ff2016c931033e11b456d87650a422c0400e801307820c9c1c2859b09f100ae33280f880532d3c53b873f0abd008604082b30fb100760068b4f0d522b6c49880130002001413382610eca2c042d88269091217943e5801d002e16c4239866504de10a428c85150e9e14942a4835b008603fc09486f902de073c2c683e70685007656d876504de2d3c35488250efe09a43328931160217942d88005033e11b400e87fd020900761c284f8802f0acc2aa4013801a353c5a780011bba) (q (ReplayFast.packedGroup 5 0x1004205840712a6199438e89508017275449286410802058c01583a48013000400385df019a000c2e585fb03ea2d5c35b819304c6090c1b188a50a5a080422f83090a32151418585490a7e097c22180df003603242dc88e9039602940a985ef06020d640218adb00120ba43dc8a13142a19e2004c04301be110c1b1841d0b6e1e04460806b016e2d8420a88fd07be26840a040078002177c06680030b9617ec0c9804f04c6090c00386a30f8a1d743788598800f00040018b570326177c00388b10a5a1462003c00100062d5c35b804f0bbe03340c98263048602e2001c001169e001c001811d0bbe2754066800b06de110c45286bf07321d9457f800915ba06cc348818b0e021244330826f011d002e00380010006047422188a5032a2754004c04f0d7e2d3c35d8a930002177c066876515fe06cc36b8493055e08d4099863b0a11001e5ab80070eca2b745a78727000611cc00085df019a013c08e801f00121b3c3bd82430cc21d7a003cadd034a013c0ca800100060de43b28b5708e62d3c2ef80cd000e078c3ae86cf04a6110c3fc82570ef6083c3b18647051e074401282c6800f000c0d2804f032a2d5c2398b4f0002177c00380310066142c0058646800f000c08e800080072d3c00186bf15fe1d9400085df019a001c00b8add10a21c0421b4017969e000c003801715fe1d943e387b902aa21aa008c5df05f6192456e86e2800f013c1838a930d7e2bfc3b28001032a1aec00c8add10a20ba458a89a7137a06cc00286d709c229745318090800b107c17d8004800700042ef8b5708be001c0118765169e033402781ed114a2b7439380030802007c3e286b30d9e0c9c13287050ef6090c1d7802b068e1a32001c04f0002177c5a7800716ae117c01180030eca2b743938ce30f1a37746b18d4f0aae00a41fc8eb305de39e4732890b09d63d0c110806f0bea0a7c37580cd078e146405385490a52116435986cf0e02334c12a83c116021ae413c8db11d921c7c1f782990bb61b144ab819b1da217c43448010803f275445282e506ae193c36a82110f6a21840e44011854a1ca2001c0010bbe2d5c22f8007004622945a781ed009e1d9422180030eca2d3c56e872680072b74008845f004627541b188a505ca0d5c22c864f0c621b5453f82110a8a000c3da886f09f212c4377827a80231f1419387050ef60ebc318400796ae00b40d281a7009e065422f8765169e00042ef80cd15ba00c4003850b0802191c207800b03c61384367875d0ea6136412983510eee05940b8804d008a05ca003c04f032a2d5c0168021000e27544528b4f03da1d94074855b14fe104c22281110462) (ReplayFast.packedGroup 4 0x136412981b9088216dc38b87d0801300042ef800306062d5c2a5878307da10fc16b8765124a2b7400e89d50fd6009c1e3845f000e065432f8435005e00240ea898f0db61e243c089bd0b522142004cadd0eca1f1c24081690f021ee2003c0030002177c181854b0f061fac1e3845f032a069c21a802f00260b744ea40038002177c001819300121f1400386bf15fe0c72004c0090002177c00181930a5a053400386bf019a098c121876515fe002c221801111620c2c09b87cd06e2056c24780a508c6005c23389a10a8a24940c5800f10de01f446e87f109820b1c45a4017800203342ef80070d7e1d9400880030326098c121852d029a0c2c09b8aff02b610dc42840118002001c57f8765000614b40c985df0182127c49288408017001c57f87650002177c00181930a5a053454986bf019a098c12188830676145c4bb830b06aa04dc25b87cd06e2056c190818112261f0c357856105ce279c4f7896514b6133c563809a8013001c00181930002047400840078002000c2ef80cd0b961784000800316ae177c06681f50b9617ec0c982630486001c004852d08be14642a2800f10de002c08681b70e06029400b400b801200040018b570d6e177c06681f5000e064c296845f0a8a003c4378519114a2b74131800a802f2b744ea89250c82))) (q (ReplayFast.packedGroup 3 0x541ff800f000a000c00083ed08ce001c005400f801e0c0c172879b00b9003e00881bf001e075422b829b0d0a1b52009c645084d003e56e88670312003c40f4011805e25a2002c0030002177c0048aff0eca2b741818925158e00143248b4f08da1914213400580122bfc3b2800300022b7418185df124a2b1c2368b4f009e065400281b30065003e0d58390801b28ac51286930679002e56e804f00122d3c18d86bf0002000c18185df13aa0b740178a8114f206fc00c829b028a06f441c84c50ab9002600080030606177c0668b570a9600243e2843f05ae1d943f58027078e117c1868523169e003427083330842) (q (ReplayFast.packedGroup 2 0x1d9457f892515ba1b3c2b68007032a224a003c007079e06fc2af8629002a0032003cb4f000a002457f87650006000402788270926094c31d83e301b204ca002cb4f000600042ef876515ba001408e84670026013c001800107da00142ef811d13aa0c0c4928b4f001206cc233831b15ba1afc0ca81a7034a) (ReplayFast.packedGroup 1 0x16a62d445a680050006000400485df0eca2bfc0d4892515ba241c5634005969e002400286a309c21ce43e2800300021afc18185df019a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x804000820a000048080005000000000000820008000000010000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x804000820a000048080005000000000000820008000000010000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x804000820a000048080005000000000000820008000000010000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 52, 87, 101, 107, 156, 158, 175, 183, 186, 205, 207, 213, 219, 234, 243] 0x804000820a000048080005000000000000820008000000010000080000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j14.mp hpred)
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
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
