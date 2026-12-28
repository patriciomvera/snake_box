import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1722d454839)) (.fork (leaf 0x1ae1dc2c857) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e6394718c3)) (.fork (leaf 0x15e27c4888f) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1de37c6788f)) (.fork (leaf 0x1ce1dc33827) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ae324638c3)) (.fork (leaf 0xbe16c2b84f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1e23bc678af)) (.fork (leaf 0x1b627c4d88b) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1ea1d432835) (leaf 0x107607262))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xde19c27847)) (.fork (leaf 0x17e2bc5388f) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1b21642a849) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x720d412815) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1aa25449815) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1b6354698c3)) (.fork (leaf 0xda1ac2682d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xd613425843) (leaf 0xba1540e815)) (.fork (leaf 0x1762b4558a3) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a23346284d)) (.fork (leaf 0xda1a432845) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ba36c6685d)) (.fork (leaf 0x18624c41803) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1762d459893) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1822f45d8ad)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ea394628a5)) (.fork (leaf 0x1a224447889) (leaf 0x126645488)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1a233c64851)) (.fork (leaf 0x1d21a432829) (leaf 0x12d82a))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x11620c05803)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d236464889)) (.fork (leaf 0xce19431843) (leaf 0x12681c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1be3746d85b)) (.fork (leaf 0xfe1ec3585b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1da3345688d)) (.fork (leaf 0x1622bc56831) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1a631c61883)) (.fork (leaf 0xc21742d855) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1f23a473869)) (.fork (leaf 0x1422644b889) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b23544a855)) (.fork (leaf 0x108a0f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x7e0dc17827)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1be344678c7)) (.fork (leaf 0xde1a433847) (leaf 0x129822))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1c22844f891) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1c237c6789f)) (.fork (leaf 0x1962ac45883) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xb1d5c2b6)) (.fork (leaf 0x1ea2d452895) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xee17c2b817) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x19e27c4780f) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe21a433829) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x7506a)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ce35c678c7)) (.fork (leaf 0x10aa13) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2023c4778d1)) (.fork (leaf 0x1ba2844e895) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1021e43b869) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xd219c32863)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x17e2dc5789f)) (.fork (leaf 0xf617c2d81b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1e635c698c3)) (.fork (leaf 0xde1ac3384f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x15a2ac4682d) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x14227c4e899) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fa3746a89d)) (.fork (leaf 0x11e23445883) (leaf 0x114e22442))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1be36c678cb)) (.fork (leaf 0x1e62dc59893) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 43 [47, 59, 11] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xc21642b819) (leaf 0xc658523e))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1de3a4738a7)) (.fork (leaf 0x16625c49883) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c234466891)) (.fork (leaf 0xe21b43584d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xb214424809) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1722a452889) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1b633c658c3)) (.fork (leaf 0xd219431845) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f23d4798d5)) (.fork (leaf 0x17e2844f81f) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1c23746d8d5)) (.fork (leaf 0x2022043c871) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1822c456831) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ba1742d84d) (leaf 0xd4da2342))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1b62744d893) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1be3646b8d3)) (.fork (leaf 0xf21d432855) (leaf 0x1318b2))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x720dc1a833)) (.fork (leaf 0x1622bc5388f) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1de37c678cb)) (.fork (leaf 0xee19c31827) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x2023f47c881)) (.fork (leaf 0x1c22844e821) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1be35c6789f)) (.fork (leaf 0x19a2744888d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xb5d64234)) (leaf 0x3d85f0b816e2c853096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 103 [101, 111, 119] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 128 [126, 124, 64] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 1 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17a2ec598ab)) (.fork (leaf 0xae14c23817) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1d2394718c5)) (.fork (leaf 0x19e27c4788b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf21a433865) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x5702e)) (.fork (leaf 0x16a2b4528a3) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ce35c648c7)) (.fork (leaf 0xbe16c2781f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1de39c6786f)) (.fork (leaf 0x1422744d895) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21dc2b837) (leaf 0x10960b264))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1de2fc5782f) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xf61742d81b) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x13e2644b893) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e635469893)) (.fork (leaf 0xe21bc3584f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xbe15c0f817)) (.fork (leaf 0x1762bc5588b) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1da3446688d)) (.fork (leaf 0x1ca1d436865) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1c23746689d)) (.fork (leaf 0x19224444809) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1be35c678c7)) (.fork (leaf 0x1762dc598a3) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 93 [94, 89, 85] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 45 [46, 61, 13] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xf21642b855) (leaf 0xc4581300))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1a22c448889) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1a233c48851)) (.fork (leaf 0xf61bc3582b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x12222408809)) (.fork (leaf 0x15229c52889) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x19e3346588b)) (.fork (leaf 0x1c61ac32863) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x14227c4b81f) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1be36c6585b)) (.fork (leaf 0x2022043f879) (leaf 0x10e615266))) (.fork (.fork (leaf 0xc214426811) (leaf 0x17a2d44e895)) (.fork (leaf 0x1622bc48831) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x19a324628c3)) (.fork (leaf 0xfa1742d855) (leaf 0x123816))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1f23a472869)) (.fork (leaf 0x13e2744d88b) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ea35462855)) (.fork (leaf 0x1021c434851) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xda1ac1682b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1de3446788f)) (.fork (leaf 0x1ce1dc34867) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xa611421803) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1822844e891) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x15a2744688b) (leaf 0x1378be))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11a804)) (.fork (leaf 0x17e2dc59837) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1d239462865)) (.fork (leaf 0x11218f) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e2344678cd)) (.fork (leaf 0xf21a432849) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2402803004003004)) (.fork (leaf 0x16e2bc548a7) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1d232463889)) (.fork (leaf 0x1021842c821) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021e434859) (leaf 0x1338b6))) (.fork (.fork (leaf 0xc214427811) (leaf 0x2023f44087d)) (.fork (leaf 0x1622bc568a9) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x19631461883)) (.fork (leaf 0x1b616c2981b) (leaf 0x122814))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ba35469855)) (.fork (leaf 0xde1ac2782f) (leaf 0x130830))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x7a0d416825)) (.fork (leaf 0x1da2f4588ad) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x14227c4e821) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x13623c45883) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x1ea3cc728e3)) (.fork (leaf 0x1ea2e45a895) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1b21642b819) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1de39c71867)) (.fork (leaf 0x13a2644a893) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xda1ac3282d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ba3346584d)) (.fork (leaf 0x1ca1d432863) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1be2fc4f897) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x12622c41803) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x16e2d4598a3) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1aa334648c5)) (.fork (leaf 0xc217c2d84f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1762744d81b) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1be35c69857)) (.fork (leaf 0xfa1d432835) (leaf 0x106605262))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xba15426845)) (.fork (leaf 0x17e2c45782f) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x19e32c4784f)) (.fork (leaf 0x1ce19c31827) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xca12422843) (leaf 0x2023c470881)) (.fork (leaf 0x15629451883) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19a2744680d) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xb7d68236)) (leaf 0x1722dc4c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1722d44c839)) (.fork (leaf 0xbe15c29817) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e639c718c3)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1de33c4784f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xca15424845) (leaf 0x4f01e)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ae33c648c7)) (.fork (leaf 0xbe16c2b81f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf21dc33857) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xda1ac2684b)) (.fork (leaf 0x15e29c4782f) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xf617c2e85b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1aa2744c895) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1b635469893)) (.fork (leaf 0xda1942682d) (leaf 0x12f82e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xea1541a815)) (.fork (leaf 0x1762b45582b) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ba3446688d)) (.fork (leaf 0x1ca1a432845) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1c23746a8cd)) (.fork (leaf 0x13224444809) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xc21642b855) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ea39452865)) (.fork (leaf 0x1a224446889) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1c234467851)) (.fork (leaf 0xf61b43582b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x14620c11803)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x19e334658c3)) (.fork (leaf 0xd619431843) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x14227c4d897) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1021fc3d86f) (leaf 0x10de14266))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1822c457891) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1c634c61883)) (.fork (leaf 0xc21742d81d) (leaf 0xd259d338))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1d239c54869)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ba3544a855)) (.fork (leaf 0x1021c436851) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xee19c1b827)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1646c1580))))) (.fork (.fork (.fork (.fork (leaf 0x2342681d01e03806c0900a) (leaf 0x1de37c688cf)) (.fork (leaf 0x1ce1bc34867) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1c22844e899) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x13a2444688b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb2d5e2ba)) (.fork (leaf 0x1ea2d44a835) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 29, 77] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 0 6 (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1ae15c23817) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ea3a472865)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1a233c668c9)) (.fork (leaf 0xe21a432829) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x2102202402803004)) (.fork (leaf 0x15e2a4538a3) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1a232463889)) (.fork (leaf 0x1021842e821) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x2023c4688b1)) (.fork (leaf 0x1422744681d) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b235c64859)) (.fork (leaf 0x1021e43a869) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xe214427849) (leaf 0x2023c440871)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x2023045f8b1)) (.fork (leaf 0xf616c2981b) (leaf 0xced96242))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1d239c72869)) (.fork (leaf 0x1ae27c4b893) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1e636c698c3)) (.fork (leaf 0xfe1bc3584f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1422741081d)) (.fork (leaf 0x17a2c4568a5) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1822844f89d) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ba3344e85d)) (.fork (leaf 0x15623445883) (leaf 0x115623444))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x1e62ec59893) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1b21642b849) (leaf 0xc758723e))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1a626c49883) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e234466851)) (.fork (leaf 0xfa1b435865) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x13a2340e80d)) (.fork (leaf 0x1722c454889) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1a23346584d)) (.fork (leaf 0x1ca1a432863) (leaf 0x12781e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1c23746d89d)) (.fork (leaf 0x20220438841) (leaf 0x110619430))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1da394568a5)) (.fork (leaf 0x1e22c456831) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ba1742a84d) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1b62744d88b) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1b235c4b857)) (.fork (leaf 0xf21d42a835) (leaf 0x105e04262))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1722dc1c837)) (.fork (leaf 0x17e2c45788f) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1de33c6588f)) (.fork (leaf 0xce18c23827) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x2023e478881)) (.fork (leaf 0x10e1a1) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fe37c6789f)) (.fork (leaf 0x19a2b44e88d) (leaf 0x138840))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xb6d66234)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x17e2ec5989b)) (.fork (leaf 0xbe15c23817) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1da3a4728a5)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xd219c32829) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xae12423843) (leaf 0x6604c)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1be17c2b84f) (leaf 0x12589a))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1ba2744d895) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1b235c6a899)) (.fork (leaf 0xee19c2b837) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xb215c2a853)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1b61742d81b) (leaf 0x121892))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1e23a4738e5)) (.fork (leaf 0x16e27c4c897) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xe21bc2782f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xee15c1b817)) (.fork (leaf 0x1da2c4568ab) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ba3346284d)) (.fork (leaf 0x1ca1b432845) (leaf 0x1288a0))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1f23dc798b7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1ba3546689d)) (.fork (leaf 0x19226444809) (leaf 0x114621440))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 43 [47, 35, 11] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1b21642b855) (leaf 0x11f80e))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1d239c718a7)) (.fork (leaf 0x12e25449883) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e2344668c9)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x15222414809)) (.fork (leaf 0x1d22a453889) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1b6334658c3)) (.fork (leaf 0xd619c31823) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x14227c4781f) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1b634c4d85b)) (.fork (leaf 0x2022043e879) (leaf 0x134838))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1be35c4f897)) (.fork (leaf 0x1e22c4568a9) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1ca324628c3)) (.fork (leaf 0xfa1742d84d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1d239454869)) (.fork (leaf 0x1b627c4e89b) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ea3544a855)) (.fork (leaf 0x1021c428831) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1622b41882d)) (.fork (leaf 0x1622bc5582f) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x19e32c6388f)) (.fork (leaf 0x1ce1a433847) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14227448821) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x19a2b44688b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb4d62234)) (leaf 0x17e2dc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 1 3 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x14224447889) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1a233c66851)) (.fork (leaf 0x1d21e434865) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1d232462889)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b235464859)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xe214427811) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1622bc56891) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1c631461883)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1f23a4738c9)) (.fork (leaf 0x111197) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ea3646a895)) (.fork (leaf 0x1de1bc3582f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x15a29416825)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x112a23)) (.fork (leaf 0x1c22844f899) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x19623c45883) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1ea2f45a895) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1822fc5d8af)) (.fork (leaf 0xc21642a819) (leaf 0x120810))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1ee39c638a7)) (.fork (leaf 0x16a2744a893) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfa1b43584d) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xde13c1780f)) (.fork (leaf 0x1762bc568ab) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x19a32c4684d)) (.fork (leaf 0x1ca19431845) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x18622c41803) (leaf 0x11161b434))) (.fork (.fork (leaf 0xb615429813) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ca354668c5)) (.fork (leaf 0xc217c2b84f) (leaf 0x124818))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1b627c4d893) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ae34c4b857)) (.fork (leaf 0xea1942a835) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xea1942a845)) (.fork (leaf 0x15e2ac5382f) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1de33c6384f)) (.fork (leaf 0x1ce1bc33847) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xca13422843) (leaf 0x5)) (.fork (leaf 0x1c62ac51883) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ce394718c3)) (.fork (leaf 0x15e2444788b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xb8d6a236)) (leaf 0x1822e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1f22e45a899)) (.fork (leaf 0x1ae1642b817) (leaf 0xba56d236))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1e6394718a3)) (.fork (leaf 0x19e27c4888f) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1be33c4784f)) (.fork (leaf 0x1ce19c23827) (leaf 0x12b826))) (.fork (.fork (leaf 0xca13424845) (leaf 0x87)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ce324638c3)) (.fork (leaf 0xfe17c2d857) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be35c4b857)) (.fork (leaf 0x1ea1d42a835) (leaf 0x10760740c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xee19c2b847)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xf21642a819) (leaf 0xca58d240))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x16a2744c895) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xe21b43282d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x13a2540e815)) (.fork (leaf 0x1762b45588b) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1da374688cd)) (.fork (leaf 0xd219422825) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1fa3746d89d)) (.fork (leaf 0x18628c41803) (leaf 0x13583a))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 58 [42, 26, 122] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1822f45d89d)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ea39462865)) (.fork (leaf 0x14224446889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1c234467891)) (.fork (leaf 0xf61bc3686b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x12620c09803)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xce19431823) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13ee764ea)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1021f43d875) (leaf 0x10d613424))) (.fork (.fork (leaf 0xc214426849) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1622bc54831) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1a632c61883)) (.fork (leaf 0xc21742d84d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1d239c64869)) (.fork (leaf 0x1422644a889) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ea3746a855)) (.fork (leaf 0x1021c437869) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xde19c17827)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1a233c6388f)) (.fork (leaf 0xde1a433827) (leaf 0x1298a2))) (.fork (.fork (leaf 0x10210418821) (leaf 0x10ea1b)) (.fork (leaf 0x1822844e899) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xb255d2b8)) (.fork (leaf 0x1ea2d452835) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1ae1dc2b847) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xe21a432849) (leaf 0x12c828))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x79072)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ce33c63847)) (.fork (leaf 0x1021842f821) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023c4748d1)) (.fork (leaf 0x17a2844e88d) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1c23646b859)) (.fork (leaf 0x1021e43b839) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xc214427849) (leaf 0xda1ac32863)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xce595242))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1d239c728a9)) (.fork (leaf 0x16e27c4b893) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1e635c69893)) (.fork (leaf 0xde1ac3382f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1da2b45582d) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x14227c4e891) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3746689d)) (.fork (leaf 0x13623445883) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17a2d45689d)) (.fork (leaf 0xf21642b849) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1a625c49883) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c234466851)) (.fork (leaf 0xe21b43582d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xd214424809) (leaf 0xba1340e80d)) (.fork (leaf 0x1d22a452889) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1b633c6588b)) (.fork (leaf 0xd219431825) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1be2844f81f) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1c23746d8cd)) (.fork (leaf 0x2022043c841) (leaf 0x110619268))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1622b448831) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x19a31461845)) (.fork (leaf 0xba1542681d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1762744d88b) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1b235c69857)) (.fork (leaf 0xf21d432835) (leaf 0x105603262))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1722d41c835)) (.fork (leaf 0x1622bc5382f) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1be33c6584f)) (.fork (leaf 0x1ce1dc33863) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023f470881)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19a2b44888d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xb6565234)) (leaf 0x1722dc5a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17e2ec598ab)) (.fork (leaf 0xee17c2b847) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ca38c62865)) (.fork (leaf 0x19e2bc4788b) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xd219c32849) (leaf 0xf15db256))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x5d03a)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ae33c638c3)) (.fork (leaf 0xbe15c2781f) (leaf 0x12581a))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1de39c5786f)) (.fork (leaf 0x17a2744d895) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfe1dc2b837) (leaf 0x10960b414))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1a233c2884f)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x121812))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ae2644b893) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b635c698c3)) (.fork (leaf 0xe21bc3582f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x13e25c0f817)) (.fork (leaf 0x1762bc5582b) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1a23344684d)) (.fork (leaf 0xda19422825) (leaf 0x128820))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x15226444809) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1de39c678c7)) (.fork (leaf 0x1762dc59893) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 43 [47, 35, 59] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x17a2ec5689d)) (.fork (leaf 0xb215c2a819) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1d239c718c7)) (.fork (leaf 0x340580a012223846010) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1c2344668c9)) (.fork (leaf 0xf61ac3182b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1322240c809)) (.fork (leaf 0x1622a453889) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x19e3346584b)) (.fork (leaf 0xd619c31843) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x17e2844f88f) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b634c6585b)) (.fork (leaf 0x2022043f841) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1ba3544e895)) (.fork (leaf 0x1e22c457831) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1aa324628c3)) (.fork (leaf 0xba16c2a81d) (leaf 0x123896))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x1d239464869)) (.fork (leaf 0x17627c4e89b) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1aa3144a855)) (.fork (leaf 0x1021c434831) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xde1ac1782b)) (.fork (leaf 0x1622bc558a7) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1a233c4784f)) (.fork (leaf 0xd219c23827) (leaf 0xeadce252))) (.fork (.fork (leaf 0xc611421803) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1c22844e891) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1be36c6789f)) (.fork (leaf 0x19a2744688b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb4561234)) (leaf 0x17e2dc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 1 2 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1d239452865)) (.fork (leaf 0x12223c46889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1a233c66891)) (.fork (leaf 0xf21a432829) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x640a813024043084)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1a232462889)) (.fork (leaf 0x10218428821) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1021e42c839) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x2023fc4087f)) (.fork (leaf 0x1822c4578ad) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1a631461883)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x122894))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1e23a473869)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1de1bc3584f) (leaf 0x1308b0))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xda19416825)) (.fork (leaf 0x1da2f45682d) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1822844f899) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1c237c6d89f)) (.fork (leaf 0x15623c45883) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xba15422815) (leaf 0x1ee3cc738e3)) (.fork (leaf 0x17a2d452835) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xc21642a849) (leaf 0xc8589310))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x16a2644a893) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ae354698c3)) (.fork (leaf 0x1da1b435865) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x15e2b4558a3) (leaf 0x15ceb2294))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1da3346584d)) (.fork (leaf 0xca18c22825) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x17e27c4b81f) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x14622c41803) (leaf 0x11161b268))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1622bc568ab)) (.fork (leaf 0x16e2d459893) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ca334648c5)) (.fork (leaf 0xc217c2d81f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1da3345686d)) (.fork (leaf 0x17627c4d893) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ae34c63857)) (.fork (leaf 0xfa1d42a835) (leaf 0x106605408))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xda19426845)) (.fork (leaf 0x15e2ac5388f) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1be33c6384f)) (.fork (leaf 0x1ce1dc37867) (leaf 0xeddd43a6))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x20238460881)) (.fork (leaf 0x15629c51883) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1e639c728e3)) (.fork (leaf 0x19a2b44680d) (leaf 0x11e635270))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xb8569236)) (leaf 0x1822e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 17 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17e2f45d8b3)) (.fork (leaf 0xee15c29847) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e639c718a3)) (.fork (leaf 0x15e27c4788b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe21a433865) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xca15426845) (leaf 0x5602c)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ce33c648c7)) (.fork (leaf 0xfe17c2d84f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1de39c678af)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf21dc33837) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xde1ac2784b)) (.fork (leaf 0x17e2bc4782f) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17e2ec5789f)) (.fork (leaf 0xba16c2581b) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1aa2d44e895) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1e6354698c3)) (.fork (leaf 0xe21bc35867) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1762bc558a3) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ba3446684d)) (.fork (leaf 0xea1b432845) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1c23746a89d)) (.fork (leaf 0x15224444809) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x1da394668c5)) (.fork (leaf 0x1e62d459893) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 43 [41, 35, 59] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 45 [46, 37, 13] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xb215c2a849) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x16228448889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e234467851)) (.fork (leaf 0xf61bc35863) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x18620c21803)) (.fork (leaf 0x1ce2bc53827) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1b633c668cb)) (.fork (leaf 0xd619431823) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x17e2844f897) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1be36c6985b)) (.fork (leaf 0x1021fc3d85f) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1de33c5788f)) (.fork (leaf 0x1e22c457891) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xba16c2a84d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1e23a472869)) (.fork (leaf 0x13e2744d893) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ea35462895)) (.fork (leaf 0x1021c436831) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x620bc1682b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1be3446784f)) (.fork (leaf 0xee1a433847) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023f4768dd)) (.fork (leaf 0x1422744c821) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1be36c6b89f)) (.fork (leaf 0x19a2444688b) (leaf 0x13783e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb355f2bc)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 0 7 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1d2394628a5)) (.fork (leaf 0x10d18f) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1c2344678cd)) (.fork (leaf 0x1d21c434865) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x610a212422843084)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1b232463889)) (.fork (leaf 0x1021842c851) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f23646b859)) (.fork (leaf 0x1021e43a859) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x2023e440879)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x2023045f8a1)) (.fork (leaf 0x1b61ec2d853) (leaf 0xcf597242))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1e636c69893)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x14227c1081f)) (.fork (leaf 0x17a2c45688d) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x390360680ca18822024) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1c22844f89d) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x19623445883) (leaf 0x13683c))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1d239c728e3)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1fa2f45689d)) (.fork (leaf 0xf21642b819) (leaf 0xc758730c))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1d239c638a7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1a233448851)) (.fork (leaf 0xda1ac3284d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xda1341680d)) (.fork (leaf 0x1d22c454889) (leaf 0x15b6af55c))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1da374668cb)) (.fork (leaf 0xea19431845) (leaf 0x12789e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x20220430841) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1de39c578a7)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ca31461845)) (.fork (leaf 0xc217c2d857) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1da394668ad)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1be35c69897)) (.fork (leaf 0xfa1d432855) (leaf 0x105e04406))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x20230440841)) (.fork (leaf 0x1de2fc588af) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1de33c6584f)) (.fork (leaf 0x1ce19c31847) (leaf 0xed5d33a4))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023e470881)) (.fork (leaf 0x14e29451883) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1be33c4f85f)) (.fork (leaf 0x15a2744680d) (leaf 0x1388c0))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x11b806)) (leaf 0x1722dc54839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 17 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1762cc5589b)) (.fork (leaf 0x1ae17c2b847) (leaf 0x11d80a))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1da3a472865)) (.fork (leaf 0x15e27c4780f) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1d21a433865) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0xce12423843) (leaf 0x6704e)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1be17c2b81f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023c4778e9)) (.fork (leaf 0x17a2844e895) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b235c6a859)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x20238440861)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xf617c2d853) (leaf 0xcd593242))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1b635c69893)) (.fork (leaf 0xfe1bc35867) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x4207c0e81b)) (.fork (leaf 0x1da2b4558a5) (leaf 0x1606b9296))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1da3346284d)) (.fork (leaf 0x1ca1d432845) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ba3546685d)) (.fork (leaf 0x1922a444809) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x1a233c668cb)) (.fork (leaf 0x1e62dc598a3) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x17a2ec5683d)) (.fork (leaf 0xc21642b849) (leaf 0x11f88e))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1a625449883) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1a233464851)) (.fork (leaf 0xe21b435865) (leaf 0x12e82c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x19222424809)) (.fork (leaf 0x1622a452889) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b63346588b)) (.fork (leaf 0xda1a432863) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1be2fc5089f) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x2022043e841) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x14227c4e89b)) (.fork (leaf 0x1622b454831) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1aa334628c3)) (.fork (leaf 0xba16c2681d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1762744d893) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x131832))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1622bc1882f)) (.fork (leaf 0x17e2c4578a7) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x19e32c6384f)) (.fork (leaf 0x1ce1bc33863) (leaf 0x12a824))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x2023fc70881)) (.fork (leaf 0x1822844e821) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x15a2744888d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb5563234)) (leaf 0x1ee2dc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 1 4 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1822f45d8b5)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x11e88c))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1ea3b472865)) (.fork (leaf 0x16224447889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1c2344678c9)) (.fork (leaf 0x1d21a432849) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1d234464889)) (.fork (leaf 0xd619c32863) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1e638c698b3)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13e6754e8)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b23544c859)) (.fork (leaf 0xfa1ec3585b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1e22c4578ad) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x19631c61883)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xd159b244))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1f23a4738a9)) (.fork (leaf 0x13225c4a889) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ea3646a855)) (.fork (leaf 0xde19c2782f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xea1941a825)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1a233c6584f)) (.fork (leaf 0x1ce1a433863) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1822844f891) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1c237c6b89f)) (.fork (leaf 0x19626c45883) (leaf 0x11762744c))) (.fork (.fork (leaf 0xea1742a815) (leaf 0xb155b2b4)) (.fork (leaf 0x1ea2f45a835) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1822fc5d89f)) (.fork (leaf 0xf21642a849) (leaf 0x120890))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1aa2744a893) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1b43582d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xb613425843) (leaf 0x7a0d40e815)) (.fork (leaf 0x15e2b45588b) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1da344668c5)) (.fork (leaf 0x1ca19431825) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17e27c4781f) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1ba36c6689d)) (.fork (leaf 0x14624c41803) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1762d4598a3) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x19e324638c3)) (.fork (leaf 0xc217c2b81f) (leaf 0x124898))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1e23bc738af)) (.fork (leaf 0x17627c4d88b) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1be35c63857)) (.fork (leaf 0x1ea1d432855) (leaf 0x106e0640a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xbe15c27847)) (.fork (leaf 0x1de2bc5582f) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x19e31c4784f)) (.fork (leaf 0x1ce1dc33847) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xca15422843) (leaf 0x85)) (.fork (leaf 0x1c62cc51883) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ce394718a3)) (.fork (leaf 0x19e2444788b) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xb956b236)) (leaf 0x1f22e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb8c7d08fd51f5a3f347da8fbd1f8508ee1a0823a87a32c3c4848bcf120d0f3e4158334866729ec19943cd93aa0f261d9845e87072ed4586870b02ba229443888d284770c2c11d437d9f7e3ed47e28fbd1f9e3f0c7eb8fcd1faa0b8a1bac95502b90dce1c18b0e86db1f34589435d831a16721a0c9530cde1f5431b4337914a21bc4694335937e19dc34c4333893e14b2198c4d309b60214285815e865f2c240c1855304310bb61a482ec865b2afc551432b8856109c0af432995120c9e0fa8b08864b2ae453c8ae8864700245418acf15d90c865898ab315920c3a18dc90b1796243a189cabf15820f9a187caa916250c2e5028a0702b90bde48d891502c10bc65698b1285df26244c6816085db0d040ac42eb921a2c3a174c3bd07760562173c389071e057a171cfd91fd1086e10d8e0e85c3086c70642df8436382a16ec21b1c110b6e10d8e068327064c68f42d98326347216ac1931a350b4e0c98d1885a3064c68b419b83363442166c19b1a190ab60cd8d0a8557066c68442a78336341a0dac1b519d90a8e0da8cea854306d4674429f836a339a149c1b519c909ee0058cdc84d70784643426583c23212131c1e1190509860f08c8084b7067463c42598226318a124c11318c106f60de8c50848706f462741c98392310a0f6c1c91881066661981ed03323092120c1ed1841014657e805084772b4c4488a3e844f0f0c0ac4225961e1544111c31f06f5088636f86e1163d087e7138e29043b224c1908b0e8437380c0008e04843307c458441eb961a0d8402a836883bf31640538c5a836f31a405e8c6a836b33840bf8ce28337340c6828185830a2c220cbc1931a82350c6978d311a5634746878cf9032b33bc5ae8cf08327344c0c38d14832319e45854115999a332c5aa8ca08017002c6638cb48017086408a81e11912067463d81df18ce06f462b81950326065c0cd81b50322002c7f38fe517cd002e0058bf48323064460141b5836a30320cdc19b1835065e0cb8c2a8327064c61d4195836e312208ac1e1033a044c0de81c9193a327c6468c8718ee31e46358c6318a2310c0f58199032a308c6128c1f1826045460841eb986630bc0f5421983c206740898cb1196632840f78c99190e31e46308c591686316a0f7cca119162d4464641ed83da303c0b98c1083db065460941eb8d6a2c120f0cc7d030231fa0cec11303be3192089c1e103d606740cc8195186a30dc6178c23184a307c6098113182107ae0e48c4483c306f462941df83be07240db8c4683bf06f462a41c9987a000c61f41bd989605d462641b78326067461c4193832e064c61441978336065c60c419b836a066c60541b5836a06dc7f28fe317c906de0058bf2836b0644600419d832606646134193832e064c60b41978336065c604419b833606747f18fe117c506760058bf0833706445ff41998326065460a4193832e064c6034197832e06647f08fdf17c106660058bee832f06445fe4195832630140ca81971fba3f6c5ee419780162faa0cac19117f1064e0c981951fbe3f745ef419580162fb20c9cbfb03232c045fb400b95fa2fa2004c0091736002a0c7c0091732002a0c6c009172e002a0c5c009172a002a0c4c009171e002a003c00916ee002a002c005165e001a0c3c005165a001a0c0c0051656001a001c0051652001a000c001164e000a0bfc001164a000a0bac0011646000a0b9c0011642000a0b0cb0315fe2c6a0afcb0115fa2c620aecaff16062c5a0accafd16022c520abc00b15ea00220aacae50015054e570800a828f2b7c0054145952a002a0a1ca910015050644e8006827f2184001413d90be000a09dc857001504e639b8006826f1cd400341358e66001a099c731000d04c63978006825f1cb4003412d8e56001a095c729000d04a637d8002824f1bdc00141258cc6001a091c661000d048632f8006823f18bc001411d8bc2000a08dc5dd000504662ed8002822f175400141158ba6000a089c5d10005044600385cf0009041600385cd0009040600385cb000903ee00385c9000903e600385c7000903de00385c5000903d600185c3000103be00185c1000103b600185bf000103ae00185bd0001038e00185bb0001038600185b90001036e2d3800881b3169400440d78b32002206ac595001103462c98008819f164400440cd8ada0022065c569001103262b28008818f158c00440c589360022061c4970011030619a8004817f0ccc00240bb8662001205bc32f000902d6196800481630cac00240af86520012056c327000902a61928004812b0c8c002409185d60002047c2e900010236173800081170674002408983360012043c199000902160cb80048107065400240818322001203fc18f000901f60c6800480f703440024079819a001203bc0cb000901d6064800480e7031c0024071818a0012037c0c3000901ae05f800480d302440004067811a0002031c08b00010186044800080bb0214002405b8106001202ac07f000900c603e8004805f01ec002402d80f20012015c077000900a60158000804f00a40004025804e0002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xd40148025032d139e5158aa702a7054c39c44e59f3e3f045868b0707be091409a8f631ede3df47c48f931f3a3e947d78fb704763f147e78fd705c63f547e68fc309c63ed47d68fa11f363e447c38f791ed63d647a28f391446282c55144e1826a04ac5224499893a04be0978a48891304ac1a0448582ba05843a0813088ff126c36b86d5092a12621a0c2450682123c09b813502c1103624d86d5092a2c3431f84e1066e0572202cb0b0cee205a0c6cb0f0ab20dfa096cb1300722c3401b8b0708fe2c445848b05091a036c244812d006a0154018803b004e00a4011800302e60fdc2068405090a2c2c0c6848b107e21340fd8327030a060c2a5855d09c21114238418d960e2c44585866b105629e45388b0901b6123405e86c90daa1b5c240859f08ee100413c82cf03ee152c2ae8b1d092a063211dc23b1f7d138e11d8fbc89c329e453889cd0c7e126c18586d70933124c24c418d831a2c7a200cb0b161207ec193832f030a1574200447f96262c14244812d006e00e401a8055006200ec01380290046000c0b9847f07ee10342028b1109472c2424581fb064e2d8c0c2848d160e2c34208855d090a2c2c41584a3175627541f68b7d07d5128e122849b091e0494355816107a204c4446874102ba18fc222830907d9125e5278a4d163d122e4278b0a88ff2c24582848d091202f4096803900aa00ec014802302e6122c24b83f7081a10145888485161619ac40b847f086912364fb848d161d12765678ac9163d126e415866b0d351266415866b092a1a6c09286d50dae058458f88871592297452444978d161a3c3644495959e2134576449389262c7c2038a5f148d124e09b8a3f14be2b3c58f4131960e1d84098875e89233ea42c18faa86830d045864135826a2c1a247c887028204de5208bdb148904ce09b81330eb9122e34686910d9104ae0958b068273199c31b4135827204d43ae4489960a04b401b8b0700722c3401a803b07ee101458583db139a27541f58b7d07d912165878559070111fe1228b0d066e21cc2be83e888f71044588447187d62df41f6437d8476374c6e78de51bc637cc6f88e011bfe086c1708e231c3e38cc7188e411c7e393c6e58e4d1cc6378472f8dc71cf237bc73a8ddd1d1e37f47458ded05be3a9c6fd8e1b1d720b747178ecd1c2e38f47718e2d1c963bdc71d8e5b1e1239247388f171cae3a1c7928e6d1d463cd47418eb51e923a7c7648f5d1d623b7c7b78ec51de63df476d8f071f123bbc78a8f931e0a3c8c7ce8f131e663c847a28f311eb23d047b58f551ef23d9c7c38f751f223e147cd8f8f1f4e3e647d78fa306f911360b082f7114a21a446b44119612156419344039ec2143c7b143799f5215fc7d5434191c623b446a4245961a234c5e788d084773ee40c68fba832f0f3c1e683da825b065c0538b0502e6008c0138035007600c401b8039161a2c2c583882b0cd60f6c35089d30daa1b44589884f160e205c21a8b1116122d841f181f7161e154c2ae89f7114a1004446891111860bdc095c12b025a1d720cbcb0b089a2c4c7e08b0513ee3c3401a8037160e20ac053803b0cd61a8436a8df700722c341e7844f1d260f6c4ea8efb139a3aa44e48f1b0da2274c7738dd91bce036c0188d59004e34840178ccb04f606d40128c8b004630b40cc81c9037a096412d826b1932328465681df18be31d41328c951952331466c82a31a02066c0c98d2d183e090461881ed048631746388263192232946608cd5054233fc0cb8d2f059a0b646958d3d1aae35ac65a8cbb19a20a7c67d82ad05aa34a469c8d551ace360c0db8c6d04c2323c6518cb9199e0a4c67b82ab05a6349c69a8d511ac635fc6cb80bd1ca2015473e801b1c6a000c0148e4302e62c246a381fb064e352c0c28b6306f2357c7a68e671af6087c1948d931b5608ec75e841107ee11dc7688dc30802210c42686ab1b320f44137825f1b4a221c6b78dad1b8236ec0b08d751ba6373c6c78de51bc636846f98df11b6e38046ff8dcb04360b846f08e251bde38cc6fe8e4105be393c7108e631c6239e471f8e8f1c9a3a9472f8eb91cea3b347458ee31d423bdc75a8f091d923c5c76f8f251de63c1c78a8f231e6e2c447b9854b0b3e149c7938f331e963d742238f9f1bb234bc5838f951b5a3b447d88f8d043e37dc7e58f1b1bce3f441ef8d59168a3ea4122818d0b3a0f5458f8a65080509167dc8b1d05ca09141238cef1b0a33cc6c482a71b3a0b446d98d251b8e34cc6ee8d491bda35746fd8d7305ba361c70e8d9b1c5e36c471e8dc51c96376c72d8deb1ce237e474382db1d3a38647588e2d1d8a38ec76d8e491dde395c7828e6d1e263a0c7908e991e623ab47a38ec11eb23b5c7b88eeb1efa3c047c48f111f263c7c7ce8f2d1f4a3d0c7d78f551f6e3db41a0444d89022c3a223c8b71186242a21ac7d50fa6057220cc173001a18dc205c30b1541101e5648a3307aa2c7c53884038f5a2a5a200c815102e1d043ea815d061622944468a3f12222b3c56483d4847705cc006823a87af254c1eb43e3961207dc2ac8b1087c32c3448c8a7111a90df67db8fad06f90f7e7c08a7b1f050f6e415866b0d310f664df83cc824f049c3af43d792a205720fdc1fb16110f5648b8919163d0cde19b8b0c87a71a645d7869686833efc7bc8fc51f0e3f3c7c88fd71f36) (ReplayFast.packedGroup 6 0x1a84355844682a705cc53c848d107e051c21a8f9f1f8229c420c8153161e3c347b98a791f9629c44e488c3116e101c2498a2b1221054e24d86d709f62c7c5538a5f02a510660b98a79091a20fc0a38435161e19ac53884991392127458789c9088e14cc35b81610c72106224cc82b091a0f4c24d86390d561262251cb0f161619ac415848d02e6004440b843509d22294502888d122222fc17b8867153a04ba0a3cb0f114a28144468146825f04bc51f440d9616210c3e68816826f20ac409412b8a9200dc583812b10562c2a095cb050a0600d401c80311ab200dc69780271a4200bc665827b036a00946458023185a06640e481bd04b2096c1358c99194232b40ef8c5f18ea099464a8ca9198a33641518d010336064c6968d410076307c1208c3103da090c62e8c7104c632446528cc119aa0a8467f82cd05b234ac69e8d571ad604b46348c6d04c2323c6518cbd19a20a7c67d82ad05aa34a469c8d551ace360c6a38d4f1ac635fc6cb8f9f00aa006c71a8003005205cc0998daf026204d40958dd9161a12342278e93088a3bec2298ee71a8e2c2478680db1fa234bc5838e51199639f46ac8d211c860d045858dc3043e2c4433584850a861d042cf8e671f823dcc6cc8fc91b5236fc6e98de50652125409b821d111a10d423b8d71102e32d46bc848b107e32e46c98de7064e37dc6678da51be6149c2a58e01052636ec793821b19ee373c1558de305a637c46938dff1a6a0b846a58e251abe38cc6ba8e411b1e393c6d08e631b6e39e46e58e8f1bc23a946f78dfd05be38847188e3f1c9a397c73a8e8b1d42101c12283d3081a029c25183f508522c7414a828d05ca08c418483e68a93120458744e38afa0f9a203c4e5050204dc4488ebd1f1a3d347b183df139227344e98ea9080e3ecc52389fb1e720de475c8ecd1d6a3b247728ef71e123c5c7928f351e923d747b78f7d1f123e4c7ce8fa51f5e3edc11d8fc51f9e3f5c1718fd51f9a3f0c2718fb51f5a3e847cd8f911f0e3de47b58f591e8a3ccc7918f151e0e3bcc2008ede86532c24194855d0a8f2d840fb4503806a00e401b8b07006200ec0018027004605cc281882b1615140e2818b068a8719ac42187cd102d14fe33588168a0712345868341161619ac242850309361b440b0844d110e10d440b848b0d560ca41e84503961619ac58689c913a6140c21a88171026122c41f884d0e8207ec194815d030a14cc0b086d10c721a82299c887026e143e52b8a5d163d140e3358b0d091a2294502888d089a13a4245883f109a07ec1948185028f244409b8a3f028e0f52274c6d1091a1a84274444d889a2c32280c3d7154113fe17b88d486ff0dfc58744fd9abe35d214ecdad053a36ba0a0cb0d0da213ec0b082f7110e23640a08a4889f71b5436b849c89f327ac4d744f7863e0e1a278c72309e113d65d286cc89e7147458e44f195aa0c2c277ca431796291a099c133160d049e094812689db1c2c38043d992560f62275cad30616290a274c121024a1b22272cf9503163e5a24cc161110e12041e844898e160572242cb09090a2d840fb8559162112162088b1088033b442168ed287c73d847b18a6314ca05821ecc6d713f10d06584818303ee154c58843379d4a3ae2140cf1903123c6a13ccfb509c5097e583882b048a2c3419b88790c8a18fc2424197961204b402a80290046065c0c68b10832f2c440188d59006e34bc0138d21005e332c13d81b5006a32840128c8b03be092412d826b193232b40118c2d033207240de8c5f18ea099464a8ca9198a33641518d010336064c6968d410076307c1208c3103da090c62e8c7104c632446528cc119aa0a8467f82cd05b234ac69e8d571ad6351c6a98d671b0605cc001802900aa00e40968b09160a06dc6368261191e328c65e8cd1053e33ec15682d51a5234e46a78d631afe365c7858b071ca22c3473e8e43003638d400c8b0b1b8620ac3358dd9032e0f6477e849b024a1b5436b8df71e3609e435786ab0916210c4268cb51bce07ec19384111b323f4c65c859f0b4206140c1825f0502149c2a5855d1cce0f441378da9199e3f247a68dad1f623c9c7b98f951f1a224444988871ade0a4c10f888d1b7e3af40b08d7919ee10d46e98d930556204c6f28da505a61d046f98dbb1a4e05742068e011b9e34d431e811f1d52086c6f18d4b1b0a3a541d984911be2357c6c684211bfe35d46d0842d05c236246db8ed31c4a36746e58e331b6637847208dc71bde393c6ee8dfd1cc637b416f8e791bf6388474782dd1c623a9470e8e3f1d7238bc7268ecd1c7a397c7718e4b1cea396c7458e711d423a1c75a8e9d1d923ac476f8ec51df23b6c7848ef51e2e3c1c7928f151e6a3c8c7998f4b1eba13945388a790e9e1d3423f849d09ce2c7a13ccb07161a2c2c24d86d70daa0494335882b1612205c3ea8435114a0f842d0834113ea2e94200827903ee0f8c2a9854b0aba0c2c44682eb05ee138453c8499092510064528b09160e07ec1938411065e06142ae830b111a29141758a3f05ee127453c813486832c1c5868b0b105619ac40b8435114a0f843ea849b0dae1b5409280bd16121b0c1a0827903ee0f8c2a9854b0aba0c2c446891105ee122453c849908fd0d065848b07161a07ec193841108020cbc0c2855d14f20d020cbc12d006e2c1c01c8b0d0076))) (q (ReplayFast.packedGroup 6 0x36b46d78da116ea36622bbce7d123a39fa1b2c3651619156e41288128743156c5448b0e87031844582427b865609961d9846707dd07e60fc8b0884932ae45598b1e83df0c1c2be84d283c32c2c4278b04836b1964361419d87022c3a0cdc1730bc506564a2894102b9064e21484251639044e73e83a11cfd002e0ca85770326066c0de8d01036a0994124800b022606740f08cdd19be07bc13d8c8d199a1a2462d427b98c231e413d8c8d199a31ac3528b0484f7321c6398c85193632b465a8cc28493092464a827b022a32a2132c27b022a09946568cc50016337a2bbc1ad1a5906566a18d410aee34bc0ca8d308aef06f467e82cd05b20a8e0d68d2a837b0a8c2bb8263198a06f41328cae8aef336c1318cbf1969098e0de8cab195207bc0e4c199192106f60cc8249192d066613185770af606f40e4856f033115ee0ef8c5e8aef1574637456f8ade2c146168611185d15be5878b09185e01b4616456d9bea001c6fb456b9c6a001471b45699c8615a472183471c8915a658685691c860d4c7224569961e22ac7224567960a3c2c2468f0c8acb3e040968f828ac73f240c78fca84d73f440048fd284cb092464d826b0aba067463b424984ca158c0ef82488ac7157463941ad9a4206b46908b0b0e8a348a0d6cb071a4606b45884331893e0cc22aecc69017a31aa2aace771d163a3473e8e7f1ce22e2c733454f813a024a0fac3b505f60fba0f8cb0903e201f40fa454d82c215260c0815e89bb129417f84dc8a872c344df8b0d0bea22b4469453b862e0d3417945339626250c22745318292057a28bc001067e0bf417945039ec2145c7b144f78cd217a42f144e9929218fc31b44e78d4e1a721d7c3af123a2c32251c3b1074e057a0bdc58d02f601fe03f84998166057a0bdc17b032d124e5898aa117a62aa2113c3c1044d124620b80ad0839123e3b08b0689171d145854123960a1b1c09184858da605821becb0d052a0a5c14d815f07460df458e447f845208ac0ac444d961a0da40f584db09a602fc226444f957627ec555444d810a057a223c82f058a2c1a222c0a902bd10665a28254880f2c1c0d283df960e05a40ff81d6879b0a5c0b4825686fb2c3429883a506d10dd61158092868314e425284d284bf142c286815e84b72c3c1c2848d16090966497893702c1048e58286c702461b0a0dbc2e706c5065e14b828e80ff0a1c146807f02a70a640af41418dd21bac58f413594a6293c5268a5102c21b8c3728b1e82673d8452a8f62825f094459f8254825b14ec588411f93b227a458f40db8c7e1a6206cc7b10f6a2c7a01dcb09161e06342ac841106f607c4054807d02bd00e64ab8374806f2c2c3a087d3102500a60148b12806b22b40ae402f9f62163c7d940299622065c5848b0501b600dc5838039161a00d400d8e35005e0154018803b000600640138029004600940b9818d161620ac3358341090a0ca40998a7114f203645868a7914e22294502888d023e26fc1e6411f893613ec097814081b310d440b8813091620fc426874d0e9e1d040fd8327025a05740c280d90a960f6c24d8639023e1b5c35786ab09f62c7c299847f07a2139c0b0413389ca0a046ac8d2f1a42332c13d81b5191630b40cc81c9037a096412d826b1932328465681df18be31d41328c951952331466c82a31a02066c0c98d2d1a82307c1208c3103da090c62e8c7104c632446528cc119aa0a8467f82cd05b234ac69e8d571ad606dc6368261191e328c65e8cd1053e33ec15682d51a5234e46aa8d671b06351c6a78d631afe365c5868b0716120634585882b0a8636646d48cb51972333c1498cf705560b4c6938d351a96357c6bd8d931b4a37041a083291f1a087c2428e671e9a3f046ec866b1b863c2c1ef8e511cfa390c0998b0710562c34502888d09c21134368849b137e0f32099c4351ae2205c4098d75091620fc42687411b1e379c0fd83271bee3f4c0ae8f731b4206142938dbd1e4e04b477e83db09360914053863904be047c31e86af0d56123c1f181611d5236141e8813502660ecc2cf84911b1208744488daf082e3f246ce841f1d7a36dc6d9858f085a3ecc5238aa71da627ec2c18f39061238441f3837d028f112c773412d937e0f32095c55109ed036e0118027006200d401b8b07160a2c2c4158039161a19ac2068485161e04ac58883410652036c2468495043e399c6ac8d2f1a4200bc665827b036a00946458c2d033207240de825904b609ac64c8ca1195a077c62f8c7504ca32546548cc519b20a8c680819b032634b46a0803b183e090461881ed048631746388263192232946608cd5054233fc16682d91a5634f46ab8d6b025a31a46368261191e328c65e8cd1053e33ec15682d51a5234e46aa8d671b06351c6a78d631afe365c6cc8da902e600a402a8b091bb2370c53c8fd11ca239f400d8e35000600647218453088a113c7738efb1d2632d465c8ccf052633dc15582d31a4e34d46a58d5f1af6364c6d28dc11ba63794251848b107e379c0fd83271bee37cc0c285270a963804793821b028e10d46b888131aea1d343a787411b1e33c40ae8da119e636f41538dcf05a2378c6928df11a6637fc6a482e11aba38946b98e331b1639046ce8e4f1b72398c6e58e791bc23a3c6f78ea51bfa0b7c7108e311c7e393472f8e751d163a840a9811f07a6) (q (ReplayFast.packedGroup 6 0x14dc19d852c85bb3cb478082dc8d1b3b5c77546279d5a3b1a312cead1d81188e7418e988c43087c736461f9cae39b22b6ce571ce515a62b685688c3b36cc6e3461b9b66373230cc4e51b39185e6c48d9c8b0736246d142d185a235d20d6c1ad1aa115be69a8d508ad706b46a545659a6a352a2b1c5610c4e3bb22b0c55d0c4a3b622aec2db0c463b0a16dc2db0c423aba16dc2ab0c3e3a6a155c2430b063a12121c21f0ad639ba10fc21f04860aac16d8e18843f087c72c42438ab6090c30e8dde8ab7153430d8dc88a9b13c430c8db489e3139430b8d9e89cb13942b78d8a89cb0b442b28d7685a30a9c1688d60854f06b41538d4c835b0a4c0d68d3687b32c2c0d281b30ab62c1a0c4c9c903120f62199c33316210e9e1d8892112520e9c2a6413992a618f40ba87c70caa04e2166c0ed01c613c2029c56100a506660cc82cc83db066465d81ed0ac6334a149c1990526157465e437989ca0de2314c62906f11a2e7af8f708d133d747b846859ebe3dba33ccf5d1edd19c679a8f4a8ccf3cd47a446659dee0b82331cecf1dc919867668ee48cbf3b3c771465d9d9a3b8a32dcea51d75195e73c8e8e8c9739ec74746419cf23a4231cce7b1d2118de16a8e628437374c10d46359baa086a319cdab1b7d18c66d48dbe8c5f36ac6e0462d9b023652005c00b1ad90b660058d6a859b32ec1494199859a066464942cd991e329a135cfc104d50a8e7e08fc4837b06f46aa4241837a354a005c1bd0016355a0e4c2411a7106f631682a305b20b340e481bd19fd18b61208d3e8c57090469d426b9f8609aa11dcfb704750de67d283788b333e842cc44e59efe1392314cf7d09c912367bd848c8acf3de424642e19e120b8216fcf0705bd0a0678282810ace3c4a140c2811e41189e76a86259d7e188e75586219d2e187e74085839cd615ae10f8e5485ab388c16a42d39c3e0b4a156ce1b055915a670b82aa843f0b6c2b4856b1c2a087c715456b8ad638e22b4c5691c8d086e6f2821a853f378c14f42619bc209822b6cddd04850b6e30e82db0ada376c2c18dea8adb15b46fc461d9b8a186e6d886199b36185e6c3856f9ae615966ae82d19a920a9e0d68d32852733440f641ad8ac606b416882a719e6333c14941ad835a34922b1ccb90abb323c65141df983e077a171cc1d03bd09ae171826b0ac63f3a135c26b1fad0b8e171855d0ac63f322aec26b1fa913962728f930aca3e22272c4e51f3912362468f910aca3e1a246c4e51f350b8617085671e2d0b861408f2485bf0b7c2b38f1485bf0a0479142dd85ba159c78842dd85023c7a16ac2d505ba087c71942dd8ad6390216ac5691c9d0b4e16982d5043e38c216ac56b1c7d0b4e2b48e4c855b0ab4169821f1c5d0b4e2b58e3c855b15a472542ab85560ab410f8e2c855b15ac71d42ab8ad2392210dc21b0556160c6f942ab8ada380214fc2e1053e160c6f8429f8ada37fa130c2df04c2160c6f742618ada37f2121c2dd0486160c6f642438ada37ea120c24105aa072467c82ac848306b469441ed83da0b4c155829f19e907b60d68d2683bf09842ae81df048607b4120856e888b3e2c1d08f8c86d3123458242f380022c341b481eb088a0bca29fc1e10a7d056e0bf81af02fa056a29dc0011162223443344f782ea190431b44e9800214ea20cc1750cce13a21e6c29702d210641e644ed82e613da227c17f09d9024e0ba80b901250dd60ba8374832f113c589414182ee065a09aca4d149e050409a40db8cde036a24ac17502710026004849483ab1a6c5d586a083a72c1c0e98b5903a9049e0938b068c2b205458540d38302034a309c767160d184600088668c1f0014451460d920e2c3a305c8171615181e4098b0a864727a4191460580020bca300c0030c5517fe46d8b0c8bfb2364586431b86362c3a2fdc911161d17ce4878b0e8bd3242458745e782fe056a2f2c1870e71178e0ba809286c30d84586403382e600ca0fbc1f716110d7e1af8b0c833f061c0cf41f383e62c220ecc1d9160d17860e98b06839f073c58345df83aa2c1a0ebc1d7160d14b62968b108bbb05fc38042e5800e0b922edc36916190d9e1b38b0c86c70d8c58645d98ec62c1a2ebc75d160d17564688b0c8ba71d7c58345d191a62c322e7c18f15d1173646b8b0c870b0e14587437b86f62c3a2e5caa5162517265548b128b8f002457645c595422c4a2e1c819161517065558b128b7f2a9c58945bd95462c4a2ddc6c9160916e60ba86368b6f1b3458245b58d862c122d9c6cb160916c63628b048b5f206c58542a18d8e2c12131c815161501364088b0a809701340258b0d0bf62c1a0e4c2a104c6335408a8ccb199a335c36c8cb7197632940e48c8b03223232131c263196916b6585882b006d0d5620e832b085210941078213163907460e88b06869b0d341aa81588b572c4c56a87cd092516a641386470d39169e58481af02fa086224dc5f509351696584817703fe07ea2d1c3b306560fc22cec4a702b1166e5888b890a5915be2b78c3084c7098c65f437986f23eba2ccc3791f59077e0ef8c5c8abb1574636437d85320a5c586815f06060df41b4459791aa2c322cac25316be095a1c8ce7d072239fa2a7c175077a153a2c9cdad0fea36ba2c8ced1131e3b4a2c3c9e716091616586836101620d8a2c1cde903c2379a2bdcdbb1b7a) (ReplayFast.packedGroup 6 0x1fe67338b0f1d0e3a242bb8e530c3d1bb656a85c483eb0ed417d86ed03e91216368848486270c1c18947f7961a0c1c29b83608107093c041825287032c3418085da80db01b41c08b0e8feb14dc0f747f386061342205cb1315aa102a3f8c67f0e8618241e1435f961a0d7c5c2836687cb1fc41f247af814a1ebc2be87f1971a0f9a0bccb0902f207fc0fb47ed830e05823c4cb89079119964e489d3163d07260b88d4716122c1c69887550392353c6b144458f12199216ec4450f120b72140c789050118ae0b8862a8ad31cfc2b4421f82e21cfc0ef821f1ce50ab639f82ac8a9b05c40ef854d1b990b4e39f82d28c6f1cfc31b424182e209023f5c171039106b60ef8171035906f60b881bc85b7077c39f817105b63b02121c1710e7e077c121462183be05c439f86208c3305c40ef861889e305c40ef84f08abb077c39f81710ab90aae0ef81710e7e0aac74c456b83be05c42b5455b82e2077c2ad462d83be05c42a68dc685a305c40ef82d0854f05c40ef82a6852705c40ef8292822b05c40ef811489cb05c40ef84e51b4518a6005862c85c70b8c314437985c60de2246c2e30919159e17185668ce311143384667888a199a16fc78905bd0b863c48ef905c11fa62228f308fcf1114799466f8cde19cc0ae47e593a6173a3f1c159044e0c7420b403183a200c40eb47df860e119c1d983e68fbb2c1c2a281d10092013c1e947db853a36ea3ebc805100205823e5c1610dee221c5224745911a1d123e4c947129205723b5cabb0ed5184e21b80b502bd123e5838613176a123a3e2c1f316d607ea3ddcb0700920b0436247b987660cac23843a79cfa0e9c73f47b5961a00fc3804437886210dc58e47b1867e0d140ac47af814a15f41f247ab96261f3456b85c48f5311ac23847a7999a1b6466541ed9d5210040f647a596161f34585840d10862ef440847819ec21e047b147a383be05c41688d468f430e2c1c68b1c8f3f22cc3cec9e3135d1e6e5888541034a14b23ccc09f0532095a3cbc18303f11e567348b0f1d163a343c9c3911ce21e467288e5a879311ac1e4478f9d0e3a241c88e510c3d1e361718f5b0ece1a2c1bc85670f0f08ec2cc82790f0d1e1645288a902b90b6624083b3082d096e10e825a801705c416c878d1a8a1e2c3c2800a8f1b0904005478b8eaa34ba222cb111e4e12a4794417199de05c467842e3888a2c420efc78b03be17dc171478b960e1e2c0ef85f905c51e2e58682e3009e077a3c4cefd08ea3bea3c3cfc704d51e160e481bc8f072c1c01e853900b305bc0e8402980b200a4019478194da29ac0b046df83fe1b7a3bfc7570e32057a3bec36913ce10823bdc065160a27ac5874779863e120421046818cfa1a040ae47338da617c4399877797521a6a3bac6d50dae2c7a3b9c0a70c8e11c2091cb0502c2180c0914771960a1b4432685ba8edf00a402b80328e572c1c2a28b0702de1b1426980410e55194e329849486330c64302447593aa11d458646dd808200ca36dc6dd0db62c7a3b6c08902bd1dae4fd85ca82a305442ff4769872e057a3b3cf6b1eda100c7a68f548ecb21ac30847639eaa3d9a10acd59042a356a3b0cdad0fee36ba3afcd470ac915c62b8835c83db3ac40cccec51db504560cc811503d91d76743875b9cb639c23accd590f5e356a276c60909d91d5e050842b08e11d566ac82071ab510e676884391da51d3e583815f0d82010c38d474d9e823d523a5cd851b191d266d687f91b5d1d1e0b784d88e8b21bc308473f9c220c24709470390fa289a2eec7030bb905465d085fc829b05340a8815e8e7b17740ae42ef82c20bbc44289848e773b2476f41a380ca068a063c0c716391106220815e8e7336346d047378c7a16e239ac5b7175a0a82399c5f10da61a7a398cb0d0bea29dc2e8472f8caa16e2396c9cd0bea191c41986988e570bf40ac4729924e249458f427384da09cc10c472781ba037c0ac460d87421564306472590ee14ea391cb0d0a8201241b0472185162d84146471f8dd207e238dcb070bc22d6c0ec4719860a109c1f74715960e161436085e089cf18fc27384948e1f01345de860a8e1b2c1c2a0816f0e1a06ac0e8470d960e15040b782fd03520742384c5eb0335111e223860a8e0f0a5c0bb828e835306a40ac4705817a16d22f6c86d10fe18422f3c7430e8205721e1c5ed03350dd61e180dd06e906860b181a10bcd1c061b18b7b06cd1bfe14c80b305151bf632286d10d391bee43886108b5f06945838825091616ba375c9fd0dd51be62c785c484130824107832a8def294452981608deb0694583848b026d1bce58486e9065d1bc60f0860a8ddf2c1c101804703a51bb65a283ec851f0a3c5a682908a8f2c242a383268aff15fc2de46b18686037c35846eb90ea14ea2cec4a50b391ba616782d716391b9e41f88210c291b8e17d8604834700f406f81a300651b8618e86048dbf05ac0eb46cf961a010435d46cd85fe1812365c83f103e182a364c1ff04060caa363c1a700991b16583854502de1b0e0e78b6703a11b060ff820302bd1afe05283e68d772c34183854506c10dd605c809906e91ad6162840c8d672c1c02382030bbd1ac601f81b100651ab633d85b88d530d5c1ac81588d4b2804501815c8d2b280444586108d2711d44e08b0c864b100476f418f937a063c41a83248d1f)))) (q (q (ReplayFast.packedGroup 6 0x132426683e692972c4c4a1889a91d305bc47449459cce0ebc734457b9b4e15ea105c1e10c150826104820b0325250658985810afe2f6c2df493f8d3a2e7c35042b9962617242e7849c856b0ae415a815e926f35bc1168d708fb736646d287da89b7136c5af84d68bfb2c344e685fc836f011c0db4931907a3d62458c8b111660572497c04f06c1212e239884a924f11cc49341a9835606a2492c3cd124924ae30e8568809f17dc0278b0681030204045828e92530c1c2ed4927808a0daa492c15302be028c12b4923910e0baa20fc41f169a108248fcd85053a363442a491582de0b043cc49139712117a455c473115524460b585de909f05744278610921f2c3c2ac833b06f5056e0b3815a921b2c3c2ac834f06f5242e4848b05196a1e9c153429182a60a42149c2931213322c0c88c8c91cb363c6d088e48f831fa473a47478a721d1a20bc1590172105a3dfc7bf0f820572158c2e705621e82483c16d04a10a4e14981150f4e32da2fec5eb0bf922ae18387ae88c7118c45549038cea1c22251ce7d094639fa39fc2611b6e372a2b0ce7d0fda39fa140c86b1e81077e0f6886a82cb0594269407787ce01dc1f7417191a60a040b8873f03be1584778426191a6098216ac8d305a915a64698568853f234c14f463591a618d210dc8d30435090e46982428c43234c31042ab91a60aaa480caaf0ee92176336885c87db057c195830107d923fe33689bf135d0c3618686048efb0da43be88f710b123f6588849f050714e4296427d850609f410c406780ce01a414348fb8306141247bc42100e2105a478c5f5160d23be4e685f50d31155673b8554865b2c4c4a1832c91db2c4c4a685c48a1b05b428684d88e9736ec2bd85930e9523a62be824e895312a458847b39ab21ecc6ad48e79cfa24a473f48e5853a36da40acf611ec6299440a47699cfa39fc089876891c700140b048e184aa094416280a70d31237e04284da889f280c22748dd85360a5458e48db9cfa096473f48d9878a171246bc5810b9123563f38b9d0df9234e6ec82c51bad06f60de8d471a9d234674a83c51d2520567b088151ec51cf6352873c919f160455d83ea918f16042e448c5814a0b04461c24f11832dc412648bf961a14dc17e8360917719ec33f815c90ef08141008b1c80f3057c0a980a300e701cc03c887701a522de5868467060e07aa0cac86f032a184245ac8430cd616ea455c46d16391f9e32286d10d3d084e12a8b4504ad082e1058213065518ce1f68b4507dd0136421804c8c5f18cc3178dad1b5e36945ba8d988e3f26dc4a189ae824b1a6c0928698802b004400a8227062e120420b46719cfa39fc1c889351619199e5848429084a1b2438f42e185c219c2156c2e10ccd098613082ac848309046b341bd837a35a2338c7e70ce1158e3f38f4685bb0a0476b8ef085ab0b7439f81df02e2158a169c2d30e7e0b54732483985a639823f4c2d31cbd0a0614087e885bf3bd416f42c5858a20e4583403b903600ea424c34d02b216744244835906a2c4235fc57d0d7d1b7e36f8b068e8b22943a2476b8ed62c4a392c9fd0e491b2e3658b0a8d2b254434a46e78dce2c2a451cb13157627ec551468f8d1e2c42250c4a1063a1b323f6c921094624a43f648158a422052274c4a5076a0bfc27447c58f8a2c22450c4a107820c7428b470f8e1e2c2a375c9410dd515be315856e913f0ecc3bc489d95a6170244dcabf0b7d12b656b85be895712ac256815891331f0c2de489795762c4a44acb13127a2b4c3b548939de60b7a447c0650065222e2fa85d0911317d42fb8360910b24f4589487f8f42176a222c4450ccd21ee7298e5a87370e6c1cf8b1c80db01b4584487780d601bc12948739db621ae3f48eef05010eae41583aa90d3299c7b140d99ab203646ad42179ab2085c6ad48678db22c1203cc07700f6094a039c07300f2094a432c69d173a1a7a428c0bd10a1218e3d38b0490c32b0c2e743ab84c62f14303439f9cfa0e7c73f439b9cfe39f41cd83ab10bf2c3c2bb8b0c875f39f45c58e7e873f0ebc1cf8b0e8d1b1a3416e4035915e00d241dc79b1611208e585883b1046182a42ec9eb137626ba42dcb0703b22cdc0eb4353961601345d885c2868f0d4c1a38b0f11562c3242cc0bb02bd215e127807504a921566d08db68aab15543ca48538086080c0ed4153852e054a428c29901a5213e4a5894f02b9212e01f8360866315f41828330833b2c3c0ce8b7f06fd212618b83b50d99211e41988408ec32b4c0cb46e189561b823a4c7610e920582420c9bf0bea1a6a1afc693137e0d7a279cf611ec6140c27947d79b5a1f5c6d74363961a0d945bc836286fb0df429b8b0c902b147c0af8a63102920f63f38f44905320a453985ce906f2de41f548358ab21a3a40fc305103d20be58586871031106e20e8b7f0835207e1f78b4107d12076058839902bd04de58585e7026d206607580e110322c2a1bec37d1619206e5878b0900be15641bf805d08211c0641386470d310df6380804506f9206641285e70c0d06de586833b036d2056001816090272c34183844c9023223c308416382c62036160824e900f2c342398722900b122c29642c98592093a064c0c301922c72401c68316090f3e2fa83ce900327ec5698aac8fff10140f083268ffb0fac1f7809d05f605623fdc0a307d5) (q (ReplayFast.packedGroup 6 0xe861d08b108097012c4e1474f8032005c00d874e95173a2c32d45939256164c1d446058aee394a1a5c34b0c0929365878e670aee26d2523c7690302236a19ecb0d067a291a135cb0f1cd20e4451b40598582016211dc23b04d517a603685e884c3186c526826089f31a0c27c4a899db60b7a528c5e105bd1e3611c82330f1921fe41c8e7490eb294446d425984b217523b8ce69161e39743348e711ca20e4450c42ab961a0d0c1554123960a2b543b8884310ea048a3e5cad310fd1dc63b887ca950f27342f58700950b031458e4a81822a159253fce7514f73a2c4b84a33925615b2231c29b052a118a3ebca1912ee239c30f87d71255283e728866893ab25cc4ea496f9b0a36342c18a3292133b2c76f46698ada28644bb85771cd2187a1d4cd8509e20a7449543a391ba0ea41d142b185620abc3d0464d8c9a2c120cac8ad01ea065231ac8a90cd22422169c63505a5086e10d82d28c6f18d431b42a3843618da11dc23b0545196e4b7865a92e725bc75b497192de3ad2120c24112e506f60de8972853f374414f49659aca25c2481c46b141d1a0645386808efb279c3be404d809a2c2a308c9fd0c21212e4258b0c916b259458348af916a2c123f8c42b0b1a0ecc24080b3063e108a198c01f00360cc23dbc7b71615187645789028417064410544a191521fc21dac3b5094115a630e856893a3080c2a44937926e3d8a430c9d110c118b6316856894df028c06949c5938a3d82536ca5b1ec529766db861a91cb297447243a38746054a2a6c00502a509862a6826094d704640ae4a6789fa160a30ec619053a18720ccc19905bd297e0eb8b310bbd07260e4897092ef3a244bb47b78cd6210c3db4a5d949a36da18cc58d063e120418c834b082d23de5848d470eaa090a210c8f70841295e1d9846708bd013645d804c94a3061c3b44a4f8eea24fa526c5931b3128fe51f85688a933d847b183e30a42147c2a44a4b94a2221c5244a4780820d923e5c11101f604143e549cf9eb200bc3458f411e7204cc4e742bf84020afa522c5631eb1290e1b08a41809e1a6251fc9f70c3928467298b0d161e39a41c889b491a739f473f88e711a51fe66988b071612351c3aa8a10875f25dc1d787f8946f39c450c4a33853a36da340c9eb0d021c7a518c18702bd28be6e7829e945b028c2d147b78f6e209c30548f791ee216602e88589453358c4b84417844e105a50ec38907010c6618f82270632105a50cce8712ed284e0a9815f013e09321d1c3a311b928462b284fc941f02942d142e5859e0b92505ceb11d8927164e28f62941309445ac8252940713f46c749ff81661c824fcc1770a36067a248c7210922054a4fbc4fd0c2d26561d9893386561262338ce7d1cfe19c44998b1e8c9b19344ca49f39cba39c24f4ce8712ee3ac21cbce7d072e39fa3c7c78f12ed279602081d093c33b14439449988421074188849893bb372c13049d9961a011c1c7836493af32845828cb50f4e18624eacec90cc60c9422288930cf220f47ac89cf9ed6159c3c3436786ce2c324e3c9c716250156583820300aa074a4e3c4fb0eea2ac42e04605862e18123c6c8270f19118e586833908c51d763ae897686cf176c59b83668ab7156c2b449c58a3e14840af45e19d663b142008eda857f0afc2f049c38c12066a38ec71d14ca29024e0c03f006525fe15e82e48c4725fc121862313730e4472849b58c3e188a4d8c86f102126b6586846f06c126a6383807e934f02cc21b80d291072b242e045ef8bde1b4c0ea476591061d92078c0f106c126864448698933f221c49085e8933b12140ea477197721dc23aece69161e2c3472983910eb9262e31f86550d59125e4fa89e1092d03ce079899c8f1f39a45878e5d1ce21e3a2e3c9f30b8d1dc607d81051315048e3b88122933b03c40e8411f823e26ba43ac0f90202262a329c63f0ca5184643a888d0c2126662c78196810f0b144158086932b041408084850b6e2e943b842b59b5a0ad46d7498b8dee292427788870e3a05824c4c71d09dd261e0c0816081ab24fc06a869c9307219434f85f903a126064bf8622926f296c5308b1e8ceb19d42f5869885d72c3c1758ba50bf52426304870891a724840b045998db20b9213cc59904f123462c08abb09a51e36323872d0b760742310c937121232845828cb50f4e18820b8c8d1126e24240b842d591a2242449b82d4805f00bc3c647a3926e24243d1462391a2188a10fc9371212234c10f454d921224dc2a6465b91a2196a19bc8d1066d06b648481ac85b72344484893711a60b6a4bfc909126e188230cc909126e1862278c909126e13c22aec8d1126e2424469855c8ad724242b5455b921224dc2ad462d921224dc31642d1921224dc16842a792120a9a08ac909022913f649b84fc89cb24dc48484e48c5324dc314400b926e002c6c08d96847700bc11d4279805e09e24bbc8d11d3925ce49b8d7c92e324dc6bc496f91a23a824b4c5810b79259e2ed81eb017e054a4b2c2bb0402075a2ddc9cd0bf21a6227ac4f50b7521fe4488a488e4719ac24286a288c7118c43f40d588ea0d82063c4d7018e134c06a84d685572c342378722848724dc46889090486188c4a282aa8f0f00bc1bc8786810f2c1c0b4885b010e09524afc937121215ac27e878b05a1186e30d826091332c4c55e8898899b) (ReplayFast.packedGroup 6 0xb1e0bb815e856302ac390427182a60e6446e41fd834a1b040fe4259905a173a0f3c5e715a1034606882b083cb0c441c241af83c20862089ca190ee20e5c08982b5125505463f58a291a8e353a098c2c5059103364b6896308ce22241ed40c58cd620ac098882b133902361a7808d1609024658987c306590236184808d0952024406283070cd620ac5898b0d079e210431f80c90b5a00d2064cb0d0bea26ec589894311fe17444f68a7914e2271a062cee7060e03146cc829d01223284335882b011a12f479c84b11ec2127c7a684a9161a1cb4477895b196a3944149862b037a002c3188d851b2236946dd8637161a1e9c7cf8b131b8628bc6a387e91a9e3dcc566891f13ba396c2aa8e770c72196c4af8617125619a44ea8ebd15a625b42e04091811a12ec25b84a7090202442548b13061215641ba8a9b0e4e167448e8b0d02e601940148033153e054c0648095025e08b40d7868302a21c3c10e81e1032a11ec2d08a13043207c416282bd167e0b1c07e826f02be00dc0698681086e03340ce41af8902129c1e540c9928625244a383c50bce117c549810d15dd031604684a90b55030e3a488a3133208b4390409596261f0c047cabf152101ce0a9807302bd0236582808d091620d42ac808d0b42167c589808f0fa61d0c3e4880f100a2ef43e1822d09022c3447e852f0996131c57282970532237440e819d070a017c04a815e811b0c1c04640b18b1a2bc2046caeb1b322c4c04787c31b0a18a414e8631045a12047cf8559161a39440ad80b1161a2c4c04787d3128e22ec0648b0d1626023c3e987c9094205cc1e2893d0f86056c1168aeb090215641ba85a102b2023417c837b070a107c02f80c302a603142638a94819320ac4ad88ee816323f473480b11626023c3e1815b045a2bac240855906ea032402f806502b20be40a981af018903260ad8559153e0dec0468727123a056429680290996131c06440b1994220ac33587a7139627342fa82930bde23bc0ea88d51ee60a0c31583e31b862b6c69781bd05461abc353875f1b2232d43ed891f0f4628bc4ee86170fd2396c4958e750aaa19a431c865b03ce017c05885f5025a132c263813104b22b92058c52d03ca0a3c058815283cf029c58685f5139a0c24112819d06f63d3410e808d03ce29dc15b8a7914e23ce40d8891d09f6089c049845d1dce275475e8961130909662a6848483cf2c340988258835f132c263812e8193054c09740c58a5a079c0f2828e811f120458983090ab22a845de848b0e861d0440287c9025a167c2d08a91156e2ac4141868f098214bc265815b0f320dd430986830de2023c5508bbd0ab2122c3a187410b3e16844028b130f92130429782830d1e2c345488abf02b60c240968ab715621e6430986830de2115c1ba84810df216241388a0506160af459f8681163a206c062806502b202341c280c91316107a062cb4d0612156454f8151033a06bc0a983fb018a034a047c4f7011e01944244799961a1d0c3a087c9177a19ac4e685f50e1e17bc46a849b0ba2036c2ea884d0eea179c1858143125a04f437c816115e21382309c4810795023e59f82bd06ea120454f854703e2023c0ac8727005200cc0a9815f0c2603f405980d289ef2afc2c087c90f32017c032815900020be40ae8153049a029c27b872f12b91e6655f8581153e151c0f8808f02b21c9c3cc495d817a0052047c7c900020234047815d06f60e1c4ae8420954320ac2e14a13953e2a840f881590f3300a4509452595a6124a138c4cb161a0dd40ad84810ab21be450286810a4a09c4032884884e306bc10c82710f312576569872f13e2224432a895d1309056e114815a8b6316cc5d985b095e30c7c47d4aef820e0932576c15908fe056a54dc37515360562575cb130b56281c50288bb0f492ba64e685f504892b864158ae0895b2c4c3e684ac95cf22c442e4ae5825e094405388ee95c724740ac8065065d2b86337860695bf08340af49cb83c22b6a2e7c9cb0b9d226e58987c3113523f6250874508690b2646082c887bb069447e43cb87960f7417f8add8e4e117a3b0cb13127a1d822e7cab70b9d2b6e415866b0c292a86184808d05fa05424dbc15f05ce017c1c34151961a26dc0a84283834a0a0a48ec1b115410ade096852c82a32c341bd8387114e24740a88b0c8567061410c40d1856e0acc0af40cf819e03440cf4ad18e16174a566c75f152f1e2c51441af952e06bc01d4acb9ee6159a563c20d0f8921a64348f60958701940ce4ac1879e2c32398cb0d006a1cc2556c065043101ce04f8072955301b42da47bf904a1efc30348559b1a21544ee475f8ade1d7c4b241b5908606d2058c09501620e12408c30b10212a9e0b6812f0116136254fc09501620e1a38bc297153d177638b85dc952f2a5c1bd4aa5954601fa536ca6d1ec12a8e02f838f03392a860d78158953f05b40974a9b80ca1ac254bc08d02b206c401d4a958a6a14bc26588dd025d2a4e3e188250b851d165028744952316fc5ed85bc8b87181c5d985c2945728ac5874a8f904e239e33b86068e932c4c4fd85aa8c83399c58786570c8239f473f88e71cea24843f48749151b36dc14f47b7822a1edc65b4a2b9ec61524515891b05d529fe3f48a7e94872c344ad895908ce290a543c5f10da61a6a4e1c673150d119623284771225))) (q (q (ReplayFast.packedGroup 6 0x257c30b892b0ada28644ea8f39072e184447c88f305421c1427d87210316118a062cb0d019a1702061c481162603243ea87d3045a003425485ab053a36140148ca1052618ac0de8d911b3236946dd86290c5e00147298637161a0e4404685c7105617bc5c98093093e3d3425384a50f4e3e7c2ac89cb0e0e03f40a1858f15a62b3c56485a1021a031475e8ae703aa3b9c36b8cb51ee606b46e18acd145e351c48f87e912be277432586171cb624ac2aa856d0cb628644b989d51d923ce43318325072e224c06c82e10cf20b8c11d82790ace3dac7ac856310d617841218d2f13b2030c1888389067a105a0a1c0fd001a12a40148005161a02345c980cd0b8104f62ac81e5154604340a98b61059e1c8437f80b902be1674032890f06fe151c1fe87a1011215cc1ae41078576076a07ec00d0052001404685c710562e4c52140c9801a00a40028b0d011a2e4c58980c90e861d043e480cd1521032641585c2800b003425485ab053a36140148ca1052618ac0de8d911b3236946dd849f1e9a18a431785c7105617bc3d38f9f1626156447785f50c7e19140ea83e3196a06b4566891f053e0b4c07e822d0fa604f43a185e70f923dcc6a38dc310de1d144af89dd1cd2185c41c892b1cea1dc431c87950cb6041c2c78ad315323af406489cd0bea12a44158b13097e12e453b83970dee289c57284fb0e220a5c0b08005125a0d5406140c99e72275477380350192095c22b81950eca2a8c12d821d02c2061c3be410796261f24083413d962603f43e9822d001a12a42d5829d1b0a00a465082930c5606f46c88d991b4a36ec314862f0f4e20ac2e385f503aa15644778cb5035a2b3448f829f05a612042f7864507c618fc4e6849f1e9a3e7c4e58f7312b623f47348dc30c2a27746a386af1072257c12b8e750c2e3b9c31c87951256196c3b881070b1e2b4c54c810d1d7a275479c887d14ee0e5c37b8a270baa13ec388892d02c1041e4b685c081fb00a441585c711de18fc58980fd12da2a42006c08d001a2c3429b8aeb0ab22014083822d13961c1c1a58835123a2c342be88b708ce02742d1410d8e0e079455240c5961a17dc444836508da0b9c19689fe81272c342a4846703d5003658981070faa1f4c116848115d60a746c2802919420a4c31581bd1b2236646d28dbb0c5218bc2e3882b0bde1e9c2ac88ef0bea273432281d5196a06b4566891f053e0b4c4ad88fd1cd2024c5ed8f73050634bc6e187a313ba185c41c892b1cea1dc431c87950cb6003424585e7056e1a3c43782590baa174427d8143027a24b449a8161070a0c7c270400d96262b4c75e8aeb0b1e20ac2f788ef0c8a0f8c2fa81d5139a02341a5815b1f3e15644e582630e0e1abc0068f4d04ae3b9c4ea8f3910fa29dc1cb848f018a13ec002814506aa01fa049cb13020e02346c285c7005232845758d9902b60a7441588ef0bea07542f7864507c60a4c3d3862b196a06b4566891f12b623f473481bd1b2236946dd86290c5e0a7c16987d5045a3e7c2ac81971e723dcc1418d2f1b861e8c4ee8617107224ac73a87710c721e5432d8319105623bc2fa81d5014e1204046834b15d6056c589810d140a0c2c2f381731396098c11381590e0e1abc35380930afa25844c2821d121a017c22485a286333af40868a050616179c0b9826306321aac7a6861d1dce27521aacaa30ba9095e01a88fe801b0c640068ae2821b25b42e04107905615640838b130b8e00a441588ef0c7e03f44b68a90820f2c3429b88050b8503f64a38136805303f425284a706aa03f425485ab094e12943938b13021a163c24083750b3a24740b98065005200cc12b822d153a10d447e81071219095e07e84a916260dd42ce80650902129c2528727123a00a42e3808d0ab21c3c0f081f104ae25a4481435595362c3212bc9430791043607e84a9094e12943938b13011a124c11687d306ea167448e817300521f242e085810e2e240a07ec08d02b603f4586834b153503f607e808d0ab213dc2cd40fd95d6056c2e38b13011a15641aa80fd0b1e2b4c5ed834b09020dd427b872702b205cc03280290066043454e843511fa041c1bd410d811a0d2c575815b02b2019424085590e1e0784383807f064e0c441c383b3084103f61aa852f02b6167c589808d0ab2184c3e987d5069612041ba84f70e4e05640b98065005200cc21a830b0f921d142e0819d06f616042d083110e2e09c4039815f167e0af407e89a6820f0874188819502a61c84059840902be117c0b68107021a095a309c35515d62c4c0ad85c7011a1c3c24981e1140e0d2c1ba84f70e0e1c9c0ac817300521f24548858112050d56589815b0b3e171c0468559045a1c3c0f086130b1e2f6c2d0834b090213dc393847f00ca00a40f88219064e09bc1aa896912050d565898ad3078a0d52309c5c7045a1c3c0f08b1302b602342ac8493140e0d2c27b872708fe05cc03280290f9207c454885811205173e0b7880c8b8f19ac582454d8d4a16f2292cb130616149227bc34b06ea24720b3c16702b1132e46f84d281530dfc054837a898f20ac47344c18cee1bd2159c1e1056512de0bb8ac688f708b409b43cb886a16f2061c15302be02cc061434b87820d2a0f2c38903c90e6619b865c835f1bd40d7870e872f29d443040d187120e3c068432d871a0e8a164cad90b8d) (ReplayFast.packedGroup 6 0x20324c8c3b30ec9066e3cf8b0d12d222cc0cd804f16220d0c086498b961a0c1c17483e700ee02742ce8812930708b42e2492195a621bc5e185c48faf28643eb89211cf925a63438b0a92c321ac2008eda8f3f2c2c4a68687137e1e7a0b1c2ff03c901ce160858102c60ba403943c38e860f0a4afc0b314dd219e43380d292bb2c1c2f385d292b71f0c41386f08183001458340b5816a0304268400995060022236c9eb08d9139e4a484e6927718f449f4937961a0d0c45b400993ea00223cbcb090aa61e5a2e6cb0d0b9a17fa49ac21d1122107a497cb0d06860432496c6a1127e24a60278b0c86bb19ac582429b85360d72488cb0d06921b3a481c6f900722c4a1aec51906b91e6e0e980230a8d145628a81928c932c1c0b581ff020518ee31d86490b7108963cd822484a315f4128470991521c222fbc66b0c8a2734368837f8bea20ac35142c7961a0cec4974241848235640de87eb1a6234bc5b68d5a81cb06440724051960e17dc02841af835e2c2a043c827010d0ac61638b088027004c158426184c2024a05dc0bb16190b46168837e87fb0ff4588411382262c3a480cae116152046077881086f708ac1bd40c981922c2227dc4fb162117062e08b08832b27f40ca413d905604f2058c55f01610f762a983dc85070a0c58848fd95262c2a25bc4b71611131e2638b0a836b06d458248f995b62c2a479ca8f161523a65518b0e91cf267c58748e5927626c246fcb130b922f542de48dd95562c4a1cbc397160d171e2e38b1084b329e412c415b894e056a2d8c5b11609068e1a881a28b87170c5854745928e1d1221cc4391da1235658684670d9d2276051846290df2274589450181d603d45898ad30a01218600d801702892116010801d028920de58587c3104e170a40ec47f05210a1e0f08843050d200e18084270c651cde4ab87368d3b1a7416289828b170f5418d454f90061bc20b1c581157a02940b143858b16162443b43818656107a1bdc0b90a9d01a626c838103ad00b61c2802d06f501860308069141107be0b7854503dd1b0e3618b06901f283c58640fd81fa2c4a406cab5120118fe31f813690030b9c1b943cb87962c4a1d2c3a502a50dce5878373167a0e123fdca9116251efe18384e285eb2c2c2f387be81070bd41864073814a0f9c1f58083016a01ca0c4c99113be0622247c57d091d01e61e68078891f0bfc2474443888621da127c09d0456093a300c4850c59175648d860088d304142ea4129825229aa03ac46908c221da035c07500d60a22038c07b00e20a223c3c29703fe067a327c16f0afa2304474444185321e1a21cced3087211022eacb05090a058432785b2810f20ac04385d48edb1f0c55e85c8870300c43b640bb86020e0405d86328f7b0c1c35f47ab85f60f9a3cdc34f161d1e6602f83268f2b11ac04d83e684a3028c12847338e6605823c3c0a3049917365cf85cc8aeb15d422187fa8f0715041b142c78a8e07e402f82c68efb08242a341cf83f200ac10c4059960e0b040b7805916ce073a3b8cb6703e51d96051875f88560faa382c70516251d2e58587c3105e1efa38fcb13129a1c162568bd90f550d2e55d834a8df72c3429b8928844b2c3c240822481a30b9c06886ed81462822331cecb0cc6111433c82e3047609e42b38f6b1eb220f4449869788023b7a340c5810b9118b60ea86a10d36029c23a83e68c3b264c4cb8b1e8c2b26fc399461396261ef456a830e8c23029c05283ce875b0c041b543a580be06321d1c29705320e8c1d283ad02bd06de5868541002e00640db4393872623722f1c60b03c200ea0f4c1e90b3514ee185815d007214ea2eac6ef02bd07f60bb81fc872f06941cb45c183fe17022e3c55906761e6a2e0c17703f110de21b849882cb14e40b2454d961a0f9c1b080a7148113f603b844c89f7156414144f7957a253440044e5908a0c8a270cb09034a156406444b9857609521fec55907f9123e0b7834088db229c38f4463906e0fa2210c62b1612351c6a78acc881336343ed8da70e9508361068b0887fb00141418b0687932c1c29c816f0d82069408143978a721b7a1c3c30707e10dfe149862b1a9e28a46c784e511ca024a15fc2bf160d0d967b583558ace1e1a1a5cb13128616f219ec177052e0a2c144822d0de10ac623f815305610cce166815c865b266c3ba431986ea0792130c4f104c10ade6cc862c854324dc7b0426393e2193c4c2410394be2c1a07fc0ff0206074204cc0990b9d096e4e680da842b154c19941e58b3a2bb20cbce511499065644686fa831702742f141459ab2356c584821515bd050e58987cd0dd904f658382c502de0742086cb0d08ce1fda07ec7cd0b8903665898ad311d9016602c8b06819b2c1c16087828193080c02f8546818b2c1c19586c91221030e29c8b1081270a4c3158d4f1452159427e896f1b0a13c414e861a800b0d3c5898005012a25244a385e715262c12046c5e7152500a64e685f50d2d00365898abb0a99001658285c71b0a18a47cf8b13011a00a4650882b0f4e0a4c2f7862b037a3644317800d0952127c5c985ab1e9a366414e8da51b7600145868e5301260e4431b80c9045a1f4c3ea84810186122c3a1880b0bce1f247b98d470b3e16846e18d4f145e2b343f4891f0c96277472d85550cb603142c78ad31d7a04f45738ee7196a)) (q (ReplayFast.packedGroup 6 0x107223ec47d084a107a3a5c7b3130d0e061d983808a7b120429e47358c8e1a8a38dc8310fc9024e6a38b09160e34c40494715890a0f7a1e5c8b307951c463e685c88d9f199454346bb900626a235cc58f0b9118860bb81ff1325048e4fd81228c3b0f5455a87e489bf180c26f461b92422c4a1efc82707bd0f3658683cd0a8206dc50e815e834327ec525417d82fa06822e9c5e70e22174a30ccb130fa603622f1c4a901b116d630c829d0c3515fe39a8b048aeb18747694555810e0352049c75501251536240899487b717d41ed453d961e0ce440045238b1e231a24acb070a8a125458344638656118a260c2090f89125636f86c90656011c38d4459814e1ee21f2c5810ff50f7e321893e8763190c0b043698c7a1a621afc9530e5d0c362c088de86032c3423980490d750ac610482b08573092415c40d5925a0352078cb0d08e603c217dcb0904061e6217cc30704c90bb61d9871885130c2c490426785f20c3211bc89115b22a0c524423189822c2a0fac0a10ebd07664aa89571616179c3a541af8b020c1c1f2408d9ce201f650c87d71cfd01c63db87f880af0234585404f893e166a013cb0d00ae14dc584822904560bb45858683060e009c4a1810d08ce013c0388b0d045208ac176848f0d9e11fa038cb07000a2c3c03e884b00e101f65868467045208ac1768537116e15f4183859d0fea08d40b685a280e326ec2d6882b01b62b9a013c0570afa2c341838537161208a411582ed16161a0c11680710e1e078408688b708ce262c0138023133a09ec2688177011207ea038c057161a08a411582ed160e123c46a847e80af2c24586822904560bb45858683045a27ec02b81590696119c17d82e900e2015c11482e9161a08ac0ac82fb08ce2c2c34187a5045a1c3c00089fb161203644cf81f5100610ac03e8b0b0d0608ac114805702b200044ab847a80fb15fc37c87ab014e029441581370b7202f435b86b90d4e0cf400a8865125a057c4d2835f07620c6a038cb070a82069440386ef017601c42c087ab00ee08bc1ef815e80e32c1c58684670c6608b42de89a3133a1b240eb82c50462153202bcb0916161a0c5868057078a250c4ab895508f6233a02bcb09036227ec586822904560bb45858683045a17142de858f0b022aec233807d13f62c2c11685bd15762c3458486830b0217142c781b1045208ac1768b710aa6060c02b8b090d06210c13987ef00da1dec2da4057835e01b402b80650ef6008c0ec870f1056078401b8797051202f42d88237076602f45878183161a2aec233817300e2099c586853d0b420822133c633092a0c045184237817a2c3c586846702e616142cf85a108ae01c40af8187041212520eccb0900462c3423381b1160e15043cd858513221b020d7cb090306154c5868467036208a411582ed045a0cbc0fb82d70de220ac1628b070b3e150402086dd0d861c5422c82370aea25ba03ec0d90766264403e836913d61dec0c68b0f0bc600ec1c78559058a099c13481af03b2107203ecb0d161616f455d846701b20ecc40185811322050c2e2858f11322c240d882ed0d0601f402b802302be17b44158523161620ac01b4523867a02f41d98b09036205cc341806d00ae019401185b50b62057c58781e1030e05dc24a859f0b4208240fc83a10a460d8c473848480fb2c3423389910766200c7548dc31a8e09040058b09134e10846c9862f16161a0c4ea8a2f0436394c3f4891f13ba396c73b8639066e15544b884010cbe3af476481b105da3e7c3d3807d161a1ac4650846713220ecc401814508023b7c6cc8ebd02663d347548d85053a370c72985591cce39c448d80411a5e3dcc65a8621048625dc31281ed05ba0b7c2b182e106c9246e58681b105da1174019407d8a8e1b0458381af00fa057c22e876e919f06c4583854100821bbc4ec832b0bdb2c1c2a081ff03a50d967ac868506c9125655d85811236029c24a848502ba22c42f64071814601c4467496f887a21da48fc421123e25bc4e38d9893b308dc3618231045e118a11bc235046e118a4eacd47048210846c9857b0fb6363c4e3c7a50ff126c65de85d6934f045465a499f9286228a4cec235046e0f924cdc04110911f8e2c687e2932f2c1c2a0859d02de2792489c36913d6244a419cb0513e206d20d5c1ab06921b72396cae9161900a639688330c8e2ebc01443c3962627ec44c40e181c200d41e146518ca226344c24993961207e459e81fa8a63016c05f85311325261e3ac89870289264e0658a8492d327ac45388fe92370fac2318475161a229c27c41d9960e2c24364832b03ee05a401181d8901711ac3dc46a18d422c4a3cfcb13128e0032350c6a5157a237a306c54b0aae2c7226fc91b063505ae0ff816b03b50c8e17f8340851716042e4419b817a19641454073929a278c459896900e626ba0aac845074d01ce039819b0c122c12039c073161504d61a18b1080e70464349879f161a22cc44889e315a625340b98b110e86265c3cf8b0d11662c443a18b070a822c240d2894d023222444f1860d12d20d0c2cd84a912421bbc56985c510160c8c46e81550b0220244c18457022e1a4c0b9853300e602ec0a98a09014e028c35086c102be04d40b48177033e137c4c98b04932f0d0c5838b090a820694306859b0952129c46e85811376262a4c9ca4914fa) (ReplayFast.packedGroup 6 0x8f611e86c9060e18ca11ecb11034a15040ed85f911e61d440e941db9622209c0ed8b0d047a0f9c364847087cf209c0ed8b0d047a23cc0d381e100da10441938b0f161a229c4df81a70a7211c421484250afa05bc1f383090ba21d4c0eb88b50586183211ec9bf0cee029c35186ab1609076e58888f30cee078403681db034e2c4c1e189fb157a07643b686130b4a200c3778141047a192a0edc541034e0c1c31986c903de05bc3df84e3048e167402081da8283163c0a0807e947f26fc01c87988d2b229434a47838f062c32339c94d0ce506a65838159035203322cacb0d0a820d0c15580d482ab185c4958e53161a26d40aa8242870f15f41c3410f8212043c2ca4a3792ee353c6a34a319b320a7451f479394f61e4c4b84855853a215250ecda114270a7439f43659d92197c76f844511260d92507cd85138d27fe16f836493fb0c1c1b549f584d6203a06cc4a901b1108e19583b3084518ee31d80568c932c1c29c86489277209c49d4735904e1cd2429c2c102de14e40d288528bff287c51185fe91172c342388475111513fe586812509fd19ce4df867293db39742b648fb8aa623ea34ac8710d2906ce0d98b0893cb2c1c29c80308ddf2c1c0d285410ddd236e7b08a691ec5234e75e85e090bf2c4c1eb87048ed3236c4698b0d07222c3a251c7690946217a4efcb0d06860c024eeca8b076e196a483c66b0dea2c2214bc297120d1bb614c86ec93b718840af472f8e9627da2b8ca7b12e20ede4a28e70854b064c2c482a486c72c3429b86fb06c61a4c520416582b216740b2418b81720edc0c542a98e5e1492146c0b30b120aa414642a5854a146c2b8490181da03bc3ea890086fb0df41d18b0c93b314e40b784db09a212a42c0886e827b20ac58385390279259616282c10d3102fe36081b9060a02fc2684929895213ea1e9c3d30bf317e44944293852625946a382388ee31dc458449d58ede0caa158c2b11611273e435899e938f299c14e873e936311ac35f49a7960a32d44d349ad87ae21ba4d3c7a70ad52696514878b0229267e2b189ce933b0f5c30d401b8902006c1888380856310ac21382b0918b120419c8a5690ef276c4d989ae893b092424e85c88eff27dc3c586168e0715f44624587840607fc2a6443387661dfa217ca770e050eae360842f086621da060cb110b8e03021cec3ab16150e4e2c38aa884e309c41ce815284e30e4c138494f8f461f6a1d5c5e7075513664f1894f1309135626c8b7b09a926566cc829d1b422a3208ac11512ca351c54043af8ade280c1d78d2e899f18a4267498d8ebe1e8c31787db1319264e15c8b1286970d2c58941ad92ee06b24b8ce8d12e125ce74689728cb73a3432d48399d1625ca2b2c8390ac9262e41c8e768fd31fa42b2429f9b720a7a4c1cdb913b909061208d90913309046c9400b8482002a0dec1bd1b211e8e0de8d928ebf06f400545838f46160a30bc7a30c2d15be3d18d8e85270a4c2b7462b852618aa08ac1150add16d63af815c85a30b442da428985122c4a009c0170025098616882608437086c585481f8a6e207a3dbc89916210ee64a683b8809f013c588467d86ae1eda31dc67d0c751fe63fc8b128edb1db458941af957e06ba4b7ca1d16190a6e2b9829a90532b14414479f81de1e7a070c0e301c1257e4cf8b128227044c3ae44f589ea2c12408c0eb1021194e4a4865282fb08a40be479d8952260a1eec3dd162119ce453879c843719cc40c40719a8e09040e4895f1b86086c517898b00e225ba267c62f099d2636517821a899f133c10d498b9b261f6a4c3cd99053a18c2210ccb5022a10824bbc1150c5525be6c98d8f0af510766cc829d0839257e0058d930c5d17662ec8b068507179c1418b069297160446e46c393f61ae2278c2c50d850e9e50c861f074e21142b442b789e20ada0cbc197161901f67338e71161e01f41358e5090972e4c425859c924329f452d87ca923f2c3c1ea8b1f14fa17ea05ac305016a0fa248dc1811389164e1d0889916110ade2c982b690972c34183884a85e70bf4179408b811604ba478c89d10d5207e586812d0a7223c412240b7884e207a034c069016e134a473c1e10e1d233e1d98802918f1a0c23648b389021e22408c0f507ae204244ecebd03d9226629c81a50b352206585866b0f4904962fa8124875f1d54584426b84d60ebc50c47bd853210ac4af4195914e25540ca404f8aa6013a30fca1912ee251430f447388e61ef2436cb1312a61c12432cb0b0fa3001458446538fa2194a271c09d09c517664d885d8869727ec1a543ab961619dc1d54091962602445ed894a8eef0c2c58943b586ae0ed234fc7770d3d213e00e801708ce1ee2418cb13127a226a3b8c7710431201e7348b0f0aca195c4dc87e885932a0c42682c886cb20f41b24395872a0e4a111cb0f0902088a1dcc3b9084e107a267c409145d132626484cf1359098e4c682628c77255c31d464b865622740af46218c422c222bac5751da118e629b8b108acb18e432589451ce908e61498564846708cc11c81d09003353c51444b189623d823fcc9fb01b11fbe2be871686932c341a4884a82c7058c35f47d7957a27ec35c453d961e007c010853c8f6f2c3423788be8f33229c27c477b831e0f523afc88110da213a20ecda51b7501ee5878e670aee28da037c06f00f6))))) (q (q (q (ReplayFast.packedGroup 6 0x642514433814a1ea220cca7b0c0a0392208cb110aa6127c3db43f796262b5415f43f5952e0a4a1f6c8e302890f9e728880f0ada25ca1f0c8d310d50f7e4de8828850b3d847b188690f0229a436d427f84fe0a143b843b18496182a1bfcb130dae1b5424e433f9ec23d8c19f83e286d3299c509433f94c6299438a433d904e0ec439143298c3e3ac217acd4f13490b465068a170b990b2e0828714830b01b40c287c4853f0e842ac85fa84971f0c5894233846619ac582423396261f0c00988270c15014e6cc805283fb15bc3c58a0282af25dc4a781570eaa34bc2b78994825304a427541fb88e2092c1f741db8f8613da0bfc1fd02bd05d645589d682af280c4ca401380261f0c589413f9b42284a033cb0d161e0e447a68ebd1d52019c53d8da11d92284c0ed411b943225ca086c82715721f92085c9c9122e165a084c6770ce503c619f86e280cf019c2398ca081cf21fc3c940e59cb60092033c8630add014e5018a1c80a3280c533404383261ea2012c98b0ae1004e0098d4700162c1465a89771a9e269444c862f1086253c6cc86ab0f4e2ecc41f884d1ee62c4408d8ee703c2209c0368907065e3d340128ea90802014c3aa80511a622a045018da10086328449d83df13ae0b4414f82d30aca0cdc02c8067160a010c3558013104e2ecc49f80a7004a0ecc23387be80cf394472d898b0ae2197c1688e511cb6370c2e185690232203c03340599ec23d8c53683e314c21b3a021cd47160a32d40288d31150207844218b11120e01b402985a502362ecc3558013065e00941d989771a9e26944a78d9908d61d5c02c84a31156394458786090c06399c2358b11120e3e7c3aa8a031b4214e41d98b1308023aa47a68f731dce370c0388a2f0cae0cdc3e08a7b0cbe16840728e5b1ce228647588ecb0d2e224c170899f008621ac033889d0c7a0d7a021c5030a921d3c021810a81cb370c50940679f3e3aa47588ecb0d2e198c4498f3905c2267c35088f080a307845828b11120e01b402985a517661aac009802507662c4c35e883f109a209c0288b0517661aac0098b11120e0784036802500a616940334051893624fc49d8475014e1ee4270805080cf11ac05288530f71014658785c30ea616b410d830b00ae1e14033888d1232245c028899280cf2c3c2d6821b0bea0c2c02b8785111a014417586a306521b243b94053960a2ecc355801303c22c44036890707662c4c35e883f109a209c583859f0b42086c2d6806702360784588806d00b2046c5828bb30d56210c00981e1162201b4012846b196a351c4bb8d4f134a370c4c6894f145e014c5838b11043616842cf80130bea2c145d986ab03c201b448383b316261af441f884d104e119c18380e5160a2ecc3558013004a22aa072c49b127e24ec31688b913a627243b9830b00ae25041458209027e2b24208891e80a70ecc35e883f109a3dcc587860300a6037406f816280a73aa472887e9066e100458785771cce1f0453d865f08d60ecc5c48f9f160e17d45898907065e3d3477388270f1203940ba863d06be0dfc75e89d31d9207ec76f889305c219e41aa8f6b1eb220f479c871314ee175c2be8163096e014a072cb0f07662c4c2d6821b0bea0c2c02b87850002223402886a30ee62e2422883f507ee0dec19e891d13aa0792033c49b127e24ec23a89d313921dcc185805704121274208854702ae2c3c1d083d50f0a22342fd40598ab213a445985a70e4d014e3b7843280a3274c4e4891f02ae1272012cb11104e191c4e6837f127e1cd458385f90a720162009c11b161a2c4c5888537160a210c35b86ab17660784413806d120e00942d280510c8e10640b78095157e16544a38303002620dc02b81190d6603cc185892d0d7208cc03f4013904e046c5888b0517661aac03686b7004a078442189070b4a01440848907161a01b41a186dd162614dc4138647083205bc55f85950d660c0c17e815f106e04640fa830b02fe1ae4009815880a32c3429b834308ce0c04183893708b20352012c1e110862c445868b130a6e0d0c5d98827160e042410d85ad03ea0ecc2338307126e043444480f1004a03543168051014e18f42c080530f720c2c07381770d72019c07241f596261f2404a410983c22c444838b0d0a6e0d0c5d9882702122c4c20c8095128e015a084ca570766119c1838937021a120c2cf81f50eae04241f682cb08e107d606a80a70ee61ee410481f4859705dc26042a18bea0da417a41fb9ec23d8c53681fb14c2199211ec949012906be5888537009e228448e41a7861616aa08dcb13035e069c5838677160a1adc39b823d035e046c33b8b050d6e1cdc0f0806d1086069c5838b110cee0c2c1a38827006e22c401a8903161e009c2ac819d11d20e244d4423d961a22b402b41af835e2c345898677034e2c1c58286bd03b223fa08fc3e1023d06be5888b050d7a1aac0d38b070a6e0c1c5898677104e07641a188ff0ff6119c4a087f7111206bc1d981090c5907ee15083e30c861b941bf41f582ee07ea0d3c0910766069a0b2cb0d060e24440b241a78896069a0edc75d1dbe227444989ce834f15f411e8b0d0cee209c0fa81a70e321b020d3cb11047a076c58685f5034e17e429c81d2857f2c4c4fd876c8217042c23882bf0596064a0fac42b07d6029c0fa893f0d562c120d3c1a711e5) (q (ReplayFast.packedGroup 6 0x1fa419b865d03c2119c1d987c31dce2c440628b0f1cce32d408b8e5b01ca39c47648edf11260b844cf886b03da2864040856080cf34bc65a81171cb603944c58ec91dbe224c170899f00ce21ac0f6808d0ab212041b7837103e20e02046ce671ce202341d3875902e9047e588835d08023af47548e53194218ac3af8d471a9e0fd43d1862f0546253c51787e9066e19746cc81e10f861bd47a68ee7160e34c43aa80c504722c3c73380531cb603947648edf11260b847cf89d7011a07b44358f73133d020605187be80fb209c58280631622191c04a892f12b20f4a031c02f162608cc01a8b050f8619ac36588270c16103403184011d52370c650862b1a8e353c1fa894f145e263442681e11b320b2c3d38f4d1dce3af402c807d04363e7c7b98081060e119c1d987c31622241c2ac85a10b3e0ac43194081961e020408f8b0f109a209c4fd8abd057e1c4c53b8ac9021a187418d84970d5e289c466849a823f3ce41b28117196901f601a8b11005e2c4c1198b050f8619ac413860b081a018c2008ea91b8632843158d471a9e0fd44a78a2f131a07846cc89070f4e3d347738ebd160e34c43aa823900a6159419b865d018a10647648edf11260b8465a89d70ad2397403e81ed10d63e7c7b9899e822f18ac6a783f50ad607f409f40c5860e0d0c1b5862100e209ec494852280c71f0c58889070cd6209c3238abf139a270c2b880290e0216a42dd84e7160e14dc46588bd0d5e074c185831b03fe080c35c848100c61262040c8a511720a82031c647104e16ec0624035960a2c34165866b16261f0c365882700c61c3c4268059006a1bc458889070052100475e8ea91b8632843158d471a9e0fd44c68e51129e28bc3f483370cba00bc1d98f730f4e36647a68ee70b42167c7cf8cb50ad607f46d08a131cb603947648edf11260b844cf867910d60d540f68f6b101e3d6441e8f39157a1b0c03d85590902106c03882b11a5e107c2b48311028901c61d9848109c218844994063961a2c143d3866b1b8600d4650862b1a620a4c4c68e51129e28bc3f48b11160e14e40d287551b323d3458987c3005e3b9c4138ebd0a7e16842cf8f9f1a8e08e40298e5b131627742d28f73196a15a4407832511260b844cf886b03da17843238abf138615c411e81970b760c2c240862103a61ae43c6806f0b4d00d65898827160a19ac206402f8cee209c5888035161e2c4c3e184050122004c01781d90b5a1fec2c08ab91566047c5868537060e071c0538b0513d60024365834306c6035439486a706361cdc458402f96261f0c048803500c6029c321816516261f0c4138405002623cc01a8b0f0cee26fc453802f022e1a7c09d8071057e0f7c5678ac907aa0202038cb130f863dcc01a8b11160e14e404884011d7a3aa46e18ca10c56351c6a783f50f461d546988239140615ec51782fb00a610647648edf00e2159419b865d1b3208c47cf86771e720ab45828cb513ae1e9c30a833f0ad2013c72e807d1e9a07b44ff4165960e1f0c413840500262c3c58289eb02c9071e2c087de823f19dc1e789bf108e17d445380a702761f7c08f4165961a0c1c587845b08ce1f7c427836712821fb44d5831a81030c6c4f58b04805f19dc01a8b0f16261f0c45380630c7a209c202801306160c8401782bf07be2b3c58289eb0d96162a017cf3900c60ecc053802f16261f0c04884670f7d00be58987c30122100475e80351d52370c650862b1a8e353c1fa87a3160e1d546988239140615ec51782fb00a610647648edf161e15dc7338e511cb639c450c81ed05be20f40388565066e197415680630c862c4429c8d9904623e7c33b8f73009e00bc7a68f411eb20b74345862506aa065c7b583e310c6185465b856880c70ae458682fb160e2c4c3e18827080a07840488b110462018c1e187d7078a15f40b786ef160a009c35d87070d26118c12387dc80c72c4c58382fb05721f0c0488b0d060e209c20281e1162208c433b83b3010211d40fd80630929020634c85f9125d018e58683070a722c4c49789371346071c19587fb12820d04268831302ca018c04042b996261f0c01a8827080a004c33b89bf0cea0cd449f813b160a2c3c45389bf16261f0c41389eb147e002436b831b140e246446482b885f72c4c33b8827081a2c1204bc595161d00d658885590cee209c04b8b130f8610140ec85ad046220bc0f0803516261f0c0a1840b095218f43478ac0806b0bec33b83cf137e211c31e8035135e1abc58242fb961a20d419d84a90b8a2c1401382fb07120e3c0a042fb961a119c37d409796261f0c0488b07162206942ac8827080a078417d86210cee0cac0d2855907660d3c2a684c10f6e24a4225845d0df21ee43b989a3012e1a642ce85f9111d0fb63ac87b307d90b2e335810105950c9675e83248b4f080c2d345bd84be02c2037c0b300de1c822d3c3ab09310c9619283b71d91169675e84010cb90ede41c83b712e50d962b28419066e0d922cbc23900a5165617b892302c110667338b0f10fe106220dc0b30856106a1b5c339008e0e3c23383070c720daa29ec3110a7915c61e2809489ef1b4432180d4877f0efc2de426b9cba39c413544eb8c0a2602088c1111369130600d815e896f224c41e802f050307b414044738042007c251411181ee03e43b44105820a04443b44459802e) (ReplayFast.packedGroup 6 0x8f204dcb071252069429c81a309f6167c2d084a7094a167446c830d15ba026c3ca847908e20c1425d810308861b0205bc01316222c4c569846b160a2c3c44889f105222c1c4ef80b70952281c2c980ef0c120c2c1eb8278816f004c588829116262b4c3e1846b11b21d5c14580b707910a460098b05161e27c44488b1315a61f0c235882505422814503829107ae09e40ae42a180262c1458982a112a6254402b42a18c36004a13cc655076609e2148c7430b850a161af815c84f32614123c0a5085a11c20fec93103f908f6052847084431cec10041cf8d12073c2018f4c83933d040e4421d8916170a10dce67161e195c30287e8840319e444981a7126207fe11d81fd9ed607ee2b3818a82e3157476e817083eb3b6c16e41ed8ac61a120ecc5631eb5073e41e8684839320f47ad41c79d9219820e1c6290c6106b63af862e8017002c31741a79f3e0b8a0c7cf9f06f1062e7cf8278830b029c2dc40bf838602fa0bac1a7162505ae4d68b1282cb267458940ff81fe2c2a0b1c4df161d01f603e8b1082c30e54138401b8042006a0aac901161504fe29e8b0e81e30eec078413b8456062a091c11f0b0503ae075879e81c31a1c07040e781ce106208fc2930add04360d68a28821715144fe402b961a394401540ff909a182a077cb0f13e20f42066c3890759031634188430e1d02ae0558290811b1d640aa4081961a0c1c1a4407b8cee2c144f5812280cf250c42e4013819a2c4c5828013161a2c4404088fd091601f2009c0cd16262c1403d89fb157a02043e1801311fa122c062808d014a0efc2358066818b0334582807b1622004c00280c501dd03365838411010101ee00980ff1156394407f84011d5203344128b11010203cc24f8f390aa62c4c3e180131b863af41d9846b0eae051458285c31ee610442458d2f1a8e1fac0a8800b0f4618bc65a82a31502280c2bd8a2f0fd20cdc32e807b162202040668b130f8620942e1848b009e14d400980ff0766153c2d08797041202943d4407b9dce11147cf866b1ca22c342008ea90306370c75e87a511ce014c0e780e51cb6097c76480b11dbe01ec25b40ff819a0204588849f0aa62c4c07f85370686201447e8b0481ff03345888005161a2c4c0468b0481e7127c2c683150a1623ea066cb070822020604080cd1156004a066c0cd16262c1447e87430e8207d2066c0130f7602060408b13019a004c07f80a513f62af45828b0d01e62c3c25085771cce10047548f731ca23d343e18dc316223af41fb88fd077e3e7c1e1848b0e8200e46a38ee7012211ac21982a3084e10ac32b8cb5028a0cdc51b865d134a22643ed8a2f00c63b2476f889305c2267c43581ed00f6396c0298a81099a34bc1ba816310a60b0401e816b065503fe582866b019a100475e8ea9161a03cc58785771cce370c728808116262c146a387a501220a8c32b83370cba1f0c365801308d63e7c79c80091ee63d341d9875702162c442cf85a107662c4c3e180810e1e2c1436588e701e62c3c0048b0d031e114c0ec89eb114e1fec43b84df1566092448f877b110e223449a831b00ae18ec10486b7030a1ab40b087e10fb2296407f410b9dce111465a8a37134a22643ed8a2f00c63b2476f8893107a3d6434583551ed63d847b18a6d102a29945318a6101ee17d4332833c81ff1eb42f240f39622004c58280c501022c4c58288fd0f86239c24580cd1622156400983b30b42167c15880a50f5103be58989fb157a2c442ac87c30026239c1ec83bf0b42167c1588432818b1a0c06240cd81022c345828b131622001404640918016261a046cb0f0e8a08f402b408181022c4406683b3002611ac65a84011d5202446e18e511a621fac3af81c90f4618bc1518ee7160e06943aa8b0d1e9a3af4324808d0eae399c7cf83f70946195c4a78f73066e28bc32e80631d923b7c44982e1133e21ac0f6807b1cb6014c5408d46819b02440408b130f862af4361801316222c1c29c8571034a05bc07f810301e6081410086c908ca1e24241859f0f7a0f2414d8b1c818b0644459409196222c1c00981a5019a123c18c40819622004c5898b07010206943248853014a202a046cb07034a192423583b30eae130427040818f860242035c86911b608841424067899a013a031ce51161a2c3c733857714fd00d60328272805f1cbc495402b9cb601ea014c06d065d004e5828b130cd600bc3e18b110dea0204413806316261f0c10d8b050cd6019c077803516221bd4017840d0e1e0784197879700562134009802912760a8435789d31622154c2c685a1030619ac3e186f50766127c027853504121de42388b0f00d6097c282821d07a229f451c837e810301f45864067962200bc58987c3160a19ac37a8081160a018c5898057162200bc3e1866b0e1e07842c685a10dea1e5c42686cb04360ecc2fa804f0a6e04b429a810d04121de458788a5111a042c185849d1232019a040cb0d00fb14dc027406794fa0baa031cb07082200ba01ac47508ce0a84586402f80fa100475e8ea91b86018c7298ca10c561d7c58987c3104e00bc588803506860ecc233835d1a8e353c1fa87a30c5e0a8c582840d129e28bc3f483370cba36643d3860b03c21bd47a68ee70a6e0c1c49b86fb09ee047c7b98f9f00ce100475e8ea91ca618ac3af8d471a9e0fd43d1862f0546))) (q (q (ReplayFast.packedGroup 6 0xa7439f403b80762c4a037c87507361624037403b96122c3c585803b162202d41a78929160a19ac43281a5161a273405f857d1cd239445848b0f1b862c2c01d8b11016a0d3c49485ab053a36646c28ca1160a219469882931b1a368439f8e5b1ce218ac1df82a3037a107451788070f820cd4586816f0a72069433583ad0ab21edc3aa8f731e9a3ce4569893d03821e7477383a7053221d450c83b704163acc4da8a31121502fe0e980bf045a0b1418d853f00e102d6588803b161e219458340a9852a12e202ac549138a0cbc543403b9d5232843158d85077e39445848b0f1b860a8c0de803b1a620a4c2048a2f100e0cdc73487c11b1a02a458885590f6e0d3c2d0859f0afa05bc19181a50a723dcc5828b0b0cd62c3479c84810766015414e80bf058a1ad405a8d991b420d0439f8e5b1ce205845888b090ab21edc253834f034a14e40b7857d137e11741b1888f00ca17e40df88e1045a08fa0b0cee702c208b423f822f0a7e019419382b1037e0fac224888e83832b4c47686190faa0fd209dc3b30afa1d94176815e807732843158d85077e39445848b0f1b860a8c0548b110afa05bc1918f73160a2c2c3358ea9161a39a479c81bd0f4a351c6cc841d021a0a745178d8d100e1f046d0833706821cfc72d8e7110562c3c1a781a50ab205bc2be8481027608b423f853f00ca0c9c01d81c1088105860b7857d1e9a0a64182820b1d62286473e847309460abc0b086c113f102fe0ad857d02de0c8c0d28539161e156412781d703a211040f2834d017e2b0a054cb07161620ac582866b1ca232843158d85077e06f46978293081218dc6c68b0d0afa3aa47348b0f16123ce45888f730ab213a46e187a5145e366440387c1053a368419b873f0682396c7388481069e04ec1168b7108fe14fc37a8065103608640f8803b015209bc19780a306aa126a09dc59f0b42100432f8f4d161e0a041a7815b09d215f422e844b0c2204ec1b182970f7224743b742819dce1114138819d1d7a010c39d8f611ec6224c2908a651262291c0d18a19050109c60ad84e90afa019402f81e506c6027422482970f710676587834f09021564486819d082a104c0b0872080ab2c3c02f80550319074e5878b090b420d3c24081a50a7205bc2be859f00360a6436081d30bf2238413883a487eb279c4a6825687d3361450c89f508e6051451843df943227d423981050e960ea21d3c9cd16123d841d384af0fce1bf42fc84f0822739a44c1875b02250f661dc80a308560ecc184888a877315f4051842b07660fa2197c9cd08ea264216dc2db080207d2157c4a307360abc25c42e79b0a299c19740af82be1fcc58782e702be02bc1b9431186220ee21e9c3a9136908fe1c787fe816b054c11f80b486f72c342a2816f060e15f423381ef11aa0dec268896700c216721e7c93d10dd0dee58681ef11aa0dec2ce43c3860e119c0f782a10b390cfe4b1833e877f06f40d643bd961a15f418388b71026132c51643ad939a1914368869c874f20541f18857058a2a1a1c7c2c51056075a15cc57d058a20ac15c4047871e011a1cac5eb117a239421a437f9e722424313889310e624c47a081a38d121d9c0d14147880215f454489310d12069c11d818b0ace3dac3b388151e8226440a3887283f7396c39d8e711126286450581fa86f33ac41b7c62712122a240fd43499ca2396c1a440ed81da1f3c205436b88ce0a821b2c309014e25ac1f44363827621221aac15f0656219a182c91b06090d264078863056d0d1e5588882868329ec3c9847308b20ad439f42e399420b8a023c04702150b8e5828cb505c507ee32f8873088a07ea19fc30708ce25b44d0433d9942269a19aca8b13ba0e443c8432f853a2a3210bc2171d610c8645081588637163c249431392862b9a186c6a5092507ee7a081fa860b3d8440a84b305330a641284301961a21f453b872c85f727ec0a142eb8e76224c17086250d1a3b1443982de85c71e9c12142df9e86076409981ec83f707640f6c1ed03f50b767338b0f09d6090a164c6d1127d0ae6127899685430ef4271429f91321f6a021cebd0802010a148c3050f5d09ae0b987c883fb197c50c84450cf23ac40d3890903f9088639485e8842f09ac01540438cba010a0fec23b112607f20ffce511d7a2c3c0158e5b047a277419281c703fd068e0d381a2842335646ad8217028a0844110427987f20faa086c10d0525092e431877e847b20e411e83b6848f2a2c4ee823d8aee21ea110c43b087e2c7204dc62503e9001e0038013013624e404a4043888a0882003c09b0026001c12580d8800f08f458380071622069429c85590b35001e11e8b070136004c58789e311222c440d28539048e2c141648b13129a1f0c27c859b13be167c2a58557053e26cc48c87fb0492029400383b30085091e1a388a7060108f604d801316261f0c06c8b11047a1564582882516261f0c04d821d0d06166c29a870f08ae16840f080a505621ea211ec01316262b4c04d8b05129a2c3c235889100e60a2432a84d90766091a105c4010403197c48481ff855a08020fdc1a703fd068e0fd823a821b1e2c4004103822a1e2c086409b8026026c589893d012902de17f83f081372c44009846b16261f0c56980b7069e026c1d98825162202dc2ac8b130f8611ac58285a11166167c105821d0562) (ReplayFast.packedGroup 6 0x1a4440f40b183f63b9c7548d85194234bc1498d8d0c5606f420489951ca22c1c6cc8da1016a039472d83bf0c6e1fa419b829d160a1e9c0018403161a2c2479c840101e60f6465a8145056e0b8c09040af9d7a0ecc1da858d015e399c240831f0fe216f4058805f08fa105c283850903621bca090c66906f1030e05f886280eb092c495400380062c42018c66b00e9000e5898e51194218ac6c283bf037a2c2458287a7196a040c20486371b1a00ec0188b0b01b62c1c3aa8d3112160b9c3f4816f0cd62c340d28539075a231c77380091e9a3ce47b98dc3138e396c4c589dd018628c41f381211ca236145848ca1160a1e9c65a81031b1a00ec0188b0b01b62c1c3aa8d311216370c4e38e5b0c5606f420482e713163dcc29c816f0cd62c340d283ad018628c41f386691b322e2414e83bf0c6e1fa44ee88c71dce3d3479c88910b22000c25489290b26065c0778eb30c060f8c10040038b2224f45698e51194218ac6c283bf037a2c2458287a7196a040c20486371b1a00ec06d8b070eaa34c448582e70fd2271c72d898b13ba05bc3358b0d075a231c77380091e9a3ce44a5800311ee3acc10041218afa010c001c16f02fe000c1f1838f040e026a06dc009161a1d144e685f5105612842fb82590936036c21a830b02ba1b5c36a85e70bba0bdc242888710f2143c396860f14e20cb204dc6d303c500c60188b1280eb210c32640039ec23d8c5328a63090a2984536866b00aa1a6c49f800302421992018c40107662c2c7548e51194218ac6c283bf037a2c2458287a7196a040c20486371b1a3d345868f391ee6370c51787e9066e07fc0b78755034a14e42cf8b890b4200c458481ff0eaa3aa47288ca10c5636141df81bd160a1e9c65a8103081218dc6e18a2f0fd20cdc7b98401161619ac2be8d8d1e9a2c3401d8f39105607ec4408d471dce0cf41b48a311cb60394334865f1d621114100837f00aa13840cb40319a6222d448589c71cb6039432f809b0b42167c29c81a502de19ac2be840d0d6a0e3c220839700621b24360813b08c201d41c2829a8137366451886691d62242415681bf1e723aa47288ca10c5636141df81bd16122c143d38cb50206102431b8dc3145e1fa419b84011b1a1d5448589c701ca197c48482ad1e9a2c3401d81091d7a3b1479c8401151224c47548d8503460a747a088f7013506fe773820106fe06fc27d8196824320fc27a812107c507fe7548e51194218ac6c283bf037a2c2458287a7196a040c20486371b8628bc3f483371ee61004585866b0afa3d34586803b1e722c1c69780bf1056396c0728d470cbe07ec77384450f4a366414e8617125619a4758820106fe0154430824283f7128433585ad147d07c64ab896883c7180c2ea41dd8cd620ac25088ef086a18fa0ebc1b311f1030e582866b16261f34421860b058a220458486f5160e05bc4f28ca10c5636141df8e511b860a8c0de81d1081228bc3f487551a6236347a68b0d00763ce44638653038e16ac0618ee702ea399c2548d4711521f042c982391456271c0ff40c3927a2b4c44880c302de2c343e685ab02ea12b42be8823095222a455b8ab10b261d1c269871d061217f417b83d513de19420e9c4350a49071e3e68ad5000a0d3c5838929092506fe28184f30962064c230863282ff17e42fa85f113a2177a055c0ab02bd00ee0bf8b0900762c3c02f8225162102be2008d99053a368439f80ae831b2c4448e807c82ff2c3c01d87f10076097c5878b091622127c05840d589361b643de40af81ce07ea023cb0f0abe01941a8822280772c3c584803b008e071c587803b1612035419c89291616011c2d580af02fe15cc2bc8b11027e2c3c24083390a8a05bc0d288650b4222d442d86c50f421b04020818d06e602cc0ee81e3062e20720bfc0af161200ec09f8b0f01aa011c0a9816f04aa08ac1148b11034a21944cb872a815f2c24587803b01aa151419c8929160a2c2c33580af027e011c58881470b8e12940bf837b160a2c2c3358047139a2c3c58880af01aa051c0e9417f8ab216840d282bb05860b142408339045a11fc18d86f100ca01043cd888f0c4205fc1028455086d011e584803b161e011c06a40d796161e9435a87cd10861b1c42d40af96122c3c01d80d7038e03545848b0f162600ec19c892901ae05bc569893d1296124c11680a90a8a06fc12a8153015e167c58841d1994218ac0868d46838f2c440a386ee837f00ec58980d516122c3c19c892916162c1433580d715a6124c1e78b110a8a0c1c233896312da25941ca82c6835708b44e6839511c102be18180af09a1035e5848b0f01aa011c01d40af961e0ce4010801f0a2614640578479090e2c72023c33908ce011c2a2857d02de0c1c2688b110ab20f0c2cf8065008206ac0858455071a0e2c1c4807707de05fc06b86e881ab2c3c583814701a905863a58a30828f219458840d5961e00ec650862b1b0a06f4697829308120efc6c68161132a0b4c4038d991b420a745838b051e9a39a479c8ea9060e0cdc5858dc30cd620ac39f8d4701ce08e40df8ebd003610041dc81c70e7605141568a310f1e3ac4762857d0fbe029c183833916223dcc29b80d50da2051a0dfc03b060e119c150857d16122c440ad8307161e1204132884907fe01944874161960e2c4c4408b04817f36146978123016b)) (q (ReplayFast.packedGroup 6 0x36142048a2f0fd20c047548337080219746c68ee71b320a746d0877f0e7e24ac72d80e5101e1cec0ef889305c206bc69782071612167c0d283b30ab2120427081331ee606fc1028f4c840f065c312868d1e8607640998206835f0c04200819d1d7a3aa47288dc3194218ac5848d47021a1e8c58580131b0a1024517829d1b1a36646d0873f01ca1cec0d682a30fd20cdc32e8ee711260b8472d8cb5160a1e9c19e877f1256203c0ef8211060210040ce8ebd1d5239446e18ca10c562c246a3810d0f462c2c0098d85081228bc14e8d8d1b32368439f80e50e7606b415187e9066e1974773889305c2396c65a8b050f4e0cf43bf892b101e077c758848102663dcc0df8f4d063e06bc17182ea8423065c312868d1e8607640998f7303d9081e7b981ec840b0c7c0c1841f0702199c2888106830b19bc58685f5094206120cec19d16262c2c582866b161a2c3c2508695086a27ec56981fe830b27c4589815d07ae19541af81850b9626142c0842d06ca0fac23a8244840304b4090889305c204cc0df419d96162c14335882b162606743e688430c1506765848b0b162606745858b050cd62c345898695094210d44fd8ad303fd067656982bf0b4200142cf8271033907fe58980af026d05fe586869513f629dc41585f512ba1c2c337817f0f0a241447582d10f9507f653b85f516261c144a8809790da20ac04b8b130f9a21b409b41ef83ea06fa0f3cb0d14ee21c42a141e397b216fa0eec0e514f6283c23981050e95071e7288b0d07da071a0ebc89305c206fa0e3c87507a506fe52281ec835f21844228380835729ec0fe41a39d660baa0ccc2cb0e65063632182c882ff179c384815c82fb2c3c6508eb11d663aa40cb8301125634c430b4163961e058c2f986f70c120cca0b4c66b149d058675e8401033105560098b08828f189c4b0412d88022422090c4010cbd041e0b4878681af36146508348818f294c4c440c3960e20ac58689bf14ee17d40f3873081732c345838a77048a0e0c438895c81372c1c18087d1161d025e0f3866e81133d340998762803f34bc5838e51161a188c4da88450eb2291a00bc017003e1bfc5b089a8804b2c4c584802501121044583408996122c140018025161601562c688a103062c4403e80b90319010e6508cb5067a1dfa01dc29d1b323614153861714660fa201bc5e7116213b2012cb11006e000c012834306f500de0018b111ee600947298ca10c5636141df81bd012e107431b829d1b3202247a68b0500762c1c69781470526399c6c689951b421fa43e08b0b1b8619ac415873f1a8e00dc72d8247047239c4058823d00aa3b9c02140559376026c18940438bde0d0c29b8f39126e015419f8549008612a41e740b19b0a28644fa8473020a058204dcb0b0cd61f54273860a812f0224012800316222c2c2d584a900a90226588800301b600945848537126e24bc02a859d0046036c2ce81b10a6e0c1c2be827b02da05dc26880890a4e07da02ac3430a6e119c1de40259622030c04d8b050076370c650862b1b0a06f458481d1081228bc2678003004a02c40b78b0b0cd615140d283ad0b42167c208874503ba025c14e8d8d1b32368439f85650dde34c44638ee71e9a3dcc3aa87a70aee3ce42be82b900aa32d44858a311cba262c4ee80431072286410f8d468187000c0f7802481372c24588803b00062c1401280b102de2c2c33584110e8a07740ad86ef00122b4c49e81ef0952124c1e78347129610d41ca81ab156e05cc31a8153044e2024181862d13b224843ba409782de2c440d28545116a2c2c3358411068616ac2068ad50ca6071c06b84a9140e04f40ba82071076164c3c285f900820d6c304809b09ae031c04b817d08ee1c74113893508620eaa058cb090006009458883430a8a05bc1e1857d060e119c02084d10216032c2d080b0804b32843158d85037a34bc14984091b1a2c1c5828b110b42167c6e18881099e28bc6cc8d47053a368411c873f0aca2c14585866b0b5a220401d81fb1dce370c012874503b9009601d8b05094220ac3358b0900063dcc2fa8f391b0a3aa42be830708ce0ecc19b82f90fbe2644150862d0422029c36886d314620f6c1f18e5d119a22e401281af1e9a010c40880c281b70c1c1b540b983ae02e41158286818710d414240b1834a15140b783c30afa167c02082f90d92041c0c940af8faa254c2e240759b0a366414e80748053328406140039626000c584841100762c2c582802901b62c1a014c0031612104401440ab84ba09b410940299ca232843158d85077e06f46978293081218dc6c68b0b160e20ac7548b050cd62c3401d8003080615dc5848f3916223dcc24f859f081a370c0fd89951dce056c3f48337015e3aa46c28ca11a5e0a4c6c6862b037a10245888b05161a00ec585866b160e20ac20689951ca2370c6a38d991b4202d40728e5b077e18dc3f483371612000c0c1829d03f63b9c5c48553093e3dcc250857d0f4e100c79c8029025a29e410a8a710662143440281b103ae1bd437389cb109a08b421a8cb50aea000430b81e5125602ac33488611d620b8c1b74029961200ec5868003160a2c2c5838b111ee619ac415840d1b86351c05889f10cd620ac2d6859f0b422e242a9849f094222943c2843502aa0d7c32a89070a7e201401487970afa0ecc10485b106ca) (ReplayFast.packedGroup 6 0xb65848b0b00062c4c5868559069e00b43e180130bc600cc582402d96122c2c0018025162627ec0168ad50f9a0c3c0a1895512ae01b424085810462156433b8b050d6a0c44064807880db2c3458380c30bea20ac53b8a2112b900b6650862b1612351c08687a31b0a10246c68995053a36646d08b050f4e0cf465a877f14ba394472d898b16262c345858003004a27ec0e08075005a370c0898325013a3d3473481ad0c6e1fa44ee85a50b42120475e81a50ab203243aa81330cee167c00d83b302a6038469886231d66294476282e10cf2022475489430a6626640a08587092207841678547017a01b42db8f730da206fc03782da811310047a6829d1b0a18940fa8a451ed6063c11d818b091a02247a180a905a903865858b0d0c2215f4504407596262c345858003004a27ec58281c1194218ac5848d47021a1e8c6c284091b1a265414e8d991b421e9c19e8cb50efe297472881ad0c6e1fa472d898b13ba169475e802d0eaa04cc33b846d1d523dcc04e840101ca3d3439d8dc303f601d4698866904863ac404dca510c4a189c17081ee805b3944650862b1612351c08687a3035a361420486371b1a26543f48b0b0006009404d8ea9066e3dcc583882b161a26fc33b81251082079c6978d991b420a7458989fb02662c1465a87a703821b6430b8ebd0f7a297400d840107da21d472d85a501ca156c39d86691d623b140b082e100ba39a44da862503ea0464240834f0ab20c7c112802d00da05ec070843511cd017658381e7161a29dc585882b0bea19dc58989bf114e13fc0f885d280672c4c009813907ea03d4141883680072c2c0198003104e2c14335805d10860ec2048c827160a19ac42183b080bb041c586805d161e15dc7338e511a8e024465a8ca1160a1e9c5848103053e18dc32b833d02ae1f045458d99075e36845848b130066000c5858013161a0b2c335805d0f86209c79c8ee71ca2370c07f86cb1426396c01583b708223d345698059035e3dcc7548eb10415041e02e8b050066000c5858b1316122c3c5868b070942004c09c88371612004c589874107ae0a2202ec05d16262c2c01980030f86209c582866b1086182a058c66b104e2c4c3e188430c1501761a78b0b0066000c02e8b13157e1f0c584801311be12a41fe405d9d5200cc0018b0d16162c14165866b0f4e32d46cc834f16261f0c4138f391dce39446508b091a8e004c08180910ad60a7c1d781570c6e36843f4833700ba3d3408384e1034a1d54494895b11be188455c8ab31ee610e46e180ff00be1b2c5098d3100b219c40584107960a2c2401980031616004c3358b130f86017c58340b19cb615a44c580938ada06aa02fcb13027216b402b8819140a059202ec03300062c2c582866b16261f0c5848183093e15641a784810fe216f402f812b00ba07dc0f981e10b5d00ce5898107161606ec0198ebd08022c340dc8b0f0aee39440838ca10c5602c469882930f4606b465a8b050f4e047c2bd86371b0a048c3208e6712162c1c5858b090eaa0b9c3e08a8b0cba06d40498e5b00560c943a481331e9a3af477381df1ee6075a0ddcad5057d06e65858b13020e2b544fd87cd092606d40998f4d080200cc75e8ca10c5602c469882930f4632d458287a7023e15ec6e18a2f160e024c7288e5b13162c243aa8d4707520f9c39d81ad0c6e1fa419a865d1dce2c3433481df1ee6075a0dac0b1160e10445844179956a29cc38d412982663dcc0eb41079616041c0198013161104667a681be820f394414e8d99194202c469882931b0a36346d08cb5160a1e9c30b8a5d1cb600cc315894f132a262c5868dc3125619a419287a3035a18dc3f489dd0b4a3b9c44982e1160e23dc1f0810708222c22083cf4d02663dcc0df40ab82ee041a04ec59f1612154c0d284e103d900ce58581dd07ee2c4c58581dd0e0a25e44bd897d12a221b401987cd160a22bc33588430da21b4c0da83530dee0464094403381622c1c58581dd16261c144368b090aa606944bc897d15ae1f345c48b05115e19ac42186b50db206d40c1835300da04643b881f702f209fc13e86a504ba02ac10187bd02be0a2c12981b903760c5404e852d084612ac2288032815315f40b780a905320e7c25182a5055d0776650862b016234c414987a3035a39446e182a3129e28bc3f48b0b03ba0674754833716262b4c15f829d1b3236146c68da10e7e03940908e5b02663d345838ee7161a2c246a38755047228c43348eb1025a224c1708f73037e051c17141dd81622c1c2088b0883b3051c10041af962624f444d419d96262b4c4fd8abb127a2372058cb13160a22040d78e691ca22c24650862b1a8e0434585819d002636146c6833d1b8607643aa89c71cb639c458780050b3e06942008ebd0f46102451787c11d52077439d81ad05461fa419b865d1dce224c1708559016213840ef813303da3d347b981be83db0ecc2408205161107665828b1311022c2458581af161e00140ce8ebd1dce32840098cb51b8639446a3833d0052396c6978b050f4e39a473883df03be1004315810d1b0a36343d18409145e1f0475481dd0e7606b415187e9066e197444982e11b320a7403a8133003e18943468f4303b23dcc0f641af96262c144408b050f4e351c19e8cb5033a3af4650862b161204343d181ad1ca2370c1518b0b0026)))) (q (q (ReplayFast.packedGroup 6 0x366414e847b1b861cfc69888f700560b547598a511d8a0b840b882de802b010c01280151286000c11688a2802b2c44001801f002a3dcc5848043000608b411885591ca23614650862b1a8e04346c6833d1616370c0148755141e396c00f84011d7a3aa41df81bd081218dc51787e9066e1974582866d0f4e32d458689bf004a3664518829d0036032404e86691e9a04cc01682431a62035447389da8053007c2008ebd1d523944650862b1b0a0efc0de8b091a8e0434204863700062c2c6e18a2f0fd20cdc32e8b0d004a05e40218b050cda1e9c65a89bf045a2c1c6978b11005220ac0f381fb093604dc06a84c71102122c7b985591cb614fc09280ff1cd201ac4ab803b038e02241d985a1005a163c2cf82b10ef23d32023cb0d160e17d441584a10171010e58880251616010c3a48e5100da39a4650862b1b0a06f45848d47021a10246c68b0b161e010c0028b070eaa34c411c82e70f820efc31b87e914ce011c012801f02663d347738d99053a370c1b489f71cb60cd408985a5064a3dcc0eb83e105c5010e00f806d161e000c00a8078806b351c5848b050f4e010a00acb090ab208ac13b8275002a247401a847e80f3007c2008ebd1d523944650862b1b0a0efc0de8b091a8e0434204863700da2c3c6e18a2f0fd20cdc32e8e690f823634012804702663d347738d991b420d0439d8f7303ae077c0898863008501b6012806d16161d240128047161a2c2400f8e51194218ac6c283bf037a01b41808d310526102431b8d8d160e1d546a3823905ce1fa40998f4d1dce366414e8dc306d228c472d8f730cd2262c4ee83250b4a075c1f082e280db351c19e801f08023af47548b0d0aee01b47338e51194218ac6c283bf037a2c143d38cb51612040c20486370cae0cdc32e8d8d004a011c7a68ee71b8628bc031873b0252077c015806f941e1d5405f406d803e2c44001806d003e100475e8ea9194218ac6c283bf1ca200940238b0d1b860a8c0de8b05161207442048a2f0fd20cdc32e8d8d1a8e1e9c0998f4d1dce366414e80431b421cfc4958e5b01ca19a439d81df1ee6075a036cb090ab208ac13b827505b200541bb891d04e5011e588801f00da2c145848b0f00062c2c02383b30aa20c7c240822d045608a420f85a10fc6167c1348907056101b60368b0708222c22036cb0b000608b458289070f4e32d42cf85a1003e2c4c650862b1b0a0efc7288dc305463b9c75e81bd004a20ac2108301110214fc6c684091d523dcc5848d471b3226543cb8401067a0a742c68da10efe1fa410480b512560cdc44f802b0b4a10640cb81a2803f000c012822d0ff22c2c0368b0d161e2c4c0128695003e000c116806f13f621b446f8aaf143e288c50a82cd0f9608dc337885f0f0a29f441185eb0cca1742037cb0908222c340368b0f16162c4c0128695003e2c1c2fa8a77012d01b6650862b1b0a0efc7288dc3054606f45848d47021a102451787e91616009403c819d1d520cdc00f8b131ee63d340368e691b1a3b9c5828cb5067a1e9c3358b11069e02a43aa81a5141e039409086b5110234c406b82b71d6204b4037814709f614e436f89b5097a0ee425140a99616007c58288430cd6000c1168b071056182a03ccb090822007c5858025161a07f4583406d9612007c5858025000601b4588855900f22c4c583886d02fd01b600180251616007c584806d0abe01e65848b05162219ac421865913e20694554827280db2c4c5868695160e17d453b8096803f2c3400f829d1b32370c6c28025196a2c143d38e51161232843158d47021a36346d0873f1cb60cf43bf892b0cd205f40cb81bd083a28bc4c583e7077e0a8c3f489dd1616000c11688951dce3dcc587806d00f2026e2088f4c80f322445898ad313f62c3434a8b070bea20ac53b83b3030a1d04093844e803f01e473480031ca2370c14e8d991b0a2c24650862b1a8e04346c68da10e7e396c0de841d145e262c65a8b050f4e0cf43bf892b07ce2c343348b0b0cd60efc15187e913ba2c4c7738025045a3dcc090801f16122c14585866b16260094001822d13f62b4c280809a803f3d3409989fb033a2b4c7548eb1025a075c0a3801f11ee34c428081fe80f339446e1829d1b3236145848ca10c56351c0868d8d1b421cfc72d81bd083a28bc4c58cb5160a1e9c19e877f12560f9c5868669161619ac1df82a30fd227745898ee7004a000c11686951ee6048403c8b09160a2c2c5868003045a009458986950cd627ec569809a80f33d344fd819d15a63aa40ff8eb1160e34c40968078813707fc2088b0681132c4c0f185c480f71004544407980de23dc0a3400380062c4203ac189033101be09981d680db3aa40ec405d85f62c4a016ceb31d7a039439d809a80072c2458580030cee2c4c58689bf005a2c3c4538109002600940bc89fb00ba1f3456a84e5061e2abc41183d50bfd00c65828b0f00622b540ca89fb114e01ec0638bcb05ee058a02ecb09005a2c3c5898b0b00062c340848013004a01743aa85771cce3944650862b1a8e04343d181ad1b0a102431b86571b1a26543e08a8b1b32368414e81331d7a19dc5828cb5067a1e9c236877f1d5229747b9840100c600ac2d2873b1d623b140b082e100da1044584406d9e9a06fc0fa8625032e370c518405d96162c4c0018b0d0212004c012805d1609) (q (ReplayFast.packedGroup 6 0x107451781fb1ca6039439d83bf05a615941cc829d1b3200d449580e102c20b847628d47196a2c240018467119e0514121862503ea03fa02ac055160e2c2458881a500061bbc2a085a10b3e046202ac01b0062009458580671609006e00d8b0b16261f34582866b10860154415860a80ab015400d8b0b160a210c589866b1612004c01287cd07662b544fd80479622000c58385410dde119c3408447080e011a02ac01b16162c4c5848013004a1f3456a89fb092500ee27481e480372c445858b090076167c00d80050155006e5848b11160e069400185410dde2c2c589803b06ba004c01289fb018e006c3e9831b00e215340f08447080d006e0018b0b1612004c01d801b018200945898abb1622000c3778153160e13a425f84b5022e094402a40c780062c245838b11034a1504377859f0b420462055cb110ab2168400180db060e15f4274815b123a212413280650ef90156055815e8077000c650862b16162c240098d85037a10741df8dc3145e0b4c14e8d9916262c140e887390e7e1594733887f01521e9c65a835d08023b9c75e803b0b5a351c5838d3101f21d54063809305ba00b4048889305c23b14439809a8077000c650862b16162c240098d85037a10741df8dc3145e0b4c14e8d99160a074439c873f0aca399c43f80a908023b9c75e811f006a24ac049802d11260b840908b0b16122c1408f8003007601547a6403b96262c2c08f8b05020a394c7738dc3053a366458480131b0a074439c873f194218ac0de841d145e399c43f80351256024c016889300060efc169856501520b844f98d4710561e9c65a8b110686119c1ae84010b423af408188731d8a024401d89b51a5e39f42a0859f07460c1c497888901da07140e681d5059e1662090cea901ae3b1443980fe823f2c24583811f08223d3208fce671dce370c14e8d9916162c240098d85160a074439c873f194218ac0de841d145e21fc58387551a62242c5188093005a224c00183bf05a6159405482e113e61e9c65a84011d7a040c4398ec501220b746a34119960e119c183857d02de04ec13288b50a2a02aa076c57d01da0e6c28d80aa822f2c4c116847f04d61fea082c82b0e8a12842fa825b02b903fe08180551e99026e04d8102805f27a4239810501fe00ba033cb1313f6250c55d86eb0796019a089c003162214dc1a183e30a92063445b4103948a1a24058823b031602e405e81030e9904364498107926202e2081c1331e71002e00580c3113101460288a1281ff11cc22c82b480f308b403c40a99d7a10040548391015d01ee313812d00f5035639d812d0b22035207bc0f708d103e66cc8b071a621d542b440f59b32045a054ce67161e02a405780ef8c0a1d6a049ce67161e27cc04940e38006119c07140ed88b228b425140e386722222070c9ed0651035e7338216812f100c7a6874c8127046c302809681230244302809281ab3aa44f4409d88020272064c02d1125031e13082b71cba087a062cb1301c603b2061c62b021a2c2205fcb0912ee0bd205ecf6d159502e67b58aca816b39744c540b19ee6069a057ca8b0cb902a632d865c813b196c32f40978c3e25ca049c61f1d65024650c8eb2811b19ac0f088168113074c5894079825e238200ac01502ad01d60578b1280df0314585406d954e0092015c02b161901ae169821a80bf28bc267821a80af157420081f48077399c01d8b0e80a707340e58924808f233c32540439626254450088dc8077023416e40339b0a2c24650862b1a8e04346c68cb5067a01ba015c34511a9007e73389b4802b040c5844003961600540198b1315a620c4754801f161e2c3415f8f3902123b9c01d80f902020f8c6e185771cce3944650862b1612351c0868f730f4606b41518657066e010c7a68047053e28bc031820b1d6200ac0298033002a000c11680291609014e5838d310eaa165a023cb0b002a0242021c003045a00540198b0916222e241ee8b0700522c1201dcb1300660054001822d00762c245858003045a00cc00a8233008612a446f8b05002a2acc5858003003e2c3c0198891045a2c34335800901de1b2c53e866500ea0922021c01f161e2c345858015161208cc0198b111122164c0778b0480772c1c0148b048067005458580131611007e00f8033002a2c2c589893d012900ce00a8b0b00262c2200fc01f162100c65858154805b3af4200873a803f00540168003045a007c5838b0500532c2c335805e803f00b40148ee7003e3ce4754803108222c22018cf4d162600545848b0b000608b41a7892911be2acc55c8ad31ee614040578755034a13846e18e51194218ac6a3810d0f4606b41518559104e2c345828cb5067a1e9c29f8057059619ac05886cb00a6055c2e08d3101fe366402c86711cb61fa421c856913162774049402d802a2c2c0098b0880530d3c00a8003045a2c340148b0b0bc62c242ac8033160900a600a8b0b00262c2200fcb09002a2c4c585801315a60afa00acb13002a010c0128003045a257a00ac4011d522c3400a8b0f194218ac6c281bd1612351c08684091b1a010c5858677137e00945828cb5067a1e9c3cc89eb03e22554023875505ce299c0318f73003e00c42088b08803f007c75e873b16121d545868b0f0aee399c7288ca10c5636141df81bd1a8e043420486370cae0cdc32e80250006) (ReplayFast.packedGroup 6 0x2be3ce806d8a6e001c0b688850b8a16fc2be80af00da0bf423f81730eee195458240c3822a32dc58588430186179c47c40e7831608ea072cd471612001c6c2824081c304cc00a4045808a2c4a06cc30d1625014e0298b1281a32b5458940cf8d2a2c4a063c8111625030e3298b1281830684589400980122c4a039c073162502f64068b1281771d1458940b98f962c4a057c8d1162502ae39e8b128147113c58940a18f922c4a04ec7a51625026e5648b12812f2814589408f92922c4a046c947162502264fd8b1280ff2ad45894079940e2c4a037c7d31625015e58987d512921fea025c013033a0052022c7a50f7500ce00a8b07058200ca013cb0516162c4c01387d30faa22c4022894309f21a4c4638b0d08b6015c01a8b070a6e012c5858b13004e1f4c3ea88b1008a250c27c8693118e2c3422d8173007e0d84184853a80970c6400088bf086a179c0254045804e08b4003837508d60ecc2be802903ca1c5c00d813a804f2c4c0038b0b006a2c1c02b88e706ea116c04d894312be1fec2c0815b00f201bc58984a9004e1c1c0478b04804f01bc0ad859f16262c2c2d0837508b62c144638b0d004e11bc29b837d08ae0a3c0448097117e145c17e8045089a176c26d807f013e02cc14685310119025e29b81e5123a07a4358407989262c14463808f161a1c5c03c8537012a004400d809681370ecc00380a508d600d4583805711ce16841ba859f05221ea42be80290eae10a4212820903ca247400d815f02a605b40bb81f9049a0af4306409780f6057a04acb0d0a6e11bc0ad8375044e0c642ce82f2811f2c2c4638026811b0fec069408984ce01ea037cb13006a2c1c58587cd00de2c12043c435162501a61e0826680af19dc58540538e8a022201ac035161100de0b787028037037c00d4035800e00d416080a50c9d00d665080030026002c00a862b068615046c281bd035a2c4c4fd8ad3129a2c243aa81a5161619dc0ce871f0ff2186403488dd1d52366420e822d0b02167c233829d0dda370c517808705a615641c880350ab206944a6854100e6042421a896f0e4a1b041b383710a8d00d67348807160a32d43d389e704ae074472981b712de0f3439c87c102a6057c36082bb16b21cfc1a081770eb602744f4812d1a8e00d40fc85471256078416b8a11072600dc313819b05c2033c3d087830136014c02b4087802a2c4c4fd801315a6253458588dd0b02067400587f9045a1bb400180690c3219dc58481a50a820d0c5878073021222c421a85b50e4a0ecc582800308ce0d842fc81eb0176057c04381870c01015e698805681172c3458785771cce394475e87c1080202ba042caaf162501ee586846f02b21ec401f858480f3163c56a8016803300640b684d480e32c4c56a80fc80b3016458940699626255c3ea85c480cf29ec4b8894501dd017e204805e80b32b543884007800e002a023c2c50c1500a617f89b0804b0d5c370401b86b206c43b74019810a022a00ac00b0049001e0038b0a8017002c582866b1615002e58580131626002c49e809480172c4c3e188271622000c0058607161206cc03e400b9942209c589801b1a8e030c0058b090466004c3e18ad3057e3ce46e18f4d1d523b9c0338e67161e18ac5828cb500320cf402387a7001200a4365894f01f2005407a80b513e6024c06b806b013a04b42228893020624c40a381cf016208ec0c580b900b2044c7298110808f004c58289f100d1006e0338b0f0026006c5858067161e004c5888003162604241a1844b08ae011a034c013020203da033c01316262b4c5888003160a2c2c41387c3120e20c41838b090ab220d404684a911ae09942d0859f0561012658382c100921c32030c0b9012e02f202ec0e7128a29ea02ac0b9126200b44494047961a1f0c0ed894d060e14dc06c894109f900e64f980e1137227a201bcea913d201ea019c53902de01a43a340319ec23d8c28188150a3a0284215803101a6052458e4031814210f40a580d2803f3af420089e080372c4c4a1801f00e6006a00fcb131286023a00dc7c70511006600982331065004e5848b0b00322c3c0098b11000a167c0554013802600c40124013960a007c3368b0716222c240d28019161e1564001833b11d2150409f859f161616840a9801302de15f408c801b13760d2c2fc8078803f2c4400c8b0f16121564001833b11d22c1c462813f161616840a980130afa018400d815b1335006e00183070afa119c5838b110b3e069400c8b0f0ab20cec47485ed02161b142d1822f01a100665858b13003600c401280190e9201744ab8955073a1f3458489fb15aa236433b8b051086011a00ccb0916262c2c00d867700aa16b401880251622000c582806703f6009c00c80a3109d00660388d2f0a82007c00c80210e0e014c4e588e70e8610d401c87250686119c1b0401f9622006c5898b05161601540fd80270062009458486770b5a27ec00f86ed002e16042c7852311ba1f544aa80370071007e2518b0b1626006c0188025160a019c2008ebd1d52370c3d38055006632843158d85037a107451781fb1ca6039439d83bf05a615941cc829d1b3200d449580e102c20b847628b091622000c233809b119e07d40af862509c2007a038cb0b1626006c0188025160a019c2008ebd1d52370c3d38055006632843158d85037a))) (q (q (ReplayFast.packedGroup 6 0x168400a80030b420ecc2be80a508d6167c0098019032602da00ac15f02a606040598030800b00bc01980c50046001c0148035000a2c2c001800b1622167c00783751e7211bc5848d4701ca370c2d087bb160a32d425080bf0812017c517801f016221fc0528021076602a46978387088a2a042138209085210ac2128d59002a0c1c2be8b110a6e012c23785a11712167c587819101be1674265844d09b6057c25080bb124e021c065805b074621643878b1d03c225fa00aca310f1200541f9801d013e006c4e2401d804600747a6800f1e72032402a401f9616001c038808f02e900765888b0902b614dc00e400b9622000c0628b0d0a6e0d0c2378375014a15f4183884b010224dc00585a2803b00740d8804e802300dc65a400f962203145858029000e0014001801f16120084583801106ea0ecc3c4800f0d52167420786cd06310046001857d014a11ac008401f82b62c22008c0dd01be1c9c35482e90b3a1b3417f83ff07e1001e002803500520a7406280330046000c0038d99038600e4052846b16223aa41d98789090632d44bb81bd083a370c517806b0b3e00ac2be80210f7e11c44d8829100762c1c69780371ca2018c045802d0022224c00f82e116120064104813b02a605dc0b6819f098a018201dc005000600e4052846b16220ecc13c8788800f2c2c5828843000d00e6584800301be0374588802b03c900de01a8d2f022a370c0584035818a3612019c0291ccd00be587802980522c22015c0af000500a6588800306ea000c002803b01be22ca013c2bd0325001e585802706da1c3c003809700f222ec5824027960e0314010c0370005001e58580590006001c2358b110b020ecc17680c5161216842cf80a5005211c400c82090656054c0b68177049a067c15e8514800f2c245858b1106da0344013808f011a124c5c484a90056000c5858b11171203441b684930952009c3a48375011e05d41fe8f39011a0e842a985291e9a000c0118b0f00f2001c6c28b0b16220db46e18b05196a182433f804d1a8e02740238045023a02fc5838d3100421d3c51587550aee0142015c28306a5009e5858b1106da03443b5849307ca12a401380711609009e0018007160e020c01940239dce00160028b0a803b000c1ba83208033006400140059612000c5888b05006a2c1c0138b0f000a00ac17f857d014a0074011880a8057000c23584570d7d009e0018027162100463ad8dc300222a046a3402380062c442ac800701a62c1c0bb816d0e2e04c4116847f043a153c556401d80062c44013800316222c3c274801980360c6200ac0b5012601740028ea88027000c15e820f029e0262005c4cb00320bf423f4003960a2c24588815b002a004c3b0857d00060d0c23380db001606c4295891d05d21ff41ff86e280170054044801305e22c4458580750cd6000c3b080db08ce0d0c2be83070a6e2c240058003161201f45888b0b0cd60054009876101b6119c1a1815b0afa0c1c29b808905e2224400e8b111616002400a808900260bc403a866b00061d84233802b02e62c4458580090cd60054009808905e201bc043816b019e2854511892f017213bc0638023074229f415988f5017a15fa015c04911be236409b808500fe28543df8b070172029c015803d14fa04f40b4401d83ca167417487fd0f5614b43718077014e0e840568a490182295452984dd090a08d42aa400b961e156441a84bf0b3a01942a38041002a2c445858173005e289450f8b0f1612000c009876108ce0d0c005857d060e14dc116829900722c1c07185d9041a0072020c04911b204dc03b8b07007300f406686c0805f0054044801305e2010c04388de803b000c2338b110ab20cec00988cf0902264413283ff136d00466c2802f0071003e587800f00222c441ac80d702e6029423583b3070e2c14586801d00a625b402b403d807a0104001406d9cce2c3c5868e510aee1d6c03640e190f21cb206bc46b078e0fe456e409f8b3a1fd40788166803b2c3c05d8885013e007404382a8813f128433d80528107027c06940619e7207240e780610105035644b805681a705bc16088c10b9d00ce58381a50065024658781970122007a036c11b00d903160038b088163366442a40af877600a204cc29505c90256045802d088a025202ac67900a9025633c809480ab041c04140518fd606f42048a2f1ca2399c3e0805f196a20cc540808b00a211143ad86790236015404140678236019c3ad8ea9000a399a04ac10d010702c407340318062038200cc019002901ce3618b12804b0f04012406d81aa00b2024c0970a0100e601c80d680432c3458380490555007600e8007161100765848b110c1205cc4f8889100962214178806d162201cc0b989f111220674025888505e211bc09a87bb003a12840ad8099033a012c3dd898f09422c4400e89f10c1204d433f817302b611bc2cf83750b4225d418c8227012a16741be85b30106027c0104099930a0dd418c8095044e167433e8517013e0ffc207885101d2117a036cb0d09420f445838593095216744a5879d01310086059814d01a50076010801d0792001458780af000e1fbc010801d07920014587860301f627c444282f1030e08b43ce806d090a16c2057c57d05e22244442826313e2061c00382ef0e2e08b4057407180e2031404e80971175) (ReplayFast.packedGroup 4 0x2c3438b803f0991003e0758008801b01bc05040098bce2c2c003800b000a000c01780290012022406a817301d6036400685c302ba026c1e28821105a028c3858a3b146a28f42178b0d08de27043da89130441002e0028897000d0016584800300662c2c0118029006a001c01780151b860014728800b0aee2c4400783751e72056c354801b1a5e1fac0de81ad0546195c00e891d063205cc5828011006a00bc0038d2f0fd606f46e18a2f083a102405d80c28023022c3e08013088a3d340798215003e351c0088cb50eb6019c540802d112601840488a3101c21d2a009c035005e00cc0118029001e002c2bb8dc3000a394400d8d2f0fd606f40d682a30cae004c79c808b0f82111402a88930052000c0078b11003a0c645828173003600540028ebd00da007c008401d8afa2c442d0859f003a000c1e0846b014a0bfc10483f0803b00d4062800307822c4400d8d2f0fd606f42d08dc30b3e35640a88409145e007401a8033161600bc0148023000a39443e08b11094a003c00585771b86006c69787eb037a06b41518657002a004c79c8b050942007c0088067012a3d342c68025063a130c47d401d803a14bc23580a505fe230c01383f0803b2c4425282ff09a5006e0628020802b03140108b0680272c445848f611ec6147c29085030b3e)) (q (ReplayFast.packedGroup 3 0x1a4586853700f50036006815b16110036001800106ea1aa40d484a500d100065848b0b005e000c06283750b3e056c2d086a9001a0004009822d010e003c58284a1161a19f4237837d021d004e2be8007000a2c2c00680d5160a000400a85e71056170a008cb0b005e001404485e70026128450d8010802b03140018b0701060f22009cb0b005e001c0058005094212242174011946a02aa007c003018a2c1c48a83c8801b000c002800b000e2c2c18c8173001e26640068072801f000c002800716160c64582801902b61c9c1ba891d03521aa406a8749001e2c2c0178007018a000c0028173045a021c00b80bb02be) (ReplayFast.packedGroup 2 0x2c440178003000a001c5858375000200340058b93094a129c2ce807b0e4e1aa40b98b0901762c1448e808701aa0022005c003000a00bc0038b0b0016003400083751612056c354808900d22c1418c817301aa003c05d808700221722007c00300020dd4584815b0d52))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40004800000000000004000200000000804002008a0000004a0000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40004800000000000004000200000000804002008a0000004a0000040000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40004800000000000004000200000000804002008a0000004a0000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 53, 55, 58, 85, 87, 91, 101, 114, 123, 157, 174, 231, 234, 250] 0x40004800000000000004000200000000804002008a0000004a0000040000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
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
