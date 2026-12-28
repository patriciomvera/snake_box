import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1f22e45b839)) (.fork (leaf 0xbe15c29817) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ba36c6589b)) (.fork (leaf 0xf21a433865) (leaf 0x10de14426))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xea1cc32863)) (.fork (leaf 0x14227c4e891) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1d633c658c3)) (.fork (leaf 0xfe17c2b84f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16e27c4b893) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xf61cc31853) (leaf 0x126e46274))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xc157b2f4)) (leaf 0x1da2f4588ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1b61742d81b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1da1b43284d) (leaf 0x118629450))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ee3cc738e3)) (leaf 0x1ca2b452825)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ea35469895)) (.fork (leaf 0x1ca1b432863) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x15a29416825)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1de3ac6586b)) (.fork (leaf 0xee1cc33857) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x122894)) (leaf 0x1e62d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 4 7 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x15224444809) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1d61bc35863) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1c22844e891) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe61ac32863) (leaf 0x12f82e))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x7a0d40e815)) (.fork (leaf 0x1762744d88b) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xf21d439865) (leaf 0x13d84a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xc8589310)) (leaf 0x1622b454831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ca324628c3)) (.fork (leaf 0xba16c2681d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x5)) (.fork (leaf 0x16224446889) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1d639c718a3)) (.fork (leaf 0x1021c43786d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xa212422809) (leaf 0xb8569236)) (leaf 0x3a05c0b015229852028)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1ca1d432845) (leaf 0x10960b264))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1722dc1c837)) (.fork (leaf 0x1be2844f81f) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x124898)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(prev h 6 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 2 3 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1ae15c23817) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x2022043c861) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xf21a432829) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ba3544e895)) (.fork (leaf 0x1c22844f891) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1de37c678c7)) (.fork (leaf 0x1021842c851) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x19222424809)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1de39c53867)) (.fork (leaf 0x1e61cc29833) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xc4d82302)) (leaf 0x3b05e0b015a2904602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x2023045f8a1)) (.fork (leaf 0x1b61ec2d853) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ce394718a3)) (.fork (leaf 0xfe1bc3582f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xb4561234)) (leaf 0x34c2d8570a814e28843026)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xea1a432825) (leaf 0x105e04262))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xf61ac1d82b)) (.fork (leaf 0x14227c4d897) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1021e43b875) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x123896)) (leaf 0x17a2d459835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(prev h 5 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 1 2 (by decide))⟩,(low h 83 [84, 81, 87, 91, 67, 19] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x17a2d45689d)) (.fork (leaf 0x1b21642b819) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x19623c45883) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1c237c6d89f)) (.fork (leaf 0xe21b43584d) (leaf 0x13683c))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b635c698c3)) (.fork (leaf 0xe61ac31843) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1ea1d432835) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x121812)) (leaf 0x16e2d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ce35c678c7)) (.fork (leaf 0xc217c2d84f) (leaf 0x12c828))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x5b036)) (.fork (leaf 0x1aa2d44a893) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1d239462865)) (.fork (leaf 0xf61d439853) (leaf 0x13a844))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xbd5732e4)) (leaf 0x1622b4558a5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1c23646a899)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x133836))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xda1ac2684b)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x2023c4778b1)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x13d673282))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xdb5af24a)) (leaf 0x1f22e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 3 6 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17a2ec598ab)) (.fork (leaf 0x1ae15c29817) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b634c6585b)) (.fork (leaf 0xe21a432849) (leaf 0x1348b8))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2023f44087d)) (.fork (leaf 0x1822844f899) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1d636c658c3)) (.fork (leaf 0x1be17c2b81f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x18620c21803)) (.fork (leaf 0x16e27c4b817) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x1e61ec39853) (leaf 0x128649276))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xc357f23c)) (leaf 0x17a2b45282d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x13e2444788b) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xe21bc2782f) (leaf 0x1378be))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xb255d2b8)) (leaf 0x1ce2a4538a3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ea3746a895)) (.fork (leaf 0x1ca19431845) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xee19c1b827)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1d632c5586b)) (.fork (leaf 0xee19c2b837) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xd1d9c336)) (leaf 0x1e62dc598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 93 [94, 89, 85] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 5 4 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 0 5 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 9 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xf21642b849) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1922a444809) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1d61ac3182b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1de39c678c7)) (.fork (leaf 0x16629c51883) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1b635469893)) (.fork (leaf 0xe619431843) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x13e25c0f817)) (.fork (leaf 0x17627c4d893) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1d239c728a9)) (.fork (leaf 0xea1cc32835) (leaf 0x13065927a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xca58d240)) (leaf 0x1e22c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ce33c648c7)) (.fork (leaf 0xfa1742681d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x4e01c)) (.fork (leaf 0x1a62cc49883) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1e63ac718c3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xd214424809) (leaf 0xba56d236)) (leaf 0x1d62ec568ab)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1b235c6a859)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0xbe15c27847)) (.fork (leaf 0x17e27c4b81f) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1fe3bc758e7)) (.fork (leaf 0xfe1ec3985b) (leaf 0x13be70280))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xd95ab248)) (leaf 0x3d85f0b816e2c853096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 2 7 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 11 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1822f45d8b5)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x12781e))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x14624c41803) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1d61bc3686b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1822844e899) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1de37c6784f)) (.fork (leaf 0xd619c32863) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xda1341680d)) (.fork (leaf 0x1b627c4e89b) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xc6d8623e)) (leaf 0x3b05e0b015a2a85202c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x19631461883)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x2023fc60881)) (.fork (leaf 0x12223c46889) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1e6394718c3)) (.fork (leaf 0xfe1bc2782f) (leaf 0x11de34270))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xb6565234)) (leaf 0x1622a452889)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ae34c63857)) (.fork (leaf 0xea1b432825) (leaf 0x107607262))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xea1cc1a833)) (.fork (leaf 0x17e2844f88f) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1021e434859) (leaf 0x1408d0))) (.fork (.fork (leaf 0xc214426811) (leaf 0xd5da4246)) (leaf 0x16e2cc53897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 6 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 1 6 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 10 6 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1b617c2e85b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x15a2444688b) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1be36c6b89f)) (.fork (leaf 0xe21b43284d) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1d239c728e3)) (.fork (leaf 0x16a2b4548a5) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e635c69893)) (.fork (leaf 0xd219431825) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1422741081d)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1de3b4758cb)) (.fork (leaf 0xf21dc33857) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xce595242)) (leaf 0x1762d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1d232462889)) (.fork (leaf 0xbe16c2b84f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x610a212422843084)) (.fork (leaf 0x1aa2d44e895) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1da39452865)) (.fork (leaf 0xf61dc39853) (leaf 0x125643484))) (.fork (.fork (leaf 0xd613425843) (leaf 0xbf57723a)) (leaf 0x17a2b4558a5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f23646a859)) (.fork (leaf 0x1ce1bc33847) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xf61cc2d853)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ea3cc59873)) (.fork (leaf 0xf61ac2d83b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xdc5b1360)) (leaf 0x1822e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 4 3 (by decide))⟩,(up h 86 [85, 82, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f22e45a899)) (.fork (leaf 0xae14c23817) (leaf 0x12689c))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1021fc3b86f) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1be36c6585b)) (.fork (leaf 0xd219c32829) (leaf 0x10e615428))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x2023c440871)) (.fork (leaf 0x1c22844f89d) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b633c6588b)) (.fork (leaf 0x1be17c2b84f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x12620c09803)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1e61ec39863) (leaf 0x13b846))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x11e88c)) (leaf 0x1622b44682d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1b617c2d853) (leaf 0x129822))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x2023e47a8d9)) (.fork (leaf 0x10e18d) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x2023846f8a1)) (.fork (leaf 0xe21bc3582f) (leaf 0x118e2a452))) (.fork (.fork (leaf 0xae12423843) (leaf 0xb155b2b4)) (leaf 0x10e1a5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1ca1d432863) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x7e0dc17827)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1d638c658ab)) (.fork (leaf 0xee1cc2b837) (leaf 0x13666527e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xd159b244)) (leaf 0x1762dc59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 0 3 (by decide))⟩,(bitC h 17 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 9 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x17a2ec5689d)) (.fork (leaf 0xc21642b819) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x15226444809) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1d61ec35863) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1822844e821) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1b6354698c3)) (.fork (leaf 0xd619431823) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23a4738e5)) (.fork (leaf 0xfa1d439865) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x120890)) (leaf 0x1822c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ca354648c5)) (.fork (leaf 0xfa1742d81d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x7)) (.fork (leaf 0x16625c49883) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e639c718c3)) (.fork (leaf 0x1021c437851) (leaf 0x1398c2))) (.fork (.fork (leaf 0xd212422809) (leaf 0xb956b236)) (leaf 0x1d62b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1ca19422825) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x20230440841)) (.fork (leaf 0x17e27c4b88f) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1e23bc758e7)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xd85a9248)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 2 5 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 11 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1762cc4d83b)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x14622c41803) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1d21a432849) (leaf 0x11161b268))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x14227c4e89b)) (.fork (leaf 0x1822844f821) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1be33c6384f)) (.fork (leaf 0x10218428821) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xba1340e80d)) (.fork (leaf 0x13e2744d88b) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x11f88e)) (leaf 0x3b05e0b015a2a84602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x2023fc7b8df)) (.fork (leaf 0x10d18f) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1d6394718c3)) (.fork (leaf 0xde19c2782f) (leaf 0x138840))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xb5563234)) (leaf 0x1622a453889)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1be3646b897)) (.fork (leaf 0xd219422825) (leaf 0x106605262))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x720dc1a833)) (.fork (leaf 0x1be2844f897) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1021e43b859) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xc214426849) (leaf 0xd4da2246)) (leaf 0x3d05e0b816a2c852094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 1 4 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 10 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x104159) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xda1ac3282d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b635c69893)) (.fork (leaf 0xda1a432863) (leaf 0x130830))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1b627c4d81b) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1d239c64869)) (.fork (leaf 0xf21dc39857) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xcd593242)) (leaf 0x1e62dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1d232463889)) (.fork (leaf 0xc217c2b84f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x79072)) (.fork (leaf 0x1aa2744c895) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ea3b472865)) (.fork (leaf 0x1e61d439853) (leaf 0x124e42274))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x11d80a)) (leaf 0x1622b45588d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1ce1a433827) (leaf 0x10c611266))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xbe16c2b853)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x2023c4748b1)) (.fork (leaf 0xf61cc3583b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xdbdb035e)) (leaf 0x1822e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(bitC h 43 0 1 (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x17a2ec5583b)) (.fork (leaf 0xee15c23817) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f23d4798b5)) (.fork (leaf 0x2022043e879) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1d21c434865) (leaf 0x110619268))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x14227c4c821) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1d636c6584b)) (.fork (leaf 0x1be17c2781f) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1322240c809)) (.fork (leaf 0x1b22644a889) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1e61cc31853) (leaf 0x12964b276))) (.fork (.fork (leaf 0xda14426845) (leaf 0xc3d802fe)) (leaf 0x1da2f45682d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x10d1bf)) (.fork (leaf 0xf616c2984b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x110a1f)) (.fork (leaf 0x19e27c4788b) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e639c728e3)) (.fork (leaf 0xde1ac3382f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xb355f2bc)) (leaf 0x1ce2dc538a3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xda1a432825) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xd2d9e33a)) (leaf 0x1e62ec598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 5 5 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(bitC h 30 1 0 (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 0 7 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 9 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1822f45a89d)) (.fork (leaf 0xf21642b819) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1f23dc798b7)) (.fork (leaf 0x13623445883) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1d61ec3582b) (leaf 0x11562326a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1be36c678cb)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e6354698c3)) (.fork (leaf 0xe619c31843) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x105139) (leaf 0x4207c0e81b)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1e23a4738a9)) (.fork (leaf 0xf21d432835) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xcb58f240)) (leaf 0x10e1b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ce33c638c3)) (.fork (leaf 0x10315d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x5602c)) (.fork (leaf 0x16a2744a893) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1da3a4728a5)) (.fork (leaf 0xee1d439863) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xbc5712e0)) (leaf 0x1d62ec558a3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1f23646b899)) (.fork (leaf 0x390360680ca18822024) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xee19c2b847)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1de3ac7386f)) (.fork (leaf 0xfe1ec3585b) (leaf 0x141852))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x12581a)) (leaf 0x1722dc5a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(bitC h 27 0 2 (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 7 6 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(bitC h 45 0 1 (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 3 4 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1822f45d89d)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1f23d4728d5)) (.fork (leaf 0x18628c41803) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c23746d89d)) (.fork (leaf 0x1d61ec3686b) (leaf 0x1358ba))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1422744c821) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xce19431843) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762744d893) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xc758730c)) (leaf 0x1822c4568a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xc21742d84d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x2023c470881)) (.fork (leaf 0x16224447889) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e63ac738e3)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xb212423809) (leaf 0x11b806)) (leaf 0x1d22c454889)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1ca1b432845) (leaf 0x1328b4))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xf61cc1d833)) (.fork (leaf 0x1be2fc5089f) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1021e42c839) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xd65a5348)) (leaf 0x3d85f0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 10 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1b61742d84b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x15a2744888d) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1be36c6789f)) (.fork (leaf 0xfa1b43284d) (leaf 0x117e2844e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ea3cc728e3)) (leaf 0x1ca2d4548a5)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e636c69893)) (.fork (leaf 0xda19431845) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x7a0d416825)) (.fork (leaf 0x17a2744d81d) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1da3ac718cb)) (.fork (leaf 0xfe1dc39857) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xcf597242)) (leaf 0x1762d459833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfe17c2d84f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x640a813024043084)) (.fork (leaf 0x16e27c4c897) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xee1cc31833) (leaf 0x125e44486))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xc05792f0)) (leaf 0x15a2ac4682d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x10d613424))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xd219c32863)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1021f43d83d) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xdcdb2362)) (leaf 0x1722dc54839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 8 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 4 5 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1822e45a899)) (.fork (leaf 0xee15c29847) (leaf 0x12681c))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1021fc3d86f) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ba36c6585b)) (.fork (leaf 0xd219c32849) (leaf 0x10e615266))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xf61cc35863)) (.fork (leaf 0x1822844f89d) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1d636c678cb)) (.fork (leaf 0xbe15c2781f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x11620c05803)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1de3a4738c7)) (.fork (leaf 0xf61cc31833) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x11e80c)) (leaf 0x1da2c45688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xbe16c2981b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x240280300400420780e010) (leaf 0x2023846f8dd)) (.fork (leaf 0xfa1b42682d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xb0d5a2b2)) (leaf 0x3483905a0a814a28842024)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xea19431845) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xea1941a825)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1de3ac5586b)) (.fork (leaf 0xee1cc33837) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xd0d9a244)) (leaf 0x1762dc598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 43 [41, 35, 59] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 14, 8, 32, 48, 80] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 0 2 (by decide))⟩,(low h 82 [81, 84, 90, 66, 114, 18] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 9 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xc21642b849) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x19224444809) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1d61ec3786b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x14227448821) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ae35469893)) (.fork (leaf 0xd619431843) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x13a2540e815)) (.fork (leaf 0x1b62744d88b) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1e23a4738e5)) (.fork (leaf 0xf21d439835) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xde14427847) (leaf 0x120810)) (leaf 0x1822c456891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ba1742d84d) (leaf 0x12b826))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x85)) (.fork (leaf 0x16625449883) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1d639c71863)) (.fork (leaf 0x1021c437869) (leaf 0x139842))) (.fork (.fork (leaf 0xb212422809) (leaf 0xb8d6a236)) (leaf 0x1762b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1ca1d432825) (leaf 0x10960b414))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0xfa1ec3983b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xd7da8248)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 2 4 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 11 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1762cc5583b)) (.fork (leaf 0x1ae1dc2b817) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x12622c41803) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1d21e434865) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x17e2dc4f897)) (.fork (leaf 0x14227c48821) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1be33c6388f)) (.fork (leaf 0x1021842c821) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x7a0b40e80d)) (.fork (leaf 0x13e2744d893) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ee39c638a7)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13c848))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x11f80e)) (leaf 0x3b05e0ad1542904602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x202304588a1)) (.fork (leaf 0x1b616c2981b) (leaf 0x12a824))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e63ac728e3)) (.fork (leaf 0xde1ac2782f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xb4d62234)) (leaf 0x1101a7)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1ca1d434865) (leaf 0x105e04406))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1622b41882d)) (.fork (leaf 0x17e2844f897) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1021e43b869) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xd45a1246)) (leaf 0x17a2e45a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 1 3 (by decide))⟩,(bitC h 18 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 10 3 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x15626c45883) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1c237c6b89f)) (.fork (leaf 0xda1ac3284d) (leaf 0x1368bc))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x16a2b4528a3) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xe61ac31823) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x17627c4d81b) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f23a473869)) (.fork (leaf 0xf21dc39867) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x121892)) (leaf 0x16e2d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1a232463889)) (.fork (leaf 0xc217c2d81f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x6a054)) (.fork (leaf 0x16a2744c895) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1e61ec3a873) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xbdd742e6)) (leaf 0x17a2c4568ab)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1c23646a859)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1338b6))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1a233c2884f)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x2023c4768e9)) (.fork (leaf 0xf61cc3585b) (leaf 0x13de74282))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xdbdb024a)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 3 7 (by decide))⟩,(up h 86 [85, 88, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17a2ec5983b)) (.fork (leaf 0x1ae17c2b817) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1f23d4798d5)) (.fork (leaf 0x2022043f879) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1b632c4d85b)) (.fork (leaf 0xe21a432829) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023fc4087f)) (.fork (leaf 0x1c22844f899) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1d636c6588b)) (.fork (leaf 0xfe17c2781f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x12222408809)) (.fork (leaf 0x1722644b889) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1e61ec39833) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xba14426845) (leaf 0xc357f2fc)) (leaf 0x15a2944682d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0x1b617c2d81b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x10ea1b)) (.fork (leaf 0x19e2444788b) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1d639c728e3)) (.fork (leaf 0xde1ac3384f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xb2d5e2ba)) (leaf 0x1ce2dc548a7)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ea35462895)) (.fork (leaf 0x1ca19431825) (leaf 0x131832))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x620bc1682b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xd259d338)) (leaf 0x1e62dc59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 43 [47, 11, 107] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 5 4 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 0 6 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 9 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1b21642b849) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1f23dc798d7)) (.fork (leaf 0x11e23445883) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1d61ec3584b) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1662ac51883) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b635469853)) (.fork (leaf 0xe619431823) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0xee15c1b817)) (.fork (leaf 0x1b627c4d893) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1d239c72869)) (.fork (leaf 0x1ea1d439865) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xcad8e240)) (leaf 0x3603c0600b115c2a048030))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ce35c648c7)) (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0xf15db256))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x4f01e)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1e63ac718a3)) (.fork (leaf 0xf61dc3a873) (leaf 0x12263d272))) (.fork (.fork (leaf 0xd216424809) (leaf 0xbbd702de)) (leaf 0x1d62b45588b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1f23646b8c9)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xde19c27847)) (.fork (leaf 0x1be27c4b81f) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1de3ac738cf)) (.fork (leaf 0xfe1ec3983b) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xd9dac248)) (leaf 0x1822e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 7 5 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 3 3 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1822f45d8ad)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x12789e))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x18624c41803) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1d61b435863) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1c22844e899) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1be33c4784f)) (.fork (leaf 0xe619c32863) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x13e2744d81b) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xc758723e)) (leaf 0x2f0580ad1542904602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1a632c61883)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x2023f460881)) (.fork (leaf 0x14224447889) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1e6394718a3)) (.fork (leaf 0x1de1bc2782f) (leaf 0x11e635270))) (.fork (.fork (leaf 0xa212423809) (leaf 0xb6d66234)) (leaf 0x1d22a452889)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1be35c63857)) (.fork (leaf 0x1ca1d436865) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1be2844f88f) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1021e434839) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xe214426811) (leaf 0xd5da4346)) (leaf 0x1ee2fc5b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 6 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 1 7 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 10 6 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1b61742d853) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x15a2744688b) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xe21b42682d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1da3ac728e3)) (leaf 0x1ca2b4548a5)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e636c698c3)) (.fork (leaf 0x1ca1a432863) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x14227c1081f)) (.fork (leaf 0x1422744d895) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1de3b47586b)) (.fork (leaf 0xf21dc2b837) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xced96242)) (leaf 0x1e62ec5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1d234464889)) (.fork (leaf 0xbe16c2b81f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2402803004003004)) (.fork (leaf 0x1aa2744a815) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ea39462865)) (.fork (leaf 0x1e61ec3b873) (leaf 0x125e44274))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xbfd782ee)) (leaf 0x17a2b45582d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b23544c859)) (.fork (leaf 0x1ce19c23827) (leaf 0x10d613266))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x20238440861)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x104a07) (leaf 0x13f677282))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xdcdb224a)) (leaf 0x1f22e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 4 4 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 12 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17e2f45d83b)) (.fork (leaf 0x1ae15c29847) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1021fc3783f) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b634c6589b)) (.fork (leaf 0x1d21a433865) (leaf 0x134838))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023e440879)) (.fork (leaf 0x14227c4e821) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1d633c6588b)) (.fork (leaf 0xfe17c2b81f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x14620c11803)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1de3a473867)) (.fork (leaf 0xf61cc29833) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xc2d7e23c)) (leaf 0x1da2c45682d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1b617c2d84b) (leaf 0x1298a2))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x2023e47a8b9)) (.fork (leaf 0x10f18d) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x106121) (leaf 0x2023846c8a1)) (.fork (leaf 0xe21bc3382f) (leaf 0x13783e))) (.fork (.fork (leaf 0xce12423843) (leaf 0xb1d5c2b6)) (leaf 0x16e2a4538a3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xca18c22825) (leaf 0x103e00260))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xde19c17827)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1d638c6586b)) (.fork (leaf 0xfe1dc2b837) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xd1d9c244)) (leaf 0x1e62ec5b8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 5 3 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 2 (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 0 4 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 9 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1b21842c857) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x19226444809) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1c23746a89d)) (.fork (leaf 0x1d61ac3184b) (leaf 0x114621440))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1c22844e821) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1c61ac32863) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xbe15c0f817)) (.fork (leaf 0x1b62744d81b) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1d239c728c9)) (.fork (leaf 0xfa1d439835) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xc9d8c240)) (leaf 0x1622b448831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ce324638c3)) (.fork (leaf 0xc21742681d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x87)) (.fork (leaf 0x16626c49883) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e639c718a3)) (.fork (leaf 0x1021c434851) (leaf 0x12163b272))) (.fork (.fork (leaf 0xb214424809) (leaf 0xb9d6c236)) (leaf 0x1762b45588b)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1b235c6a899)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xda19426845)) (.fork (leaf 0x1be2fc4f897) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1e23bc758cf)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xd8daa248)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 2 6 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 11 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x18622c41803) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1d21a432829) (leaf 0x11161b434))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1c22844f821) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1de37c6788f)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x13a2340e80d)) (.fork (leaf 0x17627c4e89b) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xc658523e)) (leaf 0x3b0580ad1542904602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x18e31461883)) (.fork (leaf 0x1b616c2581b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x11018f) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d6394718a3)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1388c0))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xb5d64234)) (leaf 0x1d22a453889)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1be3646b857)) (.fork (leaf 0x1ca1a432825) (leaf 0x106e06262))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x7a0ec1a833)) (.fork (leaf 0x14227c4b81f) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1021e43a859) (leaf 0x140850))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xd55a3246)) (leaf 0x1ee2e45b8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 6 3 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 1 5 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 10 5 (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1fa2f45689d)) (.fork (leaf 0x105159) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x13a2444688b) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xda1ac2682d) (leaf 0x11762726c))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e635c698c3)) (.fork (leaf 0xd219431845) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xf616c1d81b)) (.fork (leaf 0x1b62ec4d893) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d239c54869)) (.fork (leaf 0xf21dc39837) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xcdd94242)) (leaf 0x1762d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1b232462889)) (.fork (leaf 0xc217c2b81f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2102202402803004)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1da39462865)) (.fork (leaf 0xf61dc39863) (leaf 0x125643274))) (.fork (.fork (leaf 0xb613425843) (leaf 0x11d88a)) (leaf 0x1da2c4568ab)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1b235464859)) (.fork (leaf 0xce18c23827) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xee1cc2b853)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0xf61cc2d83b) (leaf 0x13e675282))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xdc5b124a)) (leaf 0x1822e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(bitC h 43 0 2 (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17e2ec598ab)) (.fork (leaf 0x1ae1dc2b847) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x2022043c871) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xf21a432849) (leaf 0x110619430))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x17a2d44e895)) (.fork (leaf 0x1822844f891) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x19e32c6384f)) (.fork (leaf 0x1021842e821) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x15222414809)) (.fork (leaf 0x1b22844c889) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1de39c63867)) (.fork (leaf 0x1e61cc31833) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xc4581300)) (leaf 0x1da2b44682d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x2023045f8b1)) (.fork (leaf 0x1b616c2984b) (leaf 0xeadce252))) (.fork (.fork (leaf 0x720d412815) (leaf 0x2023f47a8dd)) (.fork (leaf 0x13e23c4580f) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ce394718c3)) (.fork (leaf 0xfe1bc3584f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x11a804)) (leaf 0x1ce2dc53827)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ca1b434865) (leaf 0x105603262))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x106a0b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x123816)) (leaf 0x1e62ec59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 5 6 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1822f45689d)) (.fork (leaf 0x1b21e42c857) (leaf 0x128820))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1f23dc738b7)) (.fork (leaf 0x15623445883) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x115623444))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1de3ac678cb)) (.fork (leaf 0x15a2a4528a3) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e635469893)) (.fork (leaf 0xe619c31823) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x13e26c4581b) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e23a473869)) (.fork (leaf 0xfa1d432835) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xcbd9031e)) (leaf 0x1762dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ce35c638c3)) (.fork (leaf 0x10c15d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x5702e)) (.fork (leaf 0x1aa2744a893) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1da3a472865)) (.fork (leaf 0xf61d439863) (leaf 0x12363f272))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xbcd722e2)) (leaf 0x1d62ec5588b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1c23646a8c9)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xa213c2684b)) (.fork (leaf 0x1be27c4781f) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1fe3bc758cf)) (.fork (leaf 0xfe1ec3583b) (leaf 0x1418d2))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x12589a)) (leaf 0x1722dc5a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 77 [79, 69, 13] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(bitC h 45 0 5 (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 3 5 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x13224444809) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf61bc35863) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1822844e891) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ae354698c3)) (.fork (leaf 0xce19431823) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xde13c1780f)) (.fork (leaf 0x1b62744d893) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xc7d8830e)) (leaf 0x1e22c4568a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1aa324628c3)) (.fork (leaf 0xfa1742d84d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x2023c460881)) (.fork (leaf 0x14224446889) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1d639c718c3)) (.fork (leaf 0x10c16f) (leaf 0x11f637270))) (.fork (.fork (leaf 0xd212423809) (leaf 0xb7d68236)) (leaf 0x1d22e454889)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1ca1b432825) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1722d41c835)) (.fork (leaf 0x17e2844f81f) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x124818)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 2 2 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x15a2744680d) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xda1942682d) (leaf 0x11862926c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1de3ac738e3)) (leaf 0x1ca2d4568a5)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b235469895)) (.fork (leaf 0xda19431825) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xda19416825)) (.fork (leaf 0x17a2744a81d) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1de3ac658ab)) (.fork (leaf 0xfe1dc39837) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x122814)) (leaf 0x1e62d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1b633c658c3)) (.fork (leaf 0xbe16c2781f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ae27c4c897) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1d239c718a7)) (.fork (leaf 0x1e61dc39863) (leaf 0x126645274))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xc0d7a2f2)) (leaf 0x1622b45288d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1be3746d85b)) (.fork (leaf 0xe21a433865) (leaf 0x10de14266))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xda1ac32863)) (.fork (leaf 0x14227c4e899) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1021f42e83d) (leaf 0x142854))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xdd5b324a)) (leaf 0x1722dc4c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 4 6 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 12 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x164a169c2d315ae0b3a1b3ca69104a1a5c36343659462211452b43638ed2274a1b0c6930cd50d7e114859886bb1a94489435b9d62141c75943598452167a1a9cf0702a63c221a1c34314d50d163e787cd02610d0e3798b150de90cde3e587c902610cb61968a68866b1da44e9433384760b3a0fec1fd14dd0cc634c893d12210cbe11782d0865b1b1458a86c2865722f43e5869f0cd50ca645d8130864f054c2ef432586ea0dbc097432389d213c403f850302690c860a487bf0e661cb218ec1490e661d94396431984460b6218bc2d915ba0b4a18ac1f714dd0c4640187a510a90c36415883315010c264b2896702610bf63648a68858b238c16242f3923e246c54042c787da0fbc09742c591ce04fa160c6cd14d10afe53885c5014609da159cadf0fa90abe2e28592855b0fa41f3812e85570f0c1e4813485333ca479c41b7836e35ba14ac1b71ad90a460db8d6a84f306dc6b44275836e359a0acc15918f909ce0ac8c7a84e3056463c426f82b231da136c15918e906160c28c6e84d706146364269830a31aa132c18518d1096e0c28c668313062462842598312313a129c189189909460c48c4a849f0624624424980163102123c19517d108f60ca8be6846f06545f241f5832a2f8a0f8c187178d06360c68bb683df06345da418f831e2ea20cfc18f174d060e5cc819f03062e2a0f5c19f170d071e5338650838b298c320405d94ca01720e1c90f165a244a0e0c6b1102d06fe1f1812e837b1c3c3888a808377051c33888a90cd506e66c283571b0d06de6b180011ac906be0f98a6e835725a44b58130835318fc0e3879a80930e5c024839e832f29b43cc8b0d0f2d06465df8bc1031719ec53940a98d1202a45384189988a0524623418598c631940c0ca6f03021d3c538417798a62b0462a417198fe32040adc1b514dd0566638814d18e503d66188c2f18062ae4602400b801630ac60c400b835203d40ca8beb03262f740c88bcd031a2ef40b8815b02ee06140c4815900163cdc79a8b4c8017002c5ad415982b22da20c4c18916e506160c28b8082ef05dc5c8415b82b62e820b8c18b175d03d60ca8193030e06340c78bff18022fbc5f48bd917b62f445e48bb71752065c0c1817117122e2c5c28b7901ea2dda0cbcb99172a065a0d4c1950326061c60a8c17180630140d28bfb17d22f6c5e38bbf15462f020d2cc0518062fb45588bee833f067c5ba814116ed067e0b88b78832f1b8c535419597be052c5f04193830e06445e54187832606540c3818302e22e6c5ce8b9517122e2c5c28b7901e62dda0cac18f1755064e0c68bb8832306440c7818b175906460c68bba831f2e8c0018ba4831b2ec40a38bb28317056c0c38b9e82b705dc0ad8b8e82ef06140bb8b7e830b06240c28b70831306240c58f351e662d2a0c5c00b16b106260ac8b66830f056c0c18b8c82b705dc0ad8b7c82ef06140bb8b6e830b06140c38f331e622d220c3c00b16ad06160ac8b648307056c0b88b7a82b705dc0ad8b6c82ef05dc0c18f311e5e2d1a0c1c00b16a905de0ac8b6282e3056c5b5817102ee3cb47958b4282ef002c5a8417182b22d7a0adc15b02e23cbc7968b4482e3002c5a9415b96c205665328b5c801729845a7400980122c2c005415580122c24005415380122c1c005415180122c14005414f80122bec005400780122b940054005800a2a44003414d800a2a3c003414b800a2a340034003800a2a2c003400180022a24001414980022a1c001414780022a14001414180022a0c001413f94ce298c53e413594ca298453d413194c6299c53c412f94c2299453b412d8016297c004412b8016296c004412994aa002a093ca43001504964f9800a824721ec003412190ea001a08fc873000d047642c80028237214c00541198ebe001a08bc757000d0456394800282271a3400341118d16001a087c6690005043633180028217197c00341098cba001a083c65b000d041632c8006820718c400140f78c5e000a07ac62d000503ce315800281e3001c314800481db001c311800481d7001c310800481bf000c30e800081bb000c30d800081b7000c30c800081b3000c30b800081af000c30a800081ab000c309800081a70024308800a81930024307800a818f0024306800a818b0024305800a8187181c00440c18c0a002205ec603001102ee2fe80088173177400440b78bb6002205ac563001102ce247800881630dac00240af86d20012056c367000902ae1b28004814f0d8c00240a586c20012050c35f0009027e1ae800481370d640024099866a000204ac3270011024e192800881230c8c0044083832a0012040c191000901fe0c7800480fb0634002407b830e001203cc185000901de0c1800480e702f4002407181720012037c0b7000901b605a800480d702cc002406981620012033c0af00090196056800480c702ac00240618106000202cc07d0001015603d800080a701e4000404f80ee0002026c06f000901260368004808f01ac002404580d20012016c065000900ae0168000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x5c46414495983a12465f88c0683232e140c8429997060642123c299048e124478f4247848e3c9a14cc299092a124478e4495848e3c921c5c38b1dbe125476a438b87163ba2258c4b11dba125476944b187163b9a246c48d1db61254768448d87163b9214ac295093239ba14ac3831cf90a4614884991cd90a461c18e7a84f309e424c8e6884f30e0c73b427184e209e40dc8d9084f312946cf4271894636b2137c26f04e206e46c74271894a3672137c4a31b5509a6134826f03723632137c4a51b3509a62518da884cb099413481b91b1509a62528d9884cb128c6d341b7836e09942628d5284cb129c6b04251852a09442628d5084a3129c6af41f5852207d42628d4e83eb129c6ae41ef84f207bc2628d4c83df129c6ad41eb83d609c40c78c5b04d107ae0b88c86833f067c137826504a231620cfc171190906460fa848d032207bc0cf81eb0961176631f804114d1175e72a8e53124629ca208c41114e11756171816b04c512de7148e2b07be12da2e9c00110fe21b442e4085828e022c04241578292127c0b0815688e7051c349847288ef050423b438d82920e3224ec14701460212113c147044d0ce6000833d093a0ce22e8c149035a05ec0ab4365828e0d82195c14706550026004836487d7276c4f289d0855f0fac15745cf85ca0c622e5c6b70f7206ea160ca690d8e2c4416045b9921e2c6c48b41d185a22b3c16a41cf94da073c55e81d08b5f166c57c85968b3b167456e8596817f052c05f45ab8fca29c22c7c7e314e1162e3ef8a708b07001c42a4581800221722bfc153149115be002887c82ab055430040fd81fa29a22b5c6c514d115a63638a688acf000419c4565919e29ca0a7c14f1291158e0a48156892f053c24b4561829a1d822a8c147010903e607c8a6881f703ec53440ff81fe29a2017c141005d0db6002836c8a9f05442b441d583aa29b22a5c1cf14d901d600180748397072c536454583a229b20e9c1d314d914de0a4872c84f709ec538427d84fa29c213fc27f14e114d63c98a6c8a630554528452d8012295a295c6f914d514a60a3866a8a4f1bf453545258de629aa291c6fb14d5094e37b8a6a846f0024304418f84a608dc61c8c3b01ea29ac60c8c1f1812063c28fcbed0d6a2fba11bc237183107360e68a6c8a3b248435281c28a2729a4410867905f912c62588b96846f08dc611449389263bf2286c4931df506460c88bc2891b12345e9450793ca274a281ced713da3b62280c1690106098a27dcdd70796376227ccd070fe6342227bce2911d238aa27acd070ff2342226cc397014a0e62262cd49032a351a261cd151a2e341c6848cfb15c233ca25bc8f3150112ce3ee8a7087a70e7c54a839a83f707ec537430f94262834540424985e6244a11ec8e511c22a02080ca6902022a5407e41f18eca1dac09841a5949619120cac30f14e221245354193848a090c09741898eda1dbc0984187828218d20c2c8a9114a04c20bbcdd707a637620acc91116622432005c177096605640c2818d18c2062411e81f10016061c0c981951882310c0d2824917de2fb46188c2f177e2f0407286bb14d109265e38bdb04922fbc6188bd10da229aa124cbe917ae2f9c5fe8c111832309a0f8c1f117ee092407a8c0c847b092407a823d182230a40058c42896705c46454177993e32742598c8d02ee323a259c18d18ba09ac139825982e232220c6c259096608dc614818d047a304a259cc3f046e308c60c4237831a303c60681a5031f060c5f9418d830607c45fc4183846e12cc25b818d031e12c40c144b783222f12259c48d17a912c65378b9500b62e4a253cd55000e355a252cd93000a3652251cda1111a368a24cce63090a399224acecd0a823b3a249cef90b563bda248cf1902aa3c6a123cf2100123c8a11ec1f117fa091c246819317b107c611e8491032207c2248c48d17ad06465df819114d2023c5e0448f811a29cc4908a6884ef09dc53842a99a0e0aa4684448d979e02a45e8448b985e30c4391871d027d122669882e91a6507de31d86c483e729bc0f9807903ed120e0a5813486ef00041bb8482890f27844e64483867a0ce223fc9d3165e273223dceb10a1a3aca23bc6950c7618d2239c8af0cde19aa237c6d305f90f76349869502610f5e1ee83d702691196538841108c7027409a43df9c5238ac47c8a72837f0f7c0df4281850229c222ac06300ce097a228c07300de097a04fc415013e106a227c95512ae04c2226c701027d11263658a68888b29b40b2820103a5089e1138084888722044438130887f140c2828134886f032c066812e886b12141df4433800a02e405b836c88430b4416d8ae3102d104e4668a72882309dc13e807b081b0a2409a440b8e362a02204ceb113563aca201c8f711f604fa1ffc96313950fce12f8aa104c50d662e28358865322f419443ed9dfe173478041f9958a07e21f2c96112be04c21ecccbb19a10ece683828d1a110eae381870506d50ea649e89188747234c53943a18a2629fa1c9c7030f3a21521c8c999165226721c7c55507750e3639a872c87173b840a88ee286670c2c19943899d623acc4da89b7027d02a60548a6a870b37ec70843839ce2053c739437b9e060dea1bfc5a90b2d0df63f38a7086a70d4c786437b86a63c2a1bcc9a513462a021b5ca3114522a021b4c59d15b2)) (q (ReplayFast.packedGroup 6 0x17dc0e843b5890a24f41da400b8532185c3b98ca10ee21d7c005477383d6002a3b8c72319191d9e73f89631d010a66629816d18a906463b381910bb20a623b3ca6d0532010c0c847619e2e091a3afc18f03191a0635586810a511d760d981b513990e3e1aa838e8eb728dc4ae8a068aaf121449c841e8a9b155c2a689d4824304844ce47598d561ab4098475782620f943a6831c8eab254c50345258a56041c29247538e061c14540475194e60d0433ec6790825012e53586ff0cfa14aa018c031009600ba1b2c68106c91d3e43889a08e8b29bc02b8a6f0aaa05fc0d881ae8e8724ac5394741806e00ba043c097010d048609089948e171c2c3848a80879b0f3409a47378b86167a377c30b0ddd1cbe75c8ebb06b63a84752472d90be160210bccb5042e32da395cd070ffa34220cfccc10307328c2f340f5830603d40cf4729994607ac5378cc3198a1c8c6558c8d031d1c9e6f087259b6e372a07eccb50f4232da022c0fd008a03e2391ccb5041232da390ce29086238aa38eca6d026a19a401c86c48e373a54752471784b209ca38accdd19c91c460b5825c8e1f16a42cf46fd83e21bda37dcd070ffe3422201ce29080638aa089c3a30226104a116c22b045a04ba37ccd71068235ca37bc72f0a6d1bce3f586f2826730c46178133027204d237ac2150a9d1bce3f88a808de3388471b4087810e1542377c1b3059d00ce02b80328dd7276c4f08a808dd307c44e646e39d321b867548eb88dbf196430583530c1e09641bd82728daf1fbc09f46d1862629fa366cce519f504661678acd05a9045e08c81170b551b2e34185288d9329a433c88310ad50b861708305062d19ce53486ff0ce60bf213dc27b158a09f2363c74b0b55199e11d8666824f049c54046c594da152c55f81d48d8729b426c86690a9504ee09e813b14fd11be534866f08de0d92360ca71050e05cc14046bf86160b6a35ec7670ec604c22c5c67d0fee162a0bdc15f02f6158a35dc15f0332158a35cc39915ce0e7235bca7105121abe04e827a871b1d8c1c646a994d219d437f82fc8d4f1ac453489210cea1bfc41282fc8d2b253c4a881308d27207c2c7c769102d0df61be8b1d0b1d033e4a780ce8ccf03443334691934e26a409f468f831629a22e9ca6d040a00f40e7428194e209fc555828083f329bc0fc8314819f218c2e940338066033c0ce802e8d1b205c11d868b908229c2344c5a90466165233fc33d025e0584255823f0cf705e42b14677895e12b4097466b94da14fc0b581cb83962b2c0e646698402081409a466786160bac0cd82da844f028c04582268ccb29b401e82050a89198e35485288cc325644ad81308cbf248c539465d9c7238746ff8e088cb73a4475346579d223a8a13cce851cb209e230ace2f1c8509d613a8e1e8c13381470f46079c0a3862302cddd1be506e60dc8dc68c0736cc6e344a79b663732251c4a7094518066868d208bff343469345fd892233da2fdcce119ed17e66708cfc84db09b4668417182e232b22f8cc93195917b60b88ca68bcf324c65344998932179c3048e868933126474945e78bca09e43038e5a8bcb177c3028e448bbf17743018e308bbb09d43008e1a84eb09d42ff8e0684eb09942fe8df484cb07bc2fc8dde83df06e42f88dc8837306e40f7826504ea35e20dcc1b91b6907be2ed81ef0bda34e22edc4950bce348a24ac4930bca343a249c4910bbe33e2248c4910bba338a248c26d0bb6334a136c25b04da32f212dc17104b632a20b8c24f02e232521c9c82f000e0e4a188c82b000e0c421b0c8b90cda051c3e0868306c10c7e526865680bf0c7c02f41458bf605120c1c1830c29067e0c18c1f033e125461b424f8306093c2488c2087170e2c249460d8c1a124a308c38b0c21196630686108ca73abc75f46519d5a3afa327ceaf1d79192e7568ebc8c8b3a3474f46439d1a3a72320ce4f052918fe7138e3c8c6f389471e46359c4e38ea319ce251c7518c66fd8e128c5f37f4709462d9ba637a2315cdd51bd118a66ea8dea8c4f09c46df44a5894a36fa312c4a51b8106de69681b68c4734bc0db45ef9a5e17ba310cd051a31187e6818d188c3b341468d461b99b233b230cccdb19dd002e0058cc88c2f002c6634615983e093a0c1c61503062fd230acbf11815091e788824684e73c3c123426b9e223c5212ccf0f1e2906360c68cb083d70634657400b831a002c659418f83d6325a0c6c61504b209cc135818f031a317a30ac1eb1935184e0f58c98848f3c4c12343539e0a0d4a249cef50925184677984928a1b3bc4286460f9dde14321c5cecb07151836764838a89633b1c258460b9d8a12c2246cec3091912663048e82852b398414a42919cbe0a421c1ce5d070612647354383870639e2304c6070c12395c24c8e668c130e0c73a46079c82181671686039c2e180670185ff9be217f66ed85f99b8a17c60dc8db084e3360413844a59b0609c2137cd7f04dd09a66bd8268894735dc13241b984ea128c2528d7503723622252c4a51b2d128e2518da4836f350c0db45ef9a8a06da128cd4104a1131669f825083eb34ec0fa44a79a6e07ba13ac5ed04ea129c69a84c51a95129e2538d588bdb347c2f3cd0b0bcb33d42efccdf0bbb333c2edccb904db329412dc1711921093e61a819e82e312540b8826d04b6315c619824e82e3) (q (ReplayFast.packedGroup 6 0x36dc3178dcb1bc237dc70786350c82235c4658def031e30bc12785f1033e33546728cfb1a2234940fa82691b6e372c6f08df714d624e470a8c191c421e546ff8e370bf6382472586011c3a0a442518e330fc6180c72386450c0a0e0c30387e50c2a3a6c13c88cc91af244c24788c100da161c2b8889b0ea234740a58cf10ec23234228842d04be0a945f782e518062be446585f514d6234c2448cdd0b0e332c5348ec105ba17ac05d8e290af23bfc71f85891dda235c489892114e5235e617824f0c1a335c6748cff031e17c40cf8cd519ca130c69484c504de33ec6888d2503ea09a46de8daf1b6e37443c4861b0c3e06dc3128629119637bc6fc862f09f6370c6e58de11bee383c31a864114d624e470a8c191c421e546ff8e370bf6392c300829109461f8c32283ce91ab232c487892114e5234e441893d121923062c385710572226a3a8c06b1181052e0368bef0ec2323453685710b0e1154228842d0296008400c8cdd15f2232c206826307e6097c5348c03011e123c035883905fa15ac6ff81c3122634cc0858daf1b8613ec15c8af9119637bc2c38ccb0c3630bc127860d19ae33a4310818f0be2067c66a8ce51a02130c31186270c5a0e142428e290af23bfc71f85891dda34742fa8d291d8229ac262893904de385420b8c191b7618cc1aa87951b9e190475085f91bca0e24688875090c32884298406d8ae2161c43085710b0e01b412e82e514d21a64535486187e629a434c8a6a8d2b1a54430858091a3113c431858087a3375c5798dd8879f370c3018de31bee382470e8e331c8e0e0c3f28e9b119a09e430a86070c0a375c6ec83cf07a229fa467c61504f1233674b877a919722ac53948c994fe152410383148ec3161c2b8876100da0b8c13147618b0e15c4171825c8ea334946fc81f51c1a09a47108db71c6e372c7258de1052237dc3f18e090c8a38743258e330cb2391c1a983830ec21f941bd8e9b0ea11dce75c83530c161dca462c88903112306038825e917f165457b859a91731db44b089ca916f24f4458c9211231075653681d51532074a365c6cb17de1faa400c69f0cda1ecc40041a78346069c09748ad815a04d244dc25d00da098a44cca7119e213e444accfb1a211b8e30587e30dc51d467548750807300e4449c20503ad223e48b8b19121917be50c85ee881b0a1c206488185ca29a243ec8b1116a04c2400c8b50d0a14a227acd071a1213d44008a808987345c2618cf119f521ee348899c90f30eec57483b88e571cac37d813e90ef229c43ac921121d11ee1668d1c87433ac4759847b074121ce53682eb0a9508864908a72843f087c1108a7e9093145409a89b5109121b63f18e9890bf023c12f485d8a2a04d242dca39140d216620d8ae90831215e42084b28d1f208433c856a811f023c34748559226070c21a48538f76286450348518f8e28dc503484f91f61a44426c003085604d2425c16304b92126001813e908729cc4318a15074520ee05380ad07a520b6437858090570bdc12e482382c613a240ac2ff04b9201601d81349007253451a8a068d971ad453545238d561b2a226c6ff0899094e53582531626148a3ffc25d00fa09823fdc0b102691fde534869b05f91fce19f84e68fe329b40b587ef806e069c0e647eb81ea306239bc5a90e6d1fa632f84850872245a3b3ce4b0c960a4432c87e306a63a643b08ea906f61d4675c860b0c1d1ca60a6813e8dbf29cc50c87508c1b0a6439445038a061b7a2ebc5030c1912662eb87670532064437c84991d4519062eb864084f31d9c2eb8278891b140c24643838bae0e0a309c2990c25128e37c84a284d31be413444958532064424a8d2684df1be413746278df2189a0f5c29903d5063e14c818e82e3064414c8170831b0a640c641ef85321be40c881ee8373064414c86f9037117f614c81910bf9124e14c8191092517760c886f905321772132c19105321be41328df28bdb064414c85ec8bb70a640c885da8fcf064414c84951a4109b614c819104d9096e14c819104b5093e14c8191049d03d614c819101e9124614c8191092233f230dc00b0c351866005861884eb0a6437c819104e9196628186588717140c1c546118a061842258c5030961182e281860a8c8b1d9c32246438ece190a148c5d705210a562eb8e5105291f963b38e888fc71d9c74547e18d3a1a8409847df839a011c0e947dd835a06c409747db826a10fc19f84ea8fb30b5c55b82d88fab29b429f81cd007e010c19647ad876634523d5c9d913ba2a023d2c791092e29fa3d1c8ad115e04c233eca6d007e0bdc33545ef924219f2252c0350d7110b668382a71a111096212842d14fd094637c85d70ece140c5388cf3076617ec68885ff1a5609442f7826f094a36ec3168dcf070a37943198df90c8238343218e210c9638dc32c8e4b06a60a443b08e8b06f63a643078ea91d72182a3cdc2e503a10d7e2e2835e8f3330c43838c2e8cc31984098886312f91e5e18582d68f2b064414c8ca304d91e4e32f846112291e461e283c714fd1e3649a89188c930aac1a583be83170d040c5841281ff29a407d8aa101fd18e63248639030d1e2e0b5803f0a7e075a3c4c4fb1bc91e1e65a87230f4a29b23c0c4fb1bc11dee2818eab0e5e194c308860b0eef0d4c3b9c60f06f61d823afc5a9045e0fca30bc0d105ca) (ReplayFast.packedGroup 6 0x21d23d2c8cb10ea29ca296ca3d0a591e2e17f832912191afe11186be8b1f210434b858e8f0f0624420877b8d2e205a3b9c0b30ecf38cc71a84f71c2a181a3b1c26311360204155447781b211da3b0c45f14fd1d5e17280d105a11ba63d185f08ceb29a433a86ff08911ad64598939121911de0f884768d67341c1518d088d37222444583368c8b16a445f462193be1ba230ec6210c3a341c6848cff19e62b84678464391162732094c22f05b5049e09481268ba3058c2e846418c82191214ac2950c8909a614a864283eb07d413441eb83d6330a0c6c18d198919163f186448d2b1f8c74d45e5870638bc724427184f21be40c882990bc909be13786f904e23702333c26f1b7919861378dba87070e0c3f242919c9a0a42130c0e104c1156e2ad8a6e8ca71a6c53542ff8d6a29aa17dc2fb14da0bfc41c8a688c5f1acc5354625942a198230fc7bd0ed2207c346460d90ce1a522f8c0dd11a1161e23c8485084a29aa2bcc8a710a5095606e82548ae30bdc3c545238bee199a26ac7b90ce2198a0bdc19902f5050e06f8142891f22d429143e38a2e212211cc23901c20f8c24e44898f6e1ccc3b18536819f2294067447b8f0e32da236c6130be111ae0ca8841062d0cae337868506551096490869912251046445888902610fc629e853914fd0f3e2658e8e874b392c14842e992c625742ca42b5836200be02b802e8563150c0aa427b85ce0b7453f426181c604ba12ac0d9113e21bc468424f8f220e7a125c5f70b31053e493814e8387289429841a9845e0b94130419f828604c20a9c4a9095604ba0a2c219042629fa0a1c0db01ae1ec43ab406d8c82190a012c02514da05ac036405b80b629ba08dc92112250406534808d020102fe44588890c2902ee71980b38fca391c1c14065996a086465b402595f2232c247890f1112067c01280bb00da092c12a888d02c615e42b885eb05d20b9416e82b5056229a403281f114de0ab453980570cde00bc2ec856a80cb29a4465890f122612140e1888d02c602fc032824f0ad217640598327099a13541cd8a6b1272105c15683a5005d02ce534824f00321e4435c80b308d611b40a28142817f29a4242888d02d6058c0b680bf14de29ac49f8931055a101402b83bd005e1e442ec81a902a615a429a811b0dd5093e3838a6a833f009405d806d15f2232c2478913090a070c487888d02c617ac16e83f1055a10941e383bd00ae29ba038c27b14e100962b8858700e2161c2b8806b004901c6037807304c101ae035807104c1018e53482fd161a1122012c02500c602346ff85f51d822be471f8e29119637bc24781c31b86243c27d8daf091210b42c38ccb19ba186c036816b191a183466b8ce90c42063c5f7814b1806093c2f8819f19aa339468084c30c46189c31683850af2244c242888b111229a41e78d29098a09bc6dd8dcf1bca37e470686350c823bfc2c48eed14d624e470a84171c420d5471b8ea11c960a443f1864518321e542fc8d111a4a07d41348db71b9637846fb8e091c3a38cc72383830fca3a6c3bd8ea91d2a194c747865908121dca1e7c021003234743b482bd104a29ac20888410c2a205a012caf91196123c4878889111618945388dff004a347423d87690c2a040453588250ea1009657c88cb091e070c489890f0b0e15c413080670c4a178c678829d054a370c4468025079e119c54a8af91c7e38a427d8daf0b0e332c66e861b085a33c430f8489036e189c31688cb1bde0e14036860d19ae33a467f8d151a5213141378dbb1b9e37946fc8e0d0c6a190424285790b123bb42fa85eb1d821e4453f83a10a720e6c2728e8f0c8618bc49c8a6a804b2be4465848f0386370c48784fb1b5e161c6658cdd0c3610b4489862519e2187c24481b70c4e18b46f783850ae2098414e82a51c521214446806d02d632340c7816317de052c2bc8eff1c7e16247768025111a178c2f58791094a0ab2012cc03049e17d42f185eb0c1a17c40cf8ec10f221e9466b8cd50d7214e46748ce50ec233fc2618cfb09ca34a46888e8f098a349413781f51b7609a46e78db70f12372c6fc8de11c1a37dc31a8e090c82388c3218e371c960a443f18e990ef63a543f283831c8e38cc70e8e15055a101c01283bc8ea3210440b462f9c523bfc70a84171c420d5471b8ea10ecd0f3e57c88cb091e070c6e184fb1b5e161c6658cdd0c3610b430f8489036e189c3168def070a38a4489806d02d632340c78bef029615e477f8e3f0b123bb4601824f0bea17ac30685f1033e3b0466b8cd519d2339467f84c319f634a468884c51a4a09bc0fa8dbb04d2373c6db87891b9637e46f08e0d1bee18d470486411c4638dc72582910fc619143178e15079e128c30085fb0f2a3062317c93914d5123e2b88587091e1d44172862f14d1123e24780710c5e22041304761911a1e441cf475180da058c247862f14d2040406682ac8c5f2484539462580420064206809d017d18563e287c30261052e010801f026629a43cc8a6a80db10b42c38ccb19ba186c57c88cb1bde15e477f8e3f0b123bb42b884511c521d84646818f00da2fbc0a58cf10c3e226c3a88c2f118234742fa848905ca06dc7608c0314d6093c30685f1033e335c66a8ce919ca33fc2618cfb1a5234442628d2504de07d431282691b7a234c6e18dcf0c521e246d78df909f6)))) (q (q (ReplayFast.packedGroup 6 0x1f6416880c308ae1104537871703ca29b417183e108f207540b2815f04c20d3c2b38a3d0adb0aac478856d0b6a0ac43c84a3d873e2a641ce4a2f82a61c3a3d5c9dd0f560de4517899c947716a40b5853f02a613a22edc5db094528e6536819b14dd28ce4b1894b0dc314fc4e145038c9621b43708502945b258c4ae897e9457145428b8134944b054c3224a239c1638746ff876685eb0bd42a54a21929628824bcc23f12f11c7e50c871e944328544284a1f87c21184068845a904716a44114a1d944a287c54044d58d0613520dcc1b909f6181250dc95d146a214a50bc5a30b35284e30186048eaf08bc3ab4a0d88c20e5a504c86512f928162a98a6e940703a40738396832306442ee8e1509ee233a500c6c108c927fe002844c93fb058c2b149fb882221da433c63d0e020b02396c8670e592746145828513a1163e3e3858e93a31d844e849f9860a0b7416b45298f8a14a23d2c3e10f491086410893705c610824fbc883122b24f448a410b82160bf2393cdc31b5e13ec3934685924215aa294c6850a5127d6468827e8cc719bc34186628a3f0e2c286851e93e71c8409a842b9c5210ac71548039142200a3c0cdc31b72372c3c0478d913a1e32426ce291c561c84426840286cb19bc1b249f185f620944df42a39a0e0a8c68449c5882221a649c891887231a444cf839110d21d2c09f48b7910622da4b9c2c10bb2271417e430385be0c0c16b48819c52109c7154875935e26cc540471785be0c1416b46f98f660d922efcdff0321147e1a9837b0e2d0fb6307837a870716842d28a7e8533227449c842484f321d44b9851f070509c643a851f12e609c20c8c8750a3e25cc44082790df2064414c85df1c85094643a83ed04a11e564b9851f0f29140e1f68502893321d428f897311021262302c8750c09125628f8973092918c643a8630870b21d41c241718a3e05c20dcc51f12e606e22fec51f12e617f2249c51f12e6124a2eec87512e6147c44085dc8bdb147c2f645db8a3e25cc2ed47e78a3e25cc3f3426d8a3e25cc136425b8a3e096a07ac51f01e90f664b983d8892325cc28f84908c3725cc30d400b92e6002c66c8cee84eb21d44b9851f110209d21a9c3ed06a50dee1f6837a93df21d46fb49ed92e6335a4f3c97319a9276643a8df893a30e7c02480af08192726178820303a5256e4ad839e8f1b220c3c644f382d616a4279495b8e86256a127c761049d1b5e3f686d6938f2484352890e938b1d0c1cb416182c2158a4e1c16b0b5213a23c6c9210d4a1e32132c6a5102d07be4b988750a3e07bc30283d104c91dde1f686110eed27061d98cf0937f29b40b281d50102098a4ddc00714fd26e66898cdd0bf526ae4ef87691399269e49e8883122126864b9851f0bda0f643b8826c853f0a7c53f49979262209a4c9c6eb1416281a2ffc5ff03e92626536803f1311262e0ba84fc931329b40b089858a7e07324c0c8410f5e1a4a30cc2ab0d7108de240823687a30f446e143ed87da3bfc5208f0087db0fb453844c392e6335c30c42a79a02130a151c2a7054604d24bfc22f0c8925ee0d08a6e92f3058433d4973999608c466647ad94e233cc67f87ac92e30f844b7c5c5127724ec2c9496989e22b0c27649179c66245a4b3c4ab09520982442c86d1d5121fe43f88850261259630084a28bb317640218a6c92b7010c2b546af8b8a1aba4acc5a904c5253628f8a6b18321e6412d47eb8fd6147e28f8a6a91c3339c67d88e0929306142dc49478cc2373a4a2c08f04b9250e09789418146105249dcb010b3124de3db87b9026124d62508644853b0aac14e879092670d2424083be8a6f1db429b492f93362cac4ce492d88920bf4031804305f607323b0c45d0ec11ca621588f70e510f5e6eb83d71bb124ae0fa8d111a4916462c8858905a1249e3fa8560923b020409a491781663a5218cc2e30631241e11187d88bdf29b4171816b0baa1f7c0e9889b010210fc3f9813482fb17bc539415782fa055a1c1c88107060a6437c81910bbe39220fac88103e909c644082708947220425144c591021312311c8810c4506de44081b683df22040f741b9910206e2132c88104c922de34c88b69203172404e84188e531ca409a407993d6275203bc07900ee074a167c30b059d23fe1568596915b22ac5394557890a155c47888ac90b722cc42d48fd82fe13f247cc93902b123c620f8069082923b617186be8f1337443c448eb8d2e208440b48e982d2141427748e789ee385238acd15098613e438a48e58b5217041f0822f0b3d238e32f8461121e229c53947a7996a1e9c65b48e187663442424c5a702a90f367588eb3136e21220bbcdd71bb205dc1e64803942a200a413c81b104e2a0246ec005027d236e035810091b30a1c13148d785c6226a468c28b050a29fa466c1b5066522d645a8a069183060418e48b58f7e1f0409847b58e9a14da38fc7b50eb514662ad851913a519d65348675161a1aa238cc7190e3e0e22440cd3305f634c20c6c18d194632aa43acdef1bda22ac53948499d620f8c75941bb8d3e06ea389c349083e02b41de470d8e1a1c4c09f409384ba024c12f468b832a0b6c16982230d1520e63438524868f0d1c2b347e5840e080c53f45298cde14a23f1c9d5163e272a0c9c19302a6158a3decc8f08da29b465f8cc10e4632842f347b1830a) (q (ReplayFast.packedGroup 6 0xc2c54142d18ab6272c29f888d072d012e5348a850bee29b4537819b00b2156c53882e30fb22a0c1178a6b032a0b44329893914d61a1c51f804b0a561494348892f133e1d2c435844c950f1714500469f8d3e1a8c0984a8594de19f402c8a69053229aa541c2e3045e0b5a53ec5a90e21270e0a989c28c030f642fc451f8bfa0ecc300448d8c16123428f49c592421a644e24a798116054a432c88904a915be43588650add26ee44089bb096d15160e98a930a8927be6f189ee943f17dc50f41a394da0bac0d18988889329e468843dd889a0f74224444186aa11024bbc0db12ed29ee1f0893a94f313e46794a779296274a52fca5f0945120e7588eb30712145c28a848294eb00143864a678dce172a532c181133925e60cc897894c7079413b455f847617dc49d405f80be157a17ac0370735080e10182f494c31a547544a1f88f20dc450f4a5f8aa21802209c94b0826274a276c4ed1602139a52ecdaf1b8613ec50949ad935a1d4a085c10b0ad50f8e4db83e294b729bc6518723092528ae6478a6d14de328c3918a2a91cb17dc4724a599b96292a52bca490766344252ac49b12fd109e7148e2b084e10bc53f498594da00fc4c24a4d845e12bc2568a4c92d315044b44a5394da14fc3f745e19a52131217cc5e108be0be2279c49b087e13ca4acc16b12b1283601f8a0c94a332fc4f34a4f939e2cec4e54943837e250a02cc0590aaa29ba526c26105a125061f489408f6719c43d94a4b9bc227ba439c03f10e5291604682aa80b3016433e8a6e86ff08a42e2837e837b06f43484a2f87aa2342515c5e707b126fe1198235025d26e6033807310b125de34f87b092eb028c04247b38f661a0210fce291c5627cc2178427043d1fb61e1836c8f7b1f141b247ab94563aca39ec74b13521cf43c0c7ed0ac11ca61ec8ce68e4f02a4038471380e2027c206460f86ae2652209c97712ea104a2a8c3d90bf514367148e2b0e4215421bdc48d0a1a0dea302c5c5145d174e6dc8dca8aa323ec394451d9b9613a670e83699bc227bc70442678f0227ba04bc36b140d01665348a6d12420da453780590452171413386a50a3a271c489888d090a025c0b584c394da0b8c0cd81d4812f079404b42db86920f0c1de426780b217141148a6f06d229a44908a6d05c6066c18583170ca6293c5288913111a121404b816b03a9025e54f820503c208042e98283013a130a02cca6f06d229a45368a7100b2271c04b82db14da29a41b48059138e28cc49086a5122629c42ad826714d50b6e1718a6d0b5205ac44588890c2a19ac01b8a3b028e08d40c48a6d033607540f282db00a629ac12e884111d5130e15585510269025e5388a6906d201644e38a6f12421a9404b8912888b0a8c002872a812f29b4519888b1112185454f8485111a156c171819b045e0b343a08a6b10820d94133818911d605ac2d48a530a7e199427489bf0aee025a133c88b111218543528841127e24c41b281890822274c40b874d103a1eaa02cc22f14da29bc0cd82e314aa29bc1b48a69124229445298a6914da29bc1718a4f0b0e2a7c117819b111a01645368a6906d229bc5278a3314e23a847608409148a3bb43f587bd13ce29c4647818f031a27b46758cf119fe1c5468e8d29098a36bc33084c30c3a188c1378a6d0e4638fc70a8dc309f618b46e78de513b218c452583d919ce26e469281f50e4e27bc7078e210c7e19741d282950c96328c32c835304d6091c1bd860f0c163ae475486950166288c30286030946293202cc16b0b5219ac29f866503aa13a401b844503ca15dc0a983170e260164029813504ce106a52ac2d703ca05ac0ea4a5387ce0fa4536819b05c605ac33581d5006e07840c982ac94a316e45354a4f916e29aa526ccf114e2300c5348a6b183221243cc87e70c0213e466e4a4b8fd6323c65185e69493339c4dc47f194da0b8c3f8471790da3bb438b47ef8fde29b24dcccf1113233ec4dc4a479c123a5470e80ba88c7107c20d834908c5291651b869b142a281a133c07304cd290e69281f4947304d4155836c94430f646738cfa812f28ec2d484e70ff60d2404b81348ff7107c47887fa939300f41e4839a9093300c5348a6b18321e642fe476193b2383c3188e210c7e197403683a50c9621b438bcea91d72182c3bb45d385121034155855186920ef204bc089012e15421bfc96312ba0dfa1b4c3690bed017602d805c8adb088c2d6828b0ba9159e1a785668aaf16d42d18598849f0dc4127444191e20aaa17cc2f910910e76220839686d329bc38b8a69147229b453588b7145a08bc1718a9f0ab2152435283e108f224842ad83710fb20e742ab888911160dc45368a6b116e28b411782e3153e15641f084790ab618545108365082206243da874d13a605b44b685411392074c4ce899b088a0794520835705b60da41de84410ad9155e4e589d51232204c3b7854106ca11142e98189000217c41ab83bd0aae16d43b082db08820984424815f13921e421cec371045e0f8423c8a710b8a23b4185871308821b041ce84648ec30aec182876108b50e7601e83c907391f661178a6d05c616a40b5853f09d2074c25584a903ca108613082da81871c9c4f74091845e29b417189c30b5205ac3f8815309ce074c07080b505b6108422d80c30122175405b87608e2f28e453682e3045e) (ReplayFast.packedGroup 6 0x7d63f58613195629442f383d90d06337424981f5138217fa4ecc6b3072d26be1b989ae93a305a428284ea8b5b16b419348ed8d821dec476482b82d620aa497c8ab114e24ba4e4c16307e526ee52e860690d3227443449af836612842a985f50a6614ba4d2c22914e1268e18487b4933f0d2c27e497982d22912483c841120d25de358898092e7113403140f994d20bdc07c494f814624523bdc3c30ef523f61c28632849f278c12742af914e0aba14dc3c307920a6a43fc17302691b4607e87a7027d0c1618d892885430c14368429b85420a6a3bdc349077d09ce4a782728b8f171c11b45c98b920d5447e44e9904a1dea107c20f0269064e02883b882df02cc2748e3282bb05740b78192851f0a3c3c84815927a21fc0ac43c1826a0aac02883c0854b207c40a42a1854a0a8409a450b8a16153a119c173050505ee119817a92db060c435c77114a1021611a8084858b1a1c162886b147e237a4acc4111231029604d80a5077518e631c813092a316f453f4941826e01d2497c2290b8a165a0dec9a3134a06f2494c5bd046d245653885c302fe09da485c5c311f9240e5438a7091ff026c0528434912b339444a8a42830711b40c186048e93171447f46f78e921bda476c46511cb01441e4887888b711e422d420b8416084409a48999a22131207dc46701f521d64b189ca90e7267c58e899a84ab29c451f825490cf2294454818907fd218644d813486fb0df4538485d936e26d42454641874a190242dcde50c6121266018a6914d63064424879910af259427c852880872814021481d893617042cb45fd8a5217f427c89648f1329b41718788901f21cc53643818702159a3c4c16b03a51d86715842f1375048631686671b6e04843c4876085eb0dd417a41219b8613ec52c4117933a048408b813e8a3b36dc28e426b8e56000c151424784d6091a404c82104c91e362e282ad0b3d08fe490878c82af08fc0ab43a98d620ea2148ce3305211f9e1308332873b0c2c1ce47d988720a423d9c81d05f91eae3338dce8f2f38d4148478d8d322452139c8631059096612c82728ee717144a047319132290a386cc310e1a30ba38cc0f50bcd1be66f286468b270f842c946e983361e5a07cc03f08c203e209dcc31027630ba2d9c5b3142d1afe4ab87c30e621d1c29b46af8f5e23aa2c9c5c10b251a760cd8a828d1b18243b9468399ba33942fc8a568cdb388c71b452999ba124c4b289c101250a7649c86b112250a6e14e829b0f210aa634e8528853f341c68482a9053d188e34d885a8327005c00981928c1b036406f86e88b1f20942c745d181aa25da06ec0d901ba183224fc49f04561742137c62304dd06de0db826e8c4f188c3134353836e189a135c35304d509661a982588c632764318466393b2383a323c9d91c1907ae0f589ec831b06344f644c59a561312302ccc113cd173652085cd14e117c61148604846308c4346456f90ce29a22b5c8a7116d147e24d88e488ef035423b451981b217c2288c8a90f65128e255897885f3150c17c448f8cda1be221dc5410a310e363e189510e9a0e320e3c05b038d03060608a488873288c53944138a3e128a12ac74d04a90f7611a83cb811609721cbcc31185e29d4099434385ee29f218fc8751d650956538868710ad012e2d48594808729b451980430cfa29ba021c04b00b2010c3c68a68849f24a4430419d833623b205ac19d033204ba049c7e70945010e021867d14dd010e12a89af14de0164536855b0126012c2ad80431172016412780dd14d227145354093812602d212aca6900961a9453785590a9226bc2ad804b008627542a08a6d00b209544e5818914d629a42948a71045219bc17c83711392198c404809112e60f2c3ec87010dfe1a442b7892f029a060435782aa849f272c0c484d514d5024638c8a68808729a402586a5012226bc5378a6d00b2156c0218093016b14fc2d4816b09ce0be41b889c90a9215645388229016a27444ac807105e2115412785110a1e04d2049ca6d0a7e16a40b584e706e227245348a3f05c619ac2ec8037147608d442e85011136097409a82ab011e001428a8a3d125e267c4918a6b0e9621bc1ee4043808602445368a6f0a9215644d7839714e2156c481853f05f208a4209816b0b52023c12f80930516093a021c05914de26bc025876f0eda240c482841114d629a43378a9f14da123c3418809101e0bf4196870100860714323831f038e0d0a1cbca69009601642ad839712da274a1cbca690a522312048c091135d0b463d58eb0812329a402588210cf20dc4537805914da156c48589031112222c2b580430122062426a8a6a8123274c29f85f705a20e5c0cd8439087602440cd896d14e20b8c35f49af94d2016414c8a6a90bb05ac171874d0a02226c42e892e92db222c44486a50a52185420887b50e9a25b4497495b9106272a401c3ef1005241e3d7881691c309dc033827e90070b1c0a989788e33256c1cd44499a2217fa205ceb11d6626cc75983890e3226bc20540c18892238205ac0b50a7e0be41148371018216dc4e8824f05e225623ecca2f081915be16286910ade04fa24ac345100507d624a81f48d1f1a3c53447579272244a292c5a902a616521cec2e3120d012e5428a6d14de066c2fb875714da28cc025439788ae0e72025ca850bee29b4537819b0096))) (q (ReplayFast.packedGroup 6 0x34453482c90c5e24841bb8453061e165438788a70f8e17342e08919127e24c4516875b1422282c540810b030205840df410b93ca044408b899d0216049440689d6850f19a43c4415794e21ff4363411393fe04d2021c2cd058e034453482c30c5e0adc490815701a229a416682c711ea248416482c30c5e0adc15784250b72161c4458889008629a416182cd055e1094490862f056e201c36e85130fee023c2d487108087044c021882105fa24dc40b86d50b9623120abca711082044c07b85a902d6191412e8877114e014c44587bd129214fc3f881490acd03de534892110421a3c483851101ee1db44a440438a7e1bbc2d4816b0fe20a2414387df0f1a04d40ab833f00861dea163c2cd058603445348a6d0dce16a453682cd0c5e0b0c06882c713c2276c534885314de28cc2d482cd0586038c3c64853822624844978845107a2044489890f117e24c44de836b13251b9e538858f0c8917c61f085f082271da4534882504ca19140898876858f16a45368a6f058e26bc16682c301a21da453482bb0c8a163c53883590b8a22ac516858713a6156c47642c794de0b3416180d114da29a42d482c7146629c42c788be858f23d40718a6d05860b340688a69058e16542c7878d14e118662c388ec869f00f444941bf81c606fc2598260854b0d3c21a41138f9e1f3420840d1859a0b0c06888ab114e012a074ca0b0225034606882cd05861912068c0e90c5e034429f8a6d0ed214cc53588f50a82032c06682c905860adc4ae89e70876190c2838a6f11120d142b388e50292057409886e7001225743b489231236247c1528a290c320daa152ca070b620a92373c913090a1dec09a801714ce1a4a30cc8270b3f20f40e042a582c61862074ca6b059a0b2415b82c3019a032c2d4859f0b52034453582cd05920adc16180cd019618bc455894f0ed20ab445f814902c6186449180e911c6244c12e82a508221eec2e586e70381167e2ca859f0b9a214c31780e90ace17144c48a711302212a429c96b114e2574429496b92d6058c2b3496b930a186412e812f067a280a30cc62f0ac618644c0896a8c33005c30c496b94e219ec537461984c6097403d80e70c31253e0d1856691eb220c52241879116061a466cca314de29a4601879913411e062ad89eb10f11af64a78a70861306040bc812f028e1af4098830906410e8e4b58908802f058c00b89bf0b52226a089c113074623d409f456782a604bc15684b3867a159a088c5ab022212ca0e5ca6d05c6072a39cc223050107f639c8780806b033401a88cc83f729bc0fd8a9f03f927c611483f293cf1da409148d393ce07c4469888b0245279e4af888913a9234e0f883e513a522f64698dc31b5e251a295ca6b0d0e24e442086b10a55185e11786168ea31f1c3a848bb917622f419481f10c8527462f5892891df1da40ad82cf14dd0bbe0ad876914de0c2c16c415585de05520a7c8ef029d14de0c08536938b08040b381d6930f261c75046498c9204d2199c7dd066526964ae89eb139525ce172822d05b1254625085f512fd04a617181289207269448140b1814e02c427345b58b6a25422a2ca6d02ce08042a2466f94d224843378972934723a457389d08df70ecc37d8a708ddf16a411785d487031bbc1c041eb83d632d40c6818f191e32345698cb6838b17640e247138e2629c243fc87f14dd242644e89c48f0f1f1c3c3473784521cda37ec0db0df9233600889e69147035c4d14491904227c2136c26d09210c3e1878a6887b30f6453741cd904a07322e4c5550b910576007815c8d5f210435748719142286a2aec55b0ab90ce61b783388f670fa412280cb010d0e1e45e887080670e1c019424f906e093a154c8a30551135645184d4860708ec1814689803a006410744598046007c1074381919a256a004c93f13d20022187c7030f65025e18780968397072c53643778702242453a8a8b14d6114c22c837704c20524344887108210e065388a8b07020cf41308a3314dd0e062298a6f14660e041304377869e0dda545c0e101c6054a544c9e5150111062208355077d2a1e2ad89d2950b0aac541491d83f600b448e4a7594ea09840a480d114d229cc337841095070ef454f83be94eb114c53a80e301c2054a53ac33d0701296641b853085ab0bec41282d494af014418a4747851a097a37ec7470df929260288057026a0574097487f83f207ec028887e80d301cc0348282835f2574520402d83f600b40d74a458d6224f40ac41238246273a19cc3510671157e1f0855e948327ac44187e2886b121421a8a9f077928ce11181ad02c619ea438c7cb0d011a0e32f839e88330d5c4388418868f0cec1a34323826a0cfc19140c181821a0a248c491148528be71a80b2944705cc0fd8081050108ce143823281230f4c0484a17914e10920beca73114e05f2178c2f104c5266657783b682472cfc4e6411f823e048c4cc4a05833629ba4a4c411129127b6097832513cf1f74017496d8c2629bc6518cab12d9278e67287ad1a021c5217eca690cf2248417e47578d321d5a248c7eb0c2632ac5288ce7092203040fa4203840629b23bbc60b0eed27064ef89cc922f213448b47618ec238a2049ccf301250c7e18f8eb08a8b15145364217811620aa107ccb5196e29bc10b820e839b29b417d816b03990f66102805103f1) (q (ReplayFast.packedGroup 6 0x596446837110ed01f6536816500fa098a1b3c6db06cd0f8e2ac8928879f29c404e806704f907ce0f98a6e8103020453643b994de288c538417b895e05ea1c7c511124225221b1c6290c560f446e7435d8fd6179a030ca6d05f201821a5c89d1161029e04d80a7083d0cd66558a508653222c23b42c78042008c163430f84761ba2182c5e906090c2651a88a1140d0b6e3428a688193032446885ac859b33fc68a4073889e2702033c06700e6106a164c4790ef50b1e23c81cc858733741d985da857719e436740bf935602fc04c42b794e6197c453891280ef01f403b82808093328c5378a6d191e0122157c8a702350a260ac89211116061448942778b1629c2132c8ad084a29ca0dec9df066904ae095870903790826453820884a3120453f42099242244a100c55b0aa60d8a0ffca2912a6277c3b4850706d6209c41e881683eb20642cf41f382e608040fd41d591520d920e9c051040a07fa040c03d040a152a03ec07d0102074a0c9c8250ed209920bbc1790d75050610487a114d9049e155855503261922090c2ab06960eea08ac023003e29b40b286690985043e261820514d904360c482888183156c1df407b93ba20a44928a0f0a61010e6e181770c5900a60218029095212ac130843714d229ac14c8a7280c31f940ea40498e4607d2015ceb1079a12e444d40298092204c70a8043059a0b0c31782b70052051c065806101c2014c5358c1900561f34128402b8fd6184c0c6800b14d225b4675861d1c7e258c776893b09422c0424d85c51d820a241108ea114e233c46e187af0f8633fc66e825d08221c5467284cb02d612e41ff8123122233ec7478a6d1d6223344f489e5126203044f08daf0bf6131427a84fb0c4e17fc09040298086012425484ab04c210dc5348a6b12c6204c250828903e6054c01380290056126c580807b059a0b0c15d862f056e04343e181150f6e29c42e2835f14e6232c4908587084a0b6c498846507920ee41de855b08760d5c4e989950fe20e6c4cd89db13c2131c093825d011e0c3a086c043009212a42558261086e29a453589631026128414481f302a6009c014814100562c0403d880b059a0b0c15d862f055e22242088615021e043453885c506be29cc49085870fee0b6c383846507920ee41de8075080a09dc0f08a6e855f1ec4539425194d2051c4fd8a7283e718bc3e687cf13f629ca03dca6b05760b0c02481f30092008c00f881300860b2415d84a9095610dc5348a6f0cd207ec03d817304a21bba0f9ca6d03e61f1c3608a6e83e70aec16180430092008c00f8963059a0b2431782b70952128458084ab086e29a415787a50fc61664537855b0b8a07cc5388a490f5e014c3ff42af9112222c49b861514e205a446c428993d6256a128c6af14e107361b88a8480930124071804301c2054a08bc91d050101260248a6a81ef220c4d2404994e6010c02484a9095610dc5348b0112c60b3416182bb056e23d407b83750052045c25f8a530ed210ec2748a6f11ca21e442083c31205045e47a84fb1b86010c02484a9095610dc53489211b5e1b2c309818d001630644b68ceb0c3a126c75084a11d822c047768e3f1c2a258c16682c9058618bc15b8141004e073435488cd19ce0a9c3f8876909d215bc420838914e233cc2e28cfb1bfe24ec46a88cb1112109423781310dba1bdc28987f7080633740478251079e097207bca690c5e04bc15680530b321714538884101ee09740b58a6d01331da427440498086258c16482c3057618bc15b85a9051229a41fb888d11062224445804901320f2408b89630a3614fc2a08a6d06c6156c4728a6e822f1f7c3b4882509d229bc02888e5071e156c290836313be27844ed8117068229cc0be88a712420974212808f055d045e1e48019022e0e6c27386ff0756011c1f183ea81330aec161804314d2258c16680990a3612d425e853f0a7a14e42a08a6d06c6163c2ad8a6f14e21b042e382c714e200841a4877b147211d419442c788ca171204cc62f05760b0c16480430b5229a402482b7058e074c3f880991042124444d876306121a0c09a834914de10d41ae88a714e502665348a6f01321e1c0a3815287ef0a24534862f10ee29ca1f5ca6503f50ca61fb83f911a209f2184c341067e05f443042c794d2163c537809994d202644908a72813329c404c88a714e502662e28913140212141a483c3150501264b1816d097e131c0b58a6d0b1e1da441284e914e229bc04c804907921d0c08b839b0dba011c1ae81fb0a6e0ca204cc099114e29ca04cc5c514020d241e1839f086a1d0c1ae402b813200ac09742af8dba018a144c0cd0086032c0a941bf94da05ac4c241a386120afa021ca6b0086223431781bf06e20dcc1b7895d0012068c3b483eb14de0a2402181bf111a0dc4317887714e50a26534843714e628cc0ac88a714e224c43e3875b0ea2282c41341a3837e010c446862f06e20a240d18a6910ee29ca144c1bf00862234317837106de10dc534887714e506fe16182cd0c89010e0218a7282c31bac1b141258a66154c2974117873e1d0c088c39b0bb20f4c2b4410b94de081452b40d187ca1ed2021ca6b059a034402180e101c617c2068c0d114d2042c4108a71059a0b0c31786450ea21dbc3b687a30e3d042e16182b70b520b1c0b5825d011e29c44208043059a) (ReplayFast.packedGroup 6 0x1ac453988a712ba1eec50c87e11462041c2e2888d0b72128c0fc81a103ea06664e589e505e500ce5398a6b0ad606bc53686ed14d623d4534871f07c2171401f8461006611e429f86b9141a14dc1d683a7067a23c41e089430332151238fca6b06e223d2388c4a305591bb6538810714e51b962d488e88db7229c179891283eb1eec0fa428d9a120a3468346d98032006c1eb42f394321f8451482f28d9f36bc081469390d611b221cc8dd041d02ce21c80b28a070e9477685028ce3078453142b38ce2172c1598726876b12144cc83b48cdf11641cb4655830a22da323ca6d191a03f43c34613900624ea25ec4bd1c11105665586ba87630acc0c08738834b33cc0d28a70875f17fc3b8872883ef0dc41e4871081e703cc24486a50512248433c86930f7229ac4a486db03ed00462518567002200da120c18f0016184c30e8e150cde189c31683850c6601b432587771d723aa443683a51c6e388437c894704821c6460c42418e52198a0fcc325001a004c1568a6f111a29c412080a306e201c448689b9090a105404f83af076207e2244c7b70eda2022221ccfb0f5903ce40880f28577292c33041c78e521cc2081cdb7020507164f58442837705244f641a58e521ed2098c7290c01041e453871e8207192432340f3832a03cc53681070206222453586d910821b9409881bb14e504c61f28131029212240c086a50c3e0afc35288210ace00d417e8a72820f29cc352892114d621043768a7102b224644538736820b27ac45c40f3904229cc33c82df0d4a24840828a6b0db2210437686e50576144c53881bb01e6041c44688830822071c0a48029056a19540d283e5038a1224291c4930acd041e49086a50a462442082c107020a0aea16fc03f0bb20faa040c2df01011a860148d1c83ef1a84412863b0d9d035e06b80d903ed1f864538a068f9b29c467983b314bd1f2e27d86f88f7b0ecc44a47b599f61eb61d9892a8f47337437e451b8a3602ca31fcdb91b86099c6e58e090cc2388c31f82691c6e38e427bc4f71c2a38720a5c14b041d111e4468485088e243221ec88d0cbe10f448747a1840a014403a462b9b6e18aa15dc821057504962508124882f105c57b841c8f2b29c415582970f21129e6dc84a68a37146c539478d94d624e43588841107114b64f4852c8873385421c471188c21c423c3c7190aa1191e37c864707a30f446e54767806a04ba29bc3c30a6d1d8e53789ae8b771e441cd4297813a16ec14b827c8e870f0c19f839a8e6f17142af4715878a11d41df4605924611842dc40d191160344208444388861f8a236c46d0c0a328c1ae45bf8ed219f453745b78b6e16fc3c84691827e1a44504471180761ae2384c965041e154237ec601125618a4373c3b30b2d1b2e2998c188d8f29ac60c87990bd91aee528877101911aa62a887710bf50e760cd839c85930dc416445538ab6154c4e946858cd2108c21487e48d07104c50941f78fc220940fb466f8c061eb2333c2ad095d165e678855089df26a43ce892689d70cfc3f643fd89de2b9c27543f587ea0ff42cb466394e233cc1d98cfb1131186e2d4892e819303243028ca30e31131e2ff8729098e32321fbc61b07ed05c629981708c8f379c32346619bce198a318cde70c6119366f2866286c7199c1b146498cce3742317c66106c518ae3308dd0898b344c26246299a26290a30accff1a2d07ae0f58ce88c2707ac675418d831a33a2301c18d19d5002e0c6800a8bf31e542fc45fb8f2a17ea2ffc79519cd11b63f5846c81eb1fac30940c981ea11b2062c0c5019104961b981248acf0c942b345e98d5619ba249c2450925108612284208bcf229c38f45db93d629da182c559060912ce1b784b2856f118415b426587c209922e3c95d10a100d61ba80348b5b037c37e459f89361cda2c5c7c911450d96457836489230044248417793c2249452c4017844a05da007c00f002d09ce44f827282bb06b40ae4145996a051465b4569927221f448c4535830a0ea20fcc66903f10fde30e83f7036d0b3644382cc8a6703d430942cd8c9a11da10fca7119e60ecc16641838a6a087c5358c1901ea060c0c7818d19d614cc31387ad13c633741538ce712ee28aa2a5ca7119e213e41664537867e0f4a29ac21f031e063468e83530a66060c07a8c188a67002c675861c843f14cc647821f0c260634005896d19d6187431389e30f5a33744bb8a6a8a67087c309818d001634741a9861d12da33aa10fc0f5183108763e689fa8437087c10d821d084d07a623c845d11da15240f489f4865f0b8c197449383021d345378a7106160afa049c493012514be25588228127215c0494521802a00344df82168a0f276c283408381060fca28dc6090ecd13a61e7813486f320bc2c1412b82560de2020c041007e14d2263c72314dd092e1f0824a897b292c4f783d10c050c6e1e183c912050c0618d83e2856311a418082b089732594222c6890f4e1112257c5a9103900de097803713d9108600a80130bee108207cca69011603e2248c015067a28ea1b2c7cb06c91196014845a883f0dcc0d98124880b00a4202428d8ffa0a34538441b9c5223cc715419794da277c0cb44058bee06721ffcdc309f618b21fcc33f026901e6441807887ef278c2f043eb94d21a9416d42cf88f223b2086c7dd059d035606c80d50219))))) (q (q (q (ReplayFast.packedGroup 6 0x17844a38dff0df104b627d8daf030618b46ff8384800f3ac4759838909060c7c4d98051079200ec003883f025a25041d0430d8de629ac1ef84030a1a1d8425b830d00a20f2401d82150f3a0e9c09c8074875f252c39f8a2713be1884431897d0fc622944c18580875b24e441c4399845e09541d680cd07310eb612a879a858b1cfc4ef8690848724e444e82c4838b29c40a18a7314d6090c2fb85110389090e1218255001a0e620e2c1c5102a1ab41f243a7907e160a1ccc79b019628921c1c95f0eb108de2ac823686ff211c49f852c86fb306401a892a864703fc0808804848b30640334237862608da0a8c42702a212da121c2450486080a18ec53318310b1e163846c85273b0430541f9852607e2106c20d0a150c460a1841103e20bca147cdaf02060a3a17ec1b3036a048a15fc83f108e2a0206dc4b101b5052e2a8814b0d51036e06d82be85e71d6431c42eb89be0f4a0e1c91f1066070a158c7ab1b6e06646e5806d1496192c0be82b0856b104431041719d1e05c214bcdff06d1095633e8a73002229ac49c86b1143e0564444888b126e1354208825506160f940a489770c3e003414b8566851f030c15a412d825a1c2c188417182e21cbc30580c7051e091a163c77106690ad670482b4857f031c12c42b5822e3874036811d05690ae670e84fb06d1019e064877100cd0ade37882b58c960e9438b42b38c661bc40368502856303cc1d282590dc6031a147c38b050319440dd835b1d4109f674a817084f3177471a8278848338cc2f2421989323ada108c6571d6d07ee34a864e83d31a5475541bb90da193a0b8c86d1d5504767118e38822f388431b40fb9c4238e2005c00b0c3903ce776865881b73bb430840c79dda0fb2062c45f06e207a205cc0c70189027e49e83b480831cec0204035812a17e2006c00d0069025e06d858a812b11b42ff406f8cd215c2033c17114a101361c28634802300443b1404781ea32ac34985ed075e110a020c74b09dd005635e812e8023025c037801113be279c44487691296190c49b888d0052207c39f8041056a00544bb8a6a802b29c4185823b052e054c51985668023025c03781bb14e200441f383e90ece00d40a98a32802300540378097037629c411d830b103e0044444888b126e011c0a383e5052d011e444888b126e29c42e2823b12760b2c539803502a6159c2ce81490cf616c4208816d0565004600a809700de06ec5388a6b023a370c3588e8f0ed23b045398dff038203cc008855b06fe272a008ca710b8a08ec033893b05960ae42f185eb061600a41dc8011014609f442c809f017221fc09a8047042a084402680fb14fd0046538830b0b8a08ec49d82cb0772019c60c8ca30a6632ac35d85e30bd6287c71f84fb1b5e00a477680350022054c2b38c8d0b3a05e433d85a1005a0a0408b81fb09a20b4423189f3084602542e48a7f1d42086465b824081e7287c0798921138e174423b88a512920f9449b8149063a124c101c0350acd06ee4bb8a6a812f0054037820314e217142af802914d608ec1858a690d4a1da440f82b10a82025c4468889111626f449b8809052e29cc17e89210d1e0a3c36e85d9067a06ec1444097802a29c42e2855f14d601bc5398a690d4a207c04b82fd02b21b7424442b1802a01bc1018a710b8a157c0148a6b14d21a943b4881f13ce2234444888b126e202453982fd12421a3c36986dd0bb2172c14482b507ca0524291831c852f051c15f88c108210a3e53486a512421a3c2ec831b0735080e53487690d5e29aa0fcc28f055507d60618a46834703f43d3843880df01bc539417d9c2a05f2037ca6d0336068c00a823b00521714008853f01460fa424e88591276023c03785eb0bc60ae4342880f0d8a29a441082de813b10fc2e44067813a019c03841c1890a11e40ac41a38cfa29ac5398a7114d21abc3b788410912208435887af0a220bf40c28921118a06241f2870112321cb436b81a18daa0df20bec65d02fa38820ccce150c6e38846ff810282fb19341e8866082ef3a842aa83550b82126c21f898a823b17142af88f514e5035e3b489e10245025e53486791242035c3d840778b521b94191401580ee0054536876912ba141c50f8a7312ba1eec50c87e1146229a43b4881f0d4a202445382fd02ee29ac41e8705012d041e15f856680ef00545368a6b14e61da43dd881f038221140fa86b11432257428385790db60bcc514893106d61bac29840158dda0054202403385561e8409a402f86920b1a00ac6ed006629ac53981070f76171445386b1005e0abc0be892102ca066c4e3858706160474445822f002a29cc453802f045e05f41a086ed006629ac358830b0b0e059408385c50ed20164476401591d61b7428982eb002900be0cd895d14e61bb453586b1005e12141178a69056e120423a81a1007e1eec50c87e11462041c2e2807714d21da433e407786160bac0fa86db02a2141c29f807704060e6436183830f2a027415880710b1226e2017c19b03f229a40d080330dda29ac53987bb020e17140178a690ed219f2017c2eb03ea0664444888b045e005601f853f0a6e0a5c0148011005e00540d142978a7e07cc01f871d0d8a080c04e83cf11c20a5c33881df0b1215d443c83e305620f144644199914e28644ae87e1146206642dc41f986161bb20d0c6ed14d6) (ReplayFast.packedGroup 6 0x29ac5378089001229a453687690b1e29c41858697104a08c44ae8a73135e21dc50b8507111a222c444848512620d142e288ed0326156c100883d02c227841b582ea811329bc049830b045e25742d485c5060203241b8833308f20d6425484ab0fce09843ee81d108b608e4051824d018a02241198283146e0aac0c081e707a1032604985c514de0c2c1d98a6914d61a6427d8dc301ea33740c68c8d08da278c1e08daf0c4e18b468e85e1128e216c1e28ec1045e339453685a91d423a3c71f80c914e6229c49088770b0e19d40b28a17127e24c418f811f19e60c6c67d8a8312560d240618db7033228040be806d0d120e9432588851d72123475a8ea51d2a02cc52e87cd19460d7208fc88914d2248434c895d146e0d9434d81f10fc203442838a11141605b43a982bf15020b04031877f011e1d1c1bc40c9853229ca049ca6914d61a641178a6f14da16a41dc8a731242024c380863d0ade0b0417d816303a203840718566812713ec6e18c0301ea33740c68c8d08da278c1e08daf0c4e18b468e85e1128e216c5378a6b14da088470a895d077237fc37c811714e229a4539836512421a6433a88a706e233946788cfb06fe0f14760822f0b521e647508e8f0712047c6ff8a6d14d2248453586990cea0dc470a8cf114e213ec6e18c0301ea33740c68c8d08da278c1e08daf0c4e18b468e85e1128e216c760879914de3a3c58f876503e2234c65184110e5a30642ad86d101921cac472809303de030c6db863f1c1618240be83ae823f141c1208a7114d20d9449086990cea0dfc51b895d120a1a6c20887e10b5a03443a68a11141604fc0b68753023e018c0a7808f057e2a0412f87f90b5509063f18919090e156c49888e509ea143449586f1018609a4704864b1c3a0a444428eb9091a3ad47528e950482181c52e89650bf630621dcca6f14d629b4538837f146e29a434c822f078a25742d48a73124221dc1b28a1711121a6c4fd893103e21f841a5c0970e9a141c5088a0b02da0afc3a98a810b56018c3fc885e844329c45348699045e257449c822114e62484195867506961f241bb85ad03a20bec2b783b8844322cc110875689130dc453884778b8a0b3a015ca690d32248433a802a8887385415882b3062224aa21cc92b085a337437e892b07df1bec0d143338b1a28cc1f383ef04c20cca178c28505e1055e40581568227226c534807d0fbe044c49643b580a62892160c2c1076a018a207ce1d0db20da213ccdff04f1101e01e82e30cd510160cd82e302d614fc1a783e2878b17d41e240c9819233946018a6919f624ac314828d04a90fe620784070b310fb609a87f3055604d40508a8287c70b8c0b585a9045e054c51d889b07ab0fe40b4850107f90f463c0860f15050f16250841e82e336bc747819900da38546e18daf128e3a847478db701860a3c0be8e091d623acc1d28e1d136e145c48b8170863f29a41c4856f105e20dc18f43c1831a002a06dcdc31d423a3c6018a691b5e297430382411d2a3a9439780db1d6a08447588eb310ba09c21dcc243027d0ed617d8944875f3a846ff8a731d1e120c286864b0522221475c848d1d6a3a9474a82410c0e13ec50943a7848611321ccc2e70f210cae1958908870710f41ca402b871200ac17d856e83df300c5348a6b183207ba1b6cc030d8e29a2188c31114e50c7666e872108561c24188c28d0d662132186c8990dce1312175ca0b0fc109de3f7822d0bdd07be3cc81ee83d33a5c0f44255891617ea122c3d506d908364a989c083eb15f42bb81d0800f001c33e41c78f66159a0bac1750a0a13f20aac5a502a9071627282ea835b27ac49e87e302b225841c1400784aa001c00681ad019607142b341ad801a08ec18581ac838b054c51941ad8b9e06b415689750acd001e5398a710bce2544003412d8a12153a003ca71028629cc12a831d14d6347476081c51b860e642fb85eb0bc638fc288837f08220ebc7478daf09f6001c0c180eb01da000c3d383110c5a1c3406c88a512be0e3c4a487e3180a247c2ad89e5048a328c30183a70a9617844a3885b041a18d403683b51d1e1bc41d281711d2a02ec70e8dff183238242f681c70185001e1cc85f714e2050c5398a6b0a2210441bf80071d4204b406c88a512be1cb44a487e30dae246c48f89e5130e26444c7898d0b02230c463857f057e2a0413b813f0f3a07f2096c1c5000e3a8460c82551bfe0d542aa8a73073217dc5388a6b0a22050c20883af1d1e0dfc71f85e30bd6370c760831d1a3a1d640f8819f02b2048c49c8931013e27844ed8e1500b604b41868ca30c66061c20a806d0f1e1e0c1d38c8d196e1bc41ae83a50e5205c439881f4841b27cc3b08539078e0832003c4fb04aa29cc1cc85f714e229ac288814308220ebc747837f1c7e178c2f581c51b863b0418e8d1d07720364452895f12921f8c48d891f1b5e27940038183061a328c31682c70c06152c2f0894710b60e9c31a806d0c9603cc12380c70c163ae444283a5076a1bc21dcc25514e60e642fb8a7114d614440a18411075e3a3c1bf8e3f0bc617ac0e28dc31d820c7468e875903e205640918939126227844ed8e15061a001c096863300da192c0798247018e182c75c8885074a1bc465183a7082a30621dace1512721a1c51f882d10de230c46f43a79b5e13ec6e186030a96)) (q (ReplayFast.packedGroup 6 0x226c53e82770226014c027813500aa258c0fa82d9067e02c44f5830b09da1064538851510e5044e0b585a911360f5437040c3845e044a050c9650142001406141138056044408989eb0b5217dc4a883e105d2220c3f14113805629a4539888312420cc453540c9889a26c40644111805629a4535856b14e503a6130810c81b729a434b88250add03264d6844c818b058c1158562812f1d9404b40a199ba29c467983b30141030e6468c0314d2191c12a40a182962592015ca6f14d200ac0508a6b045e127c2d4855506aa199c40e8057013e0992050c0a10056147a05bc3550b0e0efa059ca7102fe0c2c2e188e0814329cc537802b0aaa29a44538921093e02841aa858714d6285c2dc809f111a015c2d4849b0b820ab44d1844081470b741cc40a194e629a414c8a6a813313fc29c86f481270d441b783ba8123048409a4089887e267c09a407183360dc402b80e30e8100c666e8c8d08da3394536803504b610e2015c03114e600ac29f816b0b5229ac537822f05c6066c3778a53022a043c2618a7d1136101409a8207011e0154029804f067e02c437084e7016e028403882f90842073423882a080e329a40e585d903360b8c11782990d32248416d8859022617342bb85c503ea1a2c0ab403194e600ac29f8a6f02d616a45358a69078a08bc171819b0dde29f444d834f011e00c434b8825005201c42fb837105f204a4189829b01220cfc33482df03ad01c653488250a7e024c1f582df14e21e3c20689e7111a1d0a018ca6f005600c40b5853f05c6066c1a7822f14fa1bbc2d486e90ada0c2c178840d0bc617ac3c88319067e0bd40298404806329c40b5853f05c6066c1a785a9045e226c1e28daf1bfe29cc24884fb14d63a846e180710bee0dc423c832f00620fb2038c22f05c629f40478a6900e21a64490850d0e02018a038c5a9045e05ac171889b05a23a3c71f8a690532385460180f519ba0f0468e83530c5a0e14319806d0c96248453e808f0d32018c3828ec10f3229bc0c6808906fe29a434c8877023e01c2044c0f3048e031c3058eb9110a0e9437886f9128e17844f18067183100c60ae8260805700c45348a6b14da29bc53989af1d8200ac60180f519ba0634646846d13c6339427d87991b860f042fb82bd1c7e0a640498a7119e6198c6d783b319f609bc1ff894710b602246ff8171089217ec60c408994d226bc0498a710b8a0c6c4908697104a1da4118856f12ba21dc50b81650012229c4458889090a24c41a288ed032611bc2ad843b107a1b744fd811102c21bdc1a080e8806329cc0158c0301ea33740c68c8d08da278c27d8a6914d61e646e18a6f1a3a0f142fb83f70bc23b0471f82990c5a36bc4a3885b00620ecc0448dff02e224ac01a8c18811329cc5348a6b005617dc14c80310b8a29bc18583b309f6370c60180f519ba0634646846d1a3a0fdc31689e30bc229b41e286991b5e251c42d89210cea38fc760822f19ca16a47508e8f0b1221dc50b8485127e24c408f831f19e60f3c67d81a31256030c0cc8db700da05f432583a5110a3ae4305838b048e0dec75a8ea51d2a02cc52e87cd129900c627d8dc301ea33740c68c8d08da34741fb862d13c617845348a6d14de00ac2fb83c514e629ac34c8daf128e216c49086750532385471f8ec1045e33942d48ea11d1e33c467d8dff0df2045c036807102e224ac188842d006101c6538837f14d2248434c895d10ee285c1b288a7146e222434d893113f607c41a5875a80630f3415b402b94d229ac34c807114de03d466e818d191a11b44f18ce514da16a427d8ea11b863a3c1e080890ed2209411888bf126a12ac7608daf0c4e18b4539802b0ade02641d9897106be38fc14c809311961e941568dff1c2a33cc33188bd111a0e1467d828f0df224ac15986a10062143204cca6914d61a645368089104a3a3c5378cdd191a11b467280f5031a278c03884fb1b860f043b48231126a36bc313862d14e615bc2d488bf00563b044b18ea114e233c44208cfb0132328c3e287c306ba24242088e150fc61e942ad8557127616f40498371005e1194472845d08be37fc151850d070a226431989470df21bc4134864b01e6091c063860b1d7222141488e1d1c12030c22481450aa100c60d88030812729a442080990f861f1449086990512252431d8367065102265348a6b00e229bc60180f519ba0634646846d13c629b42d484fb0f323a846e18e8f1a3a0f14117897f07ee1784760862d14e600ac04483b312e238fc14c8dff1b5e0e14158837c811329ac2d4807112fe08bc5368a73005613ec6e18c0301ea33740c68c8d08da34741fb862d095612a44f185e114d21a645378ce50f323a847478a7119e233ec044837107c211e4017824b04c2155c2de8dff03a2116c1c282fb05ce0b7422e856f0b6a1e440328549150623941fc82a30a1a38544958c1919461eac36785fd03721bc4133863f1c161f64304864b110a036a044ccdd191a11b46728cfb14d616a4038897f045e29b4539802b09f6370c07a818d1a3a0fdc3168a6f078a3b044f185e114d23a847478e3f053236bc4a3885b088637fc37c4071811229bc5348a6d14d61da42c78a7106161a5c412823112ba024c4d7837114e20f8401784890b8a0c04481855b0a921f8c1bb845b08ba117c06288d1006201c405185f08127) (q (ReplayFast.packedGroup 6 0x1c1c1c4830b047604640f980691c7e00cc75087210de20e9414a864b01e6091c06381ef110a298474780bb1296289c1628e1d0e7a0272085ca710a22067a04ec11306d102665348921106219e4196878f0efa1a6403181450302257450c88a70a0e27341d58889116902065348699124227ac2b589d312c20f940c2848f13ee1cdc538403d94d200f434c8a6a807b29b429f81c9007a17dc71f85e30bd62b746518c03191e0d7410e80f50c0629bc39181a5001634742f0826f14d229cc4908dff14d630643cc8299134e09b470a8dc307fe13ec3d587cb0372073c04e8c0314e637fc5378ca3039200f456e85f71c7e29b429f8c1914d229ac3cc82991242269c6e184fb1c2a323c1ae821d01ea180c39181a5001634742f0826f07fe09b43d587cb0372073c2f1819b0cf2102404c8a6914e624842fb89a709f6370c14c8e151c7e178c2f58add14da19e46ff80691d42020437883a5052a08cc05d8e1d06d236bc392409999e221242e983691c3a047412b83a5052a08cc0fd8ea101e6155412380c703de07a452e8607119e38a47158167110210bc085809905410276747806d03a613ec70a8a69124219e4040809c83a733c442485d306d2387408e8257074a09f204ec6f1074a09f405d8e1d06d236bc392408194de0c2c536853f0336086c040816680d31714537830b03361d1424d835502fe053c04e871100d224020e7cd1d191e0d7410e80f50c0629b439181a50bc209b43d587cb1c2a066c5388cf30616104c2e983691c3a047412b83a5052a09f474782331d4202cc0d0c49b029e027201ec1c9007a258c4bf403d94d608bc6ff828714d229cc14c8e151946323c1ae821d01ea180c5378a6d0e4606940058d1d0bc209bc0e481a111560a2453884f919e2288449583630cf224840cd8699007a23f41bf853f1c7e24ec2e08ea109f60b8c0b587d5125a212441a87010816074c14786f91d1e088201eca6d0a7e059c01e8205039d0a3e49d85c11d421734536853f14d20a3c49686650e021bfc0b382311b8627ac1c8428f8996138c2ca4289844625ba0d0c28714d229cc34c8a6f124219e44898a6d0a7e066c34e82e302d6065418587d5125a1f443e981a0836306c447381c2850f29bc53681c903360f8414341c994de29b40cd8a6914e624842f388a70dbe29c4111830b039217dc0f98a6b114e179c53482990d3215ac212805904ee2394242877b0b1215ec27441c98bce29c411182e30dd1046611d830b0bee0dc40cd80710a7e046418783030c26038417681c90b6e19fc1cd42878bee08bc0258967065d095e536819b01761c842158286847320c450c8a710cf21d9439983210f7e0ec210dca6f0e4210ac10d84270a9221fa074c5c504760f8438784ab095203a4130823904ae0742140c14314d2248434f8145033d04865368e1d01f60e9429f8121046509f613e828101e60a2412340f1879a03c20b3ca690a1a27cc38081671259096675082588513031c0f781f506b63a8438d428394322574534836106121efc484427794d222341b88876847f061411f42698f8211ca133ca69106215ba12fceb504b719440fa81cd0396091a12cc1e703ea072c12c81cd08123ad212ac69906ca27ea126c3650746024e34c89210c4621a203eca6d0a7e16a40b5807d0fbe226c049813484970454093422180da0882121c6f9044108c60e986f90de20e9414a85d306d2387405d8a610ca203cc118825884832274535893912421a6429582a912b21afc22640bf908202fa11eca6914d61e640a58daf0e4908ce530865101e6091c118c0c7081207ba115c5f7033608bc1718a4d0b25088632586f101e60e9412c888501e307bc06340ed81da03c4121421d81ea0b1c537420794de14cc20a41f59d760a4a0f7ceb90525079e74b8ea483af3a5432d41d39b7219220e6cec106f503ce76080f283973b042eb411790b6045a0e1c631022d06e61c28116836318c431a4095812a0a9a0d2c729054d06665258e0a8327101c536417d8e020e9a018c17d0061061e1d68a6a81a71aa453740b981a602e20c0c9e1038505f603384c682e308a447a8699127a220c0ab82e30dd1054620181510fea20fc1c9416180ce328c2f684c714de18043b8803482af17dc0ac414f82fe15540e94145828a29a2039c88313be17dc2fa85d100e607c44528955111e146444889d480e7220c2e880730c76220c2e889df139e11fc03989570d46061c44b82888133151c1ed809881270cfc279402d94de15541e48051005a024c3ee40a1980632341ae8cf319ba02820a5ccdd14de300c07a8ca3058e339460c836d0061051631d86c882531a943e7821c824304843c4406780ce29ba090c21b0175047e3a58a3f135227ac4a5874e81bf200406180df10021a9406180d90ad100c63d187230061044e0d28724821f29cc11e810e82230c4c494410f943a1592061c1890d5d02c62fb86a10339025e21683ee809f0064027405599ba323467885fb14e229b425c852880a71cd404b402b845e00aa027ca7100421adc5628a008057030c5348a6f005629ac02980b114da013c203810f13d617cc02a8a72821f0b8c08940b194d229bc0158111018629ac02789eb0b5224d445f8a7300ab220c43388b680a7013c47a8a72809f29b4248853f02d616a411787f1022a0b8c0cd810f07c6) (ReplayFast.packedGroup 6 0x8bc53682e314de00bc03881d101c2064c2b3800f02690166005802b13be252c03c4047845e29b4171853f0fe20ed453e403d8e6a065a01bc1e714c2097a00bc3a5012900566ff8a73007a01cc27d8daf1b86002c66e8cf301921b3453883b31806037c5348a6b0f32306406984490e4a0da407a818d043e22644a386f90782189c31781b1045229bc015894b0812171402780811c7e0a6470a8e1d023a0e9414a80991bfe29cc01e807309f636bc6e1800b19ba33cc06486cd14e20ecc60180df14d229ac3cc8c1901a61124392836901ea063410f8899128e1be404082991c2a387408e83c10c4e18bc0d88e3f074a0a5400a8a71061629ba00aca71001608a453786c114d20a6470a8e3f00e600ac014819b033a178c2f58015001629bc039802914e2067411485c5009e1b041558a6905321a94490802b1296229c50a807b0252285c0b285850b12161c3f08931054a23b400b8037146207fa01bc03700b2062c24e4015802a066c70a8e1d023a0e944a5876913be154c1ec806913e63a84023401582420274750837506de05ec00a409d94e206742f585e3033608a436085c5009e0484750817b122a1af4125814f006e100409a84ad068d02665368c8d0ed2277c4d586a701b6328c2a9888d03460b0c4728a5d0a1a181c05d88cf03f607a40f781cb048e031c453830b0c310206539803d00e629bc538800b0056252c0408a6d0ed2277c2a9830b01c502062fb8a73007a002c5388a6914d608a42e283e10d4a2484015808110d2222c4448495127502061f08a7114e6002c01585c5007a01cc537822906e202cc45380c3010229cc01e807314e2171400582291bfe13ec6d78dc319ba33cc06486cd0766300c06f8a6914d61e6460c80d308921c941b480f5031a087c44c89470df229bc027802f041e02c43e68a5d0c1204741e086270c5e06c470a86070f2e0a5417c80c3191e11e4182837107c200ac1838ca304f202741388e29084e0f1c2a48a8311ca0fec3894081859e0164264870e80e729a400589210056252c44180d5020a06141d48a6a807b36bc60180f5001633740c6821f1a3a178453883b319e60204646846d0d9a24ac3158dff020600ac5368ca306ba0f04313862f14de0c2c1148a6914e624842048a6b18321e6434c86750142129c01e81b100e6370c52e84fb0c12047404c85f7001629c40408a6f005629b45398a6b00e6277c18582291296033c07140999c7e0a641d28e1501320a542e286c103f6013c0d185df03d207bc0e58247018e073445381651d6a161c0938ea103cd038e1b88a71045211da067c55b0aa61f8c1bb88ee80e729a4005802b13be29c41148a6f129627ac44180cf035e176c03982cd070207c43b28147047e114c0718524810337fc6d780f5001633740c6821f1a3a178453883b319e629bc185869d01921b34495810314d20b8c114819b05b2194c1ce8e3f0e460f04313862f14e629ac06f829902e21f3470a803d14ba17140dc84fb1c3a181c027809901f61e5c14a808103423a82040ca7114de0c2c2f585e3001608a42e2804f0102066c1718a6900660abc2b98165086a175429f816b06920d3c20640df99460db2064cca30439030e1b88a6f14e2002c015894b13be0c2c10082ce816729c41148970813b10240fd81e90b3e096204ccdc31c2a36bc53883b319e624ac28e80119c2a02ec517831d1375002e534800b0132004404e8a731242037c535409d94d2200444480c314d502665348011013229cc14c8a6a8133002c0088a7114e621c439b4011801600445374095852a00ca040ca71055605cc0fc827e80c7192c1d2888501e607bc0638246808f02ec019c233006500f625384bc80673a3c13e402d89520f9c259400b807a29ac0408a73007a29a44188a6b0d322484339867900c605141968267030203245358a73007a29a434c892101321cdc0a2800b02860e3a005ce151bfe300c07a8ca3043a180c0058d1d007a29cc5358daf06a6306453487990066323404a85e10c5e248434c88310ce6026439b89a71b86251c27d86f9037238fc5378cf3008e1c941b48e1d023a0e9414a809d1c2a37fc60180f519460874301800b1a3a00f45398a6b1b5e0d4c60c8a690f3200cc64680950bc218bc4908699106219cc04c8737134e370c4a384fb0df206e45378cf3008e1c941b48e1d023a38fc1d282950b8a08ec18582671296289c162814d01fa104c52e8607145e08cc7508555093605fc05986bd00590276747827d017628bc390809d0c0d032653881430a220dfc0c2828107ca1044396813f01921d2c0fe87830eea2732040ca6914e619e4490869900c61c0c38281810506227414c80810e6e29c41bf817d0f3e043a04ec1a30d0500b60168088813329a45398679124200f434c8063028a29bc4ae85e714e20c2c11c80990bee03a453840998412252436a8268806729a401e883114d629cc4908679065a1e1404c8033010329a433c89210d32018c0c082990e6e29c41bf80ed02fa03243a581fc806700f45348a73124220c433c8a6b065a1e3c3be8699028a048c444810b14e629a45358699007a099c41889210ce619e4196878f0a7e17640a2877d0102048c44687431c2a37fc07a8ca3043a180c0058d1d1b5e0d4c1b68a6f0e4606942f0862f1b86251c27d86f9037202643c2819b00c6)))) (q (q (ReplayFast.packedGroup 6 0x14f42f1815480a7223429b404b8a8214da024c3e9044d00f671f804d0cda00f2023ce1d1bfe29cc71f81b9023a01b41d28017110a02ec3288e291c561c8407988fb01e2091a020ce151bfe38fc3678725037200d401ec06d00c500d670a8dff14e61bc407d840f0a1900ce6ff81030e4a37fc15c80fa80633a3c27d8389048500be33684f7023900962f680248057306464687190c8e009660c8a6b0aa219bc069401f863a13ec0b7401592561114013400b94d6002c00f8a6914e60dc414c400b94d229ac005801f111a00ac00a8a6d129629cc1b889210ba216e44528620802b009470a8c0301ea002c66e818d14d229ac3cc8c1900ce278c00a801f0056252c1e08dff0066370c27d83711c7e00c405f80df14de01240b08daf0e46189c392830d0c5a0da436781b9022a00bc0348ea0806300cc6e18a731bfe347453784fb180629a453587991832019c07a800b19ba06341fb862d13c6178400f83711c7e24840128e15111a00ac4a580df0ba216e401888a5047a1eac367862103860da408a802f00d23a82019ca6914e62484535801f111a002c015894b05c600cc5348a7314de29ac34c893d003e22340ab822f03a2115c5348a6b0d3229cc49089a68067041406a8534804b29a45358699003e09dc539401f8016009400a802b129629a45358a6f003e02fc08a401f94de29ac5398025029a29a408a801f007a0a6200fce15180630645348a6b0f32019c07a800b19ba063468e83f713c617845378025022a052c1b18dff14e601646e186cf037213ec00f801b029a00cc01a86f1008200940a68a7314d629bc08a8033008d010671f823d06d2387405d8177002d00d6534800b0056093c4ef8699002a0dfc7148e2b08360f7c20188f70ade17a44178a8911a500ce5348699124219d4005802b13be00544a588a700a60d9446982b50822036406e8519138204fc4c1856f0ef21892013c1310f5a009a017ce151c3a00bc08e8640805f385470e811d074a01cc01940278b2e18a2012c027004a29a4535802f006a0a645394035801629a400a802b129629ac05f803514e500be0138025008229aa013ca73004a29ac5348a6d004e3a8400580150056252c14c80ed048200bc1158a6e805f2854049402594e6009c7508a6f0aaa012c2e08071005e002c5348015045e00ac4a58a6b017e1a641aa807b11960fa41f382650b0e02dc3ee809f024e015c0128677046e166c4fc85b300f101ee2578ea080f3169c3c8402f94e6002c015804b13be252c00a80531176009c75085c100e20d545378a6b14d200bc2c383e111e2049a038c00b0056252c520404b804e012c750406994da0b8c117802d095e01f41f481a68097002c5378a6d045e0b8c0cd807c806b002c0158a6f002a00f408f8034807b29ac5348699124219d400a80ed001600ac53789390bee08bc09f817d0bd2061c2b78253032a0bec084869d05aa0b5c1bb81b504e600f4179404194d2002c015801500a60cac5394027804e01045398a6914d60a6400a800b0056012c0768241006a29ba025ca7314d629a444e88b68083002c5348a6b005600545398a15049900be00a800b005629a40298254804f385460180f5001633740c68c1914d229ac3cc806713c600ac4a58015005e02fc68e85e102960f040db83631bfe29cc02c8dc30d9e06e40258e3f19460db449086990cea0dfc03484fb049e009c2f185eb1b5e1c941b48e1d023a0e9414a8033017628bc0088721109a181c67881a301d629740a88529050a1bbc646402794d200bc005802b14e6093c70a8c0301ea33740c68c1914d61e6403389e31296005405f8d1d0bc2052c1e081b706c637fc02c8dc30d9e06e40258e3f19460db453789210d3219d44ef837f00d213ec52a807100823234005802b14d2005411786450996130426484bb095600b42d4894b14d602fc68e8ca314de248434c86750f323064601852900aa32d465b81a30b8a0d7c1808213113611441f482ad05ce02e408680270b7501061188e291c561c8442689f3109e0aac075874b00821cec02884b70f021e7c469887b0ac21f5c0ea4071801600ac1178645099613042d48e15180603d466e818d183229a4535879900ce278c68e85e1078206dc1b186cf03721a6400a8a0505c61ba403c8a7d069e33c404789f3026a034c4968231000a2594380872a809729a4005802b12960054535802f017e01a4023c00b005629bc02c8035845e0f842fb8557005a29ec02585bd095612ec260826108b6074422e80a304f615242a7887903c60764169402f94d229ac0348dff14e613ec70a8c0301ea002c66e818d18321e6403389e3078229b46478035008e370c0388a7300d2011c0058a6d14de00bc2d4816b032601e409a40719c7e36bc313862d14de012452d8725098a0da43678e1d037204741d28295006601c405d4079845e235a023ca6b001600ac4a58a6913d6220c02380d511721952023c00b14da29a4171822f14d61a64441893d02ae011c0e88a6e80e702ec038c19313e501a65398a6b002a002c015894b14d228dc4538a1506ca08bc34c89210ad61d542c3869b0f921e9443b806913be1f8c4e0862114de156c3b588430c1a00bc4728357130604d4312843102da16a422a841c80d3005453988a7001600ac50a85c714d229ac34c8a370eaa1a6c43b85f70ad6) (q (ReplayFast.packedGroup 6 0x18542f080c902060cfc2d482e5045e00441068e8f1236022427d8a7100b238fc0e885eb0b0a03dc4ae850702460dfc6e184f50a821c94278836919461424017813b074a177413a8191145e024a008c0d914e2034c00580a905ca16a4537867d001a1d940088411028e0e1c047802d0139004606980a900160b94537800d01b229c42d48011028e0e1c047802d0139004606980090172229c2dc891b011236bc00581831a3a02a466e82e5194607ac537867d1832081c4f185e10c5e03646788a710eca095460280830c561dac0da800d09f6016471f80250b5206ac0f887e30002156c06d8dc30e4a0aec0d8802b05fe032c21b878b0d6a054c04e849f02ba0314007893f1c2a039c0728ea1055637fc0198c2f13ca0da41d285ed09ea387414a8551002225945308a5d0c0e00dc6178025003a01443d08075191a085410581dd032227440f3842701c100de09a89f300c6233c64681e701c100ae06988a7001202e46d7800b030634740548cdd05ca328c0f58a6f045e19f460c820713c6178431780d919e229c43b28255180a020c06d8dc30e4a18ac27d82bb036207c4000876b03561f8c2dc891b0112181458f81b5001a016471f80250b52236c0e889730b220b842f5857b0b0a0dfc4f284f50056034c00580010b520b9411788db0ab60164453849f131e0d543b3860d0b0205d404583dd00ee0d0403984cd0a7204d406f8a3880573a8401b85a901a6095446d8dc3180a30646d78e3f19ba002c045807b07ba1ffc0398c8d005605b416889f312ca29746ff81990c1200bc14880bb052a29840fd81ef0396091c0e68eb50e36079c74781910c4a04ac61840378ece05740628163055607b40ee875f1bfe15c41b48c8d005600bc4b283a514ba0a5430480370ab60cfc1a48433076e11d406783f1025900de09a8133064606442ee8137145e0e8401b40e18432096a06dc0d3001629bc0d7867c81b303645374093837607a40eb81ef1d6a072c0e6824680ef0b9419c807701261d9a06cc0d301b2002a004c0db12ba034c0058a6f0cfa1da405186b10ea21f1c51b88a70fc2282c00440db94e2034c0058a6f01b300b400680490ece1f740a981790189002640d87690d6200242838997049101060208a6c81a729bc2fa84a1083d012606580488153001c0384089923e16e2032c2251391016e39280b680a70b9427084e5067a08b41e5812e804b0094537404180f629b42488098804b29cc22c8065196e32d410989af01a6083c3918a6d0146002c02c80d501be0094520895f12c20382012c45901a626bc155820f0692002c0328cb7196a084c02c833f0d1228e428780cf004a078c0f283b6804b328c4d7800b08b2034c3918a6d014602241558065196e32d41098053041e016419f8689069228e428780d908ce033c60c820714d6125c09e8daf0306010c6e1800d01aa02842d4822f03461bec3d384831d1e3a841728cdd02820094535802d001a08bc172805b03b2077c06e81591272105c054852701b614bc21b846b020d00961db855b03b607843f180dd01b6258c4ae81590a5e0e543a4893901de33c460286cd004a00ac224804081c329ac49e875902b1037e214842301b1036e05085a9045e0b9425a84cd13fa0f7410140d994fe0a842ac89d081ab16a419f888d11060d241558a83090211d42da8a7f0a1e10a4219832681a702844d7800b05ca1ecc007820280a702844d7800b05ca014c107800f01a9014e02989af0e4629b44a58349001632d465b821300ca13ac048842901a622343f1855b00b229fc15089d081a726bc0058537135e1c8c5368459196e32d4109894b1482014c1a480210016028426d84df09ba08bc1f982ab01222a0c219848107e1014e4d7872314da277c00584cf00a6134c26b8a73097602bc3918a6d135e252c52083490142002c1728cb502b61dac3b28185045e0974535808b001a159c06281df03ba07841db887901ba111a029c0530245024621180d2811329cc044809114d603644538089014616e448f891b0936036c107834d135e32d465b872314da1ea423d868913be254c50a820d0a9a1f8c21f876b12160dac4c78a710eaa183419b40918936170406c80db041e0d344d7800b0e4629b43448cb500ee127c21f854112ba0bf44f3854d09fa003401681dd086e25ca044c49b0b82036c22c8689196a223444185550122077c04440d9935e002c00680d881bb0bfc358831681b726bc005800d093e071a06cc22f093e199a06ac00d038d034e19f82448163150405840cf88ea0942041c0a119ba306410386cd010618a4391802a819318a449580810bf5030e17f86b10f35009660c82070d9a14cc0c689e314d6226426286b3072e306401240a3943e028a05cc0a30c2e29ba05bc4fb06d102ce0038217034d02c61b88536814729bc00581b30bee049203fc13100fd01e603c816907f902860038070813f36bc27d81830c590276116884b025d02661728a6d034e06fa04bc5711919025611182ee8127022c0224083983229ac66e8027125617b4040c28d13b101fe66e8899012e0c3203ec46d0d9a001c66e407b8b52148203cc07f010501ce022825514d501c600583c514dd01a6026866d00da0e94325888501e607bc0638246806738540194007800e29ba033c89d0539018e01f853f0a6e0cfc1c1405988d2) (ReplayFast.packedGroup 6 0x3a3c6ff836900d21be44a3802394da024c66e8c8d031e328c0128335031a278c03f87191831007600c8daf030600440218dc30036012c750809319460f5c66e8c8d031e0634747802501460cd471f89e30bc20184646818f1946009419a8dc314de36bc0498cdd0032002c01b83cd0df60074392892b0d9a0124678401d804600dc6e18daf01263374646818f031a328c012833513c617844a3801900220f5c4468dff0df20074392804c8047000c5398037012600640088dc31b5e3374646818f031a328c012833513c617844a3818300860f5c03282bb14d629cc7588eb3136e100c00c80a31c7e00440258ea107ae008c70a8035002e02ec14b8e1c80c304d4168842b00c232340c78ca3004a0cd40498cdd004e1c6460c40619bfe018201bcdc31b5e024c66e8c8d031e06346518025066a278c2f08947014638fc00c80110306010c00d804b1d420f5c7478a731bfe1be401e806d016222141d2802f06d21c9400ec01101263374646846d06ba00dc013801514d61a2467886b10039013600d800b00320b440fb803b00220aac6d781830086012c75083d71d1e29cc35c89231bfe0da40238e1500ce29aa008c0930036002c537800d0021006e00d8a6e80471ac447c401b94d601ac005801b009a0b943e28a731152008c340808f001a16a4016809c80d719f4005404f94e6002c23089231225008e0118a6d0036051c026c9df071a10444f340238152002c045823505ee29f200dca6f0032002c00d8a7100460074028894b0556013444689ab0cf901364a58781037a01e2011c6b114d5006e538801b00460c2c481401d8032002c00e8134807b01344738116805332340c78025066900861f48086803329ac0468a6d001602a42d48019129608bc01082e5017e01ac01481008043013c537401994de002c0108019001a00f2046c00b015208bc046834280f329bc33e800a80eb38544f986f080cb0aec0d840618e4a0da4367806880930034024815300c1013e53882290b8a013a030ca330405001e003807b01a100f61728007002204d400781c68013370c6d787251c7e012c7508a731d1e02dc01e802f1d623acc1d289b50a2a2214135865112ca002452e81f50d1a1c6a02fc1b911ce0132025c22f00f20fa4016800b009629ba02ec0590b520a6c06389790191015e09c852a8097127c3b3403794e233cc3de4015991a29b4236835d002900760518a73003a23d4535401d803a29ba015c449004a154200ec67d00c21da402b80df00ea012c06f805700c200ac3b4814912c20072015c411028e14dc29e8539015216a41a483c30042008c1148963006e01742e282290b5200ac1a483c30cbe244c21a8a6e80bb12942b3894b02c601943ed828b050a034c06783bf077a02f42ae805f00b901d629b853d0a72150405485a906920f0c543801d0e2a24cc4688064803b14dc29e85390a8202a42d48349078608a4543801d10aa1c54499865f11a212941f984bf00e901863b4834900ae0f0c06f8a73015216a429b861b0a8214e429e8963096a12fc543809113e224cc4684057935e29ba025c04b135e29ba025c0df00ae156c2df804a80af29cc06f80a700ad012e02589ce80af02ac3b480d914de29b44bd8a6d078600fc06d853b0a86030453680a90452026c19d88ff014a02b40ac891900ae112c23e8471124203e4468812f02be098c2d18060818328f432f8461121d02ae1a480ad0fd20f0c060883b073e02ac27540db87860f4c26c88ff0f2503062a08122815b0f0c1df40a7804622a445588a5113a06242e2834903821fec053846301b602b406040df911a29cc1b8837302b212145378a6b12720d243b983250cfa279c2a089df067e14ba06dc9cf149e21d44b440d98ed20bdc53640d59246118403340158d9a0052069c02300420352044c5eb0ab20442004c0090111014e0038052813b001c04e40d1800e1012064c0070351031e003875e80ff337403f40b987ee0ffa058c64b011207bc004c009048d026665180a119ba07aa003c00700e1024e0038070801300240634069801201a201ec0090079011e0048046802f002400b4031801200c2044c00901e501f600483f480f3002425740778012254203ac0090e9101ce0048a24806f0024322402b801216ba00ec0b1150e0b22004ca73001229aa008c2e5045e16a403c8a790ffd002606c8a7101a6002c00e808f01160e1c00484110292080c537400981a6002c05488a7001202e4016801d011602646ff808d002213ec06c8cf114e236bc0c18e3f004a347466e80890b720834490891b1d1e301407a818d14de00343b38405093e05746468ea101ee2574283812306fe306403e8dc3008613d42a080c90c2a2264297862b02061c94651833f06d206c4099802f00da06442ee8275074a28bc442871b0422096a00ec0d3114e002405c802d00220364678800b1b5e060c71f80a905ca08bc68e85a919ba1ffc41581a904ba29b46468163031e10dc0c6801d015216a411780d300160b9412e816d00220364538869b01a2034c00580a90b5208bc172825d02c6051c1018a6e803b18142dc820d12423a3c60288db008a01f4155813505a227cc30a833f069210cc2f08dff0c5e30640648103009a01b453780d3114e002405c8daf1a3a036467880a919ba063c0c68025001616e44908c0500fa))) (q (ReplayFast.packedGroup 5 0x1400184ab0952132c1ee87668007028c03b80090bd60014537894b05ca08bc05485a90006012453740038cfa003402e80030026051c04580cb07ba014c3ff81c509ae22344e086210ed61d9445288630b021ec421e82ad00420d5c022808500fa28e2001c077000a29bc4a5867d0006229445482b50292080a001cdc300ee028c0048a6f009602a433e809f1b5e000c2f5805d09f633c4172822f004a3a8468e85a90132328c66e8e3f002a24e4101802d001e001c059806300dd001e60c8c8d005237fc38c89e3004e01fc00380110e4a18ac0328016802b370c04f8daf014602a400185eb00ba13ec6788a71004a012c7508d1d0132328c66e8e3f02ae046c027888d180a1ae410e803f13c637fc64680150bc20d74392862b0206154405b80650036005c28d8a5d0031002603b8003045e29bc3cd80cb019a01ca003ccdd004e00ca002c005015201040384005814601dc0388a6f194629cc0068007191a29ac60c8719000a220c0d640059d1e028c71f8a730152337403b804b0132000c68e802519461b2c19a83f71b5e278c2f0862f1bfe370c00e8cf1128e1f2c02f806d14e23a840138551000a00244738046803b29bc0248070803700bc53940158142337400a4019983229ac4b2808100a9004670a80050e4a1a3400f84fb1425001666e802700b5000e001801b0032002c054807b05ee05ac2d48a6f007e124429f80b5138a00e409a833f1386139c05782f48007000c53980a311ea29aa001c01b002200640018135000a0b446d78dc3006a1c940518e3f191a063c6518025066a29bc00581830086012c750809307ae33747478a730092008c5388cf1128e37fc36686f9007a01b40588885074a01d41ae802b0e561e32001ca6d1b5e370c01a8725191a063c6518025066a29bc00580a300320044155809319ba29cc01d805714da002c6ff84671b5e370c01a8725003a028c71f8c8d031e328c01283350036016453786a10032060c008804300963a8404983d719ba3a3c539804914e233c401b86cd1c2a000c66e818f031a328c19a89e30099000e4a386f9007a01b40308a6f0112014400180a31c7e1bec188829f0062152410a82cb057a0c52030c02b06b9015e35c888d13ce035c4ed804914e233c43668a6b0d620dfc0ac893109ea00ac1ae403594da024c66e8c8d031e0634651801d004a0cd44f1801b0016028c35080191b5e060c00880431b86012c7508a6f07ae3a3c01a804914e200dc70a8dff06d2011c37c8947009b01fc38c8c18806f002c01d8a7300ae29ac14c80d501fd00d600d8011003204d421582d1014638fc6d781830086370c0258ea107ae) (q (ReplayFast.packedGroup 3 0x80a000c0a300061ac468e80a919ba02646518699180a08744f185e114de08bc06185f50d5a0014355844f000e370c025867d1b5e251c27d80b91d420b9401282ff1c7e2704310809510ca33c4041872500ca00cc00b800102d632346ff835d0021000653780a300061ac4054822f018617d40258ea11c7e1ab400286ab089e001c27d8d1d19461a64602821d0132337405c89e30bc2370c33e8daf128e0b9417f89c1012a33c4041872500ca18844328033002e00044ef875d01ba306400680250b520f746ff81530ece0044062871903ba025a003ca6f148219f2001c009000624f4441815680070b9453780a90b52) (ReplayFast.packedGroup 1 0x29cc5378001078a002a000ca6b015216a4537800500061aac11782e5018617ac02e8001111a10440e2814907ba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000880080010000000400000000000000800200090a0000820000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000880080010000000400000000000000800200090a0000820000040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000880080010000000400000000000000800200090a0000820000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 53, 59, 77, 79, 84, 87, 101, 115, 174, 204, 219, 231, 235, 250] 0x4000880080010000000400000000000000800200090a0000820000040000000 hsat ?_ (by rfl)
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j12.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j8.mp hpred)
