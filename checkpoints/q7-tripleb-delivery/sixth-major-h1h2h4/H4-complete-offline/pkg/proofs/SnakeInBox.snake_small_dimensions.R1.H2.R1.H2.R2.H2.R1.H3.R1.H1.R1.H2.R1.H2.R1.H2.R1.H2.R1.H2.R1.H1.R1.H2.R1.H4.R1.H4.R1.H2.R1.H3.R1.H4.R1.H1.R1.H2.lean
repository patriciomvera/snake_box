import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xde1ac3384f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xb7d68236)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1422644b889) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xe214427811) (leaf 0xf05d9256)) (leaf 0x1da344668cb)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1f23a4738c9)) (.fork (leaf 0x20220438861) (leaf 0x13f677282))) (.fork (.fork (leaf 0xb212423809) (leaf 0x124818)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1622b41882d)) (.fork (leaf 0x1622a453889) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x10ae0e264)) (leaf 0x1b235c698c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xf21d432835) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xa611421803) (leaf 0xc7d8830e)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x2402803004003004)) (.fork (leaf 0x1c22844f899) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xff5f725e)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x12223c46889) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xe3dc024e)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1622bc568ab)) (leaf 0x1622bc5382f)) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x11562326a)) (leaf 0x1f63746d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 18 3 (by decide))⟩,(up h 102 [101, 104, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 25 7 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 6 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 14 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 28 7 (by decide))⟩,(up h 109 [110, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e639c718c3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12be50278))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xc0d7a2f2)) (leaf 0x17a2d459895))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b62ec4d893) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xf85e925a)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1da3345686d)) (.fork (leaf 0x19623445883) (leaf 0x145e84506))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xdd5b324a)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x2023e440879)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x110619268)) (leaf 0x1c23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1de39c63867)) (.fork (leaf 0x106a0b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x122814)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xea1541a815)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x131832)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16a2644a893) (leaf 0x148860))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1298a2)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1d239c728e3)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11c63126e)) (leaf 0x3e86f0dc1b63284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 4 6 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 20 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 27 4 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 30 7 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x202384688a1)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xbcd722e2)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1b22e44c889) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xe615429813) (leaf 0xf45e1258)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e23b4728ad)) (.fork (leaf 0x13224444809) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x12589a)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xde1ac2784b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x2b7))) (.fork (.fork (leaf 0xe619431843) (leaf 0x10d613424)) (leaf 0x3d86f0d81ae34863056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610f) (leaf 0x1d239c53867)) (.fork (leaf 0xfe1dc39867) (leaf 0x13666527e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xcbd9031e)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x12222408809)) (.fork (leaf 0x16629451883) (leaf 0x1518f2))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1025fd260)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1a228448889) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xe65c5388)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1da394668c5)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xde1b43582b) (leaf 0x11862926c)) (leaf 0x1f636c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 19 4 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 26 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 2 (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 23 4 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 15 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [54, 55, 21] (by decide)),(inc h 29 6 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ea39462865)) (.fork (leaf 0xfa1d439865) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xc4581300)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x4e01c)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xfbdf03de)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x19a2b44688b) (leaf 0x14968b288))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xe05b9370)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1ee35c5b897)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xda19422825) (leaf 0x1358ba)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x104a07) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x123816)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x7a0d416825)) (.fork (leaf 0x16e2bc548a7) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1328b4)) (leaf 0x1b23544a855)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x159eac292))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xecdd2254)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x11a804)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x139842)) (leaf 0x1fa3746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 5 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(filled h 13 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 21 5 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 17 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1de1bc3584f) (leaf 0x125e44274))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xb9d6c236)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1722644a889) (leaf 0x14b866))) (.fork (.fork (leaf 0xb615429843) (leaf 0xf25dd256)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1f23a472869)) (.fork (leaf 0x18622c41803) (leaf 0x14167b284))) (.fork (.fork (leaf 0xd216424809) (leaf 0xd8daa248)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x20230440841)) (.fork (leaf 0x1d22a452889) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xce19431823) (leaf 0x10c611266)) (leaf 0x3d86f0d81ae3184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xfa1d42a835) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xc9d8c240)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x11620c05803)) (.fork (leaf 0x14227c48821) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x1005f93f0)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x14224446889) (leaf 0x14685c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x128820)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x17e2ec5b8b3)) (leaf 0x1622bc4782f)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x116e2626c)) (leaf 0x1be36c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 18 7 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 11 5 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 26 3 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 22 7 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 29 3 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ca38c62865)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12de54278))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xc2d7e23c)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x5)) (.fork (leaf 0x17e27c4d897) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xfadee25c)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1962ac45883) (leaf 0x1448d8))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xdf5b724c)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x17e2bc4f88f)) (leaf 0x15a2ac4682d)) (.fork (.fork (leaf 0xda1a432825) (leaf 0x11161b268)) (leaf 0x1f23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1021e43b839) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x107145) (leaf 0xd1d9c244)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x106605262)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xeadce252)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xb1d5c2b6)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x11e635270)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 5 3 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 21 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 27 6 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 24 5 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 16 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 31 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ce394718a3)) (.fork (leaf 0xee1cc31853) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x11d88a)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xb215429845) (leaf 0x12d82a)) (leaf 0x1ba3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1da394668ad)) (.fork (leaf 0x19226444809) (leaf 0x144e82286))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xdc5b124a)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xea1cc32863)) (.fork (leaf 0x15e2b45582b) (leaf 0x2bf))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x10e615428)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ee39c71867)) (.fork (leaf 0x1ee1dc39837) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xca13424845) (leaf 0xcdd94242)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xba1340e80d)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1035ff260)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ea3cc72875)) (.fork (leaf 0x16625449883) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xe75c738c)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x1b235c6a8d3)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x11a62d26e)) (leaf 0x1b632c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 15 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 30 3 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xea1cc32835) (leaf 0x13e84c))) (.fork (.fork (leaf 0x10ca17) (leaf 0xc658523e)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x6a054)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12f82e)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1f63cc59873)) (.fork (leaf 0x15e2444788b) (leaf 0x14585a))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xe2dbe24e)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1da394568a5)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x11462126a)) (leaf 0x1f637c6e8db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1021fc3783f) (leaf 0x1418d2))) (.fork (.fork (leaf 0x104147) (leaf 0xd55a3246)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0xee19c1b827)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x109e0c264)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14a864))) (.fork (.fork (leaf 0xe214427849) (leaf 0xee5d53a8)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xb5d64234)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x12263d272)) (leaf 0x1fa3746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 6 3 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(inc h 14 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 28 5 (by decide))⟩,(up h 109 [110, 111, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(inc h 10 5 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 25 5 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 17 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 32 5 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1be36c6b85f)) (.fork (leaf 0xfe1bc3584f) (leaf 0x125643274))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xb8d6a236)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1b22644b889) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xf15db256)) (leaf 0x1a23346584d)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1e23a472869)) (.fork (leaf 0x12622c41803) (leaf 0x142854))) (.fork (.fork (leaf 0xb212422809) (leaf 0xd7da8248)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1722d41c835)) (.fork (leaf 0x1d22a453889) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x133836)) (leaf 0x1ee3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1de3a4738c7)) (.fork (leaf 0xfa1d432855) (leaf 0x133e604be))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x120810)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1822844f891) (leaf 0x150870))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xffdf825e)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16224447889) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xe45c124e)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x1722dc5a8b3)) (leaf 0x17e2c45782f)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x13683c)) (leaf 0x1be36c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 18 5 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 11 3 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 22 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 14 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1da3a4728e3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x11e80c)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x2023e460881)) (.fork (leaf 0x14227c4d897) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xf95eb25a)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1fe3bc738af)) (.fork (leaf 0x19623c45883) (leaf 0x146685508))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x12689c)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x2023fc4087f)) (leaf 0x17a2b4558a5)) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x110e1a268)) (leaf 0x1f23646b8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ee39c53867)) (.fork (leaf 0x10c177) (leaf 0x1408d0))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xd0d9a244)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1538f6))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x105e04262)) (leaf 0x1ea3746c8d5)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xe9dcc252)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0xb0d5a2b2)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x1388c0)) (leaf 0x3786e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 20 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 86 [85, 82, 94] (by decide))⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 27 5 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 24 4 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 16 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 13] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e639c728e3)) (.fork (leaf 0x1e61d439863) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xbdd742e6)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1b627c4d893) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xf55e3258)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x19224444809) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xd613425843) (leaf 0xdbdb024a)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x20238440861)) (.fork (leaf 0x1762bc568ab) (leaf 0x2bb))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x10de14426)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1de39c71867)) (.fork (leaf 0xee1cc33837) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xca15422843) (leaf 0x121892)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x15222414809)) (.fork (leaf 0x1c62cc51883) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x102dfe260)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x340580a012223846010) (leaf 0x14785e))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xe6dc638a)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ee39c6b8c7)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x13783e)) (leaf 0x1f636c6589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 19 6 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 15 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 109 [101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xfa1d439835) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x10613f) (leaf 0x11f80e)) (leaf 0x1722dc4b837))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x6604c)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xfcdf225c)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x19a2b44680d) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x12781e)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1f636c5d89b)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x113e2026a)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1021fc3b85f) (leaf 0x13be704de))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xd45a1246)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xea1941a825)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1558fa))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x10960b264)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x16e27c4b893) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xeddd4254)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xb4d62234)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x12163b272)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(pinD h 6 0 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 25 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 17 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 32 3 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2023846e8d9)) (.fork (leaf 0x108a0f) (leaf 0x126e46274))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xbbd702de)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1722844c889) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xb615429813) (leaf 0x12c8a8)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1d239454869)) (.fork (leaf 0x18624c41803) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xd9dac248)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xde19c27847)) (.fork (leaf 0x1d22c454889) (leaf 0x2b3))) (.fork (.fork (leaf 0xd619431843) (leaf 0x10ce12422)) (leaf 0x3d86f0d81ae3484b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1d239c638a7)) (.fork (leaf 0xf21dc39867) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xcad8e240)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x14620c11803)) (.fork (leaf 0x1c22844f821) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1308b0)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1a224446889) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xe5dc4250)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1f63cc5d8b3)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x11762744c)) (leaf 0x1f636c698cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 26 4 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 15 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(prev h 29 4 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1da3a4728c5)) (.fork (leaf 0xf21d439855) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xc357f2fc)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x7)) (.fork (leaf 0x1be2fc4f897) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xfb5ef3dc)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1f63d4798b3)) (.fork (leaf 0x15a2444688b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xdfdb824c)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x17e2dc4f897)) (leaf 0x1da2c45682d)) (.fork (.fork (leaf 0xea1b432845) (leaf 0x111e1c268)) (leaf 0x1b235c4c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1021e43a839) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xd259d338)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x107607262)) (leaf 0x1ea3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ae2644b893) (leaf 0x149862))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x12a824)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xb2d5e2ba)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x11f637270)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 5 4 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 21 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 24 7 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 31 6 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e6394718c3)) (.fork (leaf 0x1e61dc39853) (leaf 0x13c848))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xbfd782ee)) (leaf 0x17a2e45a8b3))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x17627c4d81b) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xf75e725a)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1da3945686d)) (.fork (leaf 0x11e23445883) (leaf 0x145683504))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xdcdb224a)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xee1cc33863)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1348b8)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ce38c53867)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xca15426845) (leaf 0xced96242)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x7a0d40e815)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x103e00260)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f23d4728d5)) (.fork (leaf 0x16626c49883) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xe7dc838e)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1be36c6b8d3)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x11b62f26e)) (leaf 0x3e86f0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 4 4 (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 20 3 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 15 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 30 5 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ea1d439835) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xc758723e)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x2102202402803004)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xfedf625e)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e638c59873)) (.fork (leaf 0x15e27c4788b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xe35bf24e)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x17e2dc578a7)) (leaf 0x17e2c4578a7)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x114e2226a)) (leaf 0x1f63746d8cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1d239c728a9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13e675282))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xd5da4346)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1568fc))) (.fork (.fork (leaf 0x10815f) (leaf 0x10a60d264)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ae27c4b817) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xc214427811) (leaf 0x12b826)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xb6d66234)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x12363f272)) (leaf 0x1c237c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(inc h 6 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 14 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 28 6 (by decide))⟩,(up h 109 [110, 101, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 10 6 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(inc h 25 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 32 7 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1be36c6b89f)) (.fork (leaf 0xde1ac3382f) (leaf 0x124e42274))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xb8569236)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1722644b889) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xf0dda256)) (leaf 0x1a23346588d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1f23a4738a9)) (.fork (leaf 0x20220430841) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xa212422809) (leaf 0x124898)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1622bc1882f)) (.fork (leaf 0x1722a453889) (leaf 0x15787e))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x10ae0e41a)) (leaf 0x1ee37c6c8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xf21d42a835) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xc611421803) (leaf 0xc8589310)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x640a813024043084)) (.fork (leaf 0x14227c4c821) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xff5f73ec)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x14224447889) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xe3dc037e)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x17a2ec568ab)) (leaf 0x1de2fc588af)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x115623444)) (leaf 0x1f63746d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 18 4 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(prev h 25 7 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 6 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 22 5 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(prev h 14 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 28 7 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e639c718a3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12c651278))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xc157b2f4)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x2023fc60881)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xf8dea25a)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e23bc738af)) (.fork (leaf 0x13623c45883) (leaf 0x146685286))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xdd5b3364)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x2023f44087d)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x110619430)) (leaf 0x1c23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1de39c53867)) (.fork (leaf 0x108177) (leaf 0x140850))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x122894)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16a2b4548a5) (leaf 0x153876))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x105603262)) (leaf 0x1ba3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1aa2644a893) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xe95cb252)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ea3cc728e3)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x138840)) (leaf 0x3e86f0dc1b63484d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 4 7 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 20 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(prev h 27 4 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 24 3 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 16 3 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 31 0 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xea1cc31853) (leaf 0x128649276))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xbd5732e4)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x17627c4d893) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xf4de2258)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e23b4668ad)) (.fork (leaf 0x15224444809) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xdb5af24a)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xea1cc2a853)) (.fork (leaf 0x15e2b4558a3) (leaf 0x2b9))) (.fork (.fork (leaf 0xe619431823) (leaf 0x10de14266)) (leaf 0x3d86f0d81ae34863096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1de39c718c7)) (.fork (leaf 0xfe1dc39837) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x121812)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1322240c809)) (.fork (leaf 0x1662ac51883) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1025fd3f8)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1a22c448889) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xe6dc6250)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ea3946a8c5)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x118e2a26c)) (leaf 0x1b634c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 19 5 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 26 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 23 4 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 15 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 29 7 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ca31452865)) (.fork (leaf 0xfa1d439855) (leaf 0x13065927a))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xc4d82302)) (leaf 0x1722dc59837))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x5b036)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xfc5f13e0)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1f63dc79873)) (.fork (leaf 0x19a2b44888d) (leaf 0x14968b514))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xe0dba24c)) (leaf 0x2023045e8b9))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1be36c4f89b)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x11361f26a)) (leaf 0x1f23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13be70280))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x123896)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x15a29416825)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x15587a))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x108e0a264)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xed5d3254)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xb4561234)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x1398c2)) (leaf 0x1ba36c6a85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(prev h 5 7 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 21 6 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 13 7 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 25 3 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 17 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1be35c4f85f)) (.fork (leaf 0xfe1bc3384f) (leaf 0x126645274))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xba56d236)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1b22644a889) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x12c828)) (leaf 0x1da3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1d239464869)) (.fork (leaf 0x14624c41803) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xd95ab248)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xba15426845)) (.fork (leaf 0x1722c454889) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x10ce12266)) (leaf 0x3d86c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ee3a473867)) (.fork (leaf 0xea1942a835) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xca58d240)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x12620c09803)) (.fork (leaf 0x1822844f821) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x130830)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16224446889) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1288a0)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ee3cc5b8b3)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x11762726c)) (leaf 0x1f637c6d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 11 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 26 4 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 29 4 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xf21d439865) (leaf 0x13d84a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xc357f23c)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x85)) (.fork (leaf 0x13e25c4781f) (leaf 0x168eca592))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xfb5ef25c)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x148689288))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xdf5b736c)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1ea3545a895)) (leaf 0x1da2b45582d)) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x11161b434)) (leaf 0x1f23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1021e43a859) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x109145) (leaf 0xd1d9c336)) (leaf 0x17e2f45d8b3))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ca2b452825) (leaf 0x154878))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x106e06262)) (leaf 0x1b235462855)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x13e2644b893) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xeb5cf252)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xb255d2b8)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x11ee36270)) (leaf 0x1c23746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 5 4 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 21 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(prev h 27 6 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(prev h 9 5 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 24 6 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 16 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 31 5 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ce39471863)) (.fork (leaf 0x1e61dc39863) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xbf57723a)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x12d8aa)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1da3946686d)) (.fork (leaf 0x1922a444809) (leaf 0x145683286))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xdc5b1360)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xde1ac33863)) (.fork (leaf 0x1762b4558a3) (leaf 0x63e))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x134838)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ce38c63867)) (.fork (leaf 0xfe1dc33837) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xca15424845) (leaf 0xce595242)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x152874))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1035ff3fc)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1a625449883) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xe7dc8250)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ba36c6a8d3)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x11ae2e26e)) (leaf 0x1f636c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(finish h)⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 15 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 30 4 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xea1cc2a835) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xc6d8623e)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x79072)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xfe5f525e)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e638c69873)) (.fork (leaf 0x15e27c4888f) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xe2dbe37a)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea3945a8a5)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x114621440)) (leaf 0x1be3746d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1d239c728c9)) (.fork (leaf 0x1021fc2f83f) (leaf 0x13de74282))) (.fork (.fork (leaf 0x107147) (leaf 0xd5da4246)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0xda1ac1682b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x15687c))) (.fork (.fork (leaf 0x2bc3783f0600be1682b01e) (leaf 0x109e0c416)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xeedd63aa)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xb6565234)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x122e3e272)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 6 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(prev h 14 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(prev h 28 5 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(inc h 10 6 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 63, 15, 111] (by decide)),(prev h 25 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 17 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 32 6 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xde1ac2782f) (leaf 0x125643484))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xb956b236)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1422644a889) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xe214426849) (leaf 0xf1ddc256)) (leaf 0x19a32c6284d)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1f23a4728c9)) (.fork (leaf 0x14622c41803) (leaf 0x1428d4))) (.fork (.fork (leaf 0xb214424809) (leaf 0xd85a9248)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1722dc1c837)) (.fork (leaf 0x1722a452889) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1338b6)) (leaf 0x3d86f0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1de3a473867)) (.fork (leaf 0xfa1d432835) (leaf 0x13466127c))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x120890)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1c22844f891) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xffdf83ee)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1a224447889) (leaf 0x14d693524))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xe45c1380)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ea3cc5a8b3)) (leaf 0x1de2c45788f)) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x1368bc)) (leaf 0x1f637c6d8cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 18 6 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 11 4 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 22 6 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 14 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 109 [111, 101, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1da39471865)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12d653278))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x11e88c)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x2023c460881)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12e82c)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1de39c5786f)) (.fork (leaf 0x15626c45883) (leaf 0x144858))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xdedb624c)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1da3345688d)) (leaf 0x15a2ac5282d)) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x110e1a432)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ce31c53867)) (.fork (leaf 0x1021e43b859) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x103145) (leaf 0xd159b244)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x105e04406)) (leaf 0x1ba3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ea3545a875)) (.fork (leaf 0x1aa2d44c895) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xea5cd252)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0xb155b2b4)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x11de34270)) (leaf 0x3e86f0dc1b63486505a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(prev h 27 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 24 4 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 16 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 31 3 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ce394718c3)) (.fork (leaf 0x1e61d439853) (leaf 0x12964b276))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x11d80a)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x2023f47d8bd)) (.fork (leaf 0x17627c4d88b) (leaf 0x14c868))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xf5de4258)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x15226444809) (leaf 0x143856))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xdbdb035e)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xda1ac32863)) (.fork (leaf 0x15e2b45588b) (leaf 0x2bd))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x10e615266)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1ee1dc39867) (leaf 0x13766727e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xcd593242)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x19222424809)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x102dfe3fa)) (leaf 0x1b635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x12e25449883) (leaf 0x1478de))) (.fork (.fork (leaf 0xde14427847) (leaf 0xe75c7250)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ba36c668cb)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x1378be)) (leaf 0x1f636c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 19 7 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 15 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xea1cc32855) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x10a13f) (leaf 0x11f88e)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x6704e)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xfcdf23e2)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1f63cc71873)) (.fork (leaf 0x13e2444788b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xe25bd24e)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x17a2d4568a5)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x113e2043e)) (leaf 0x1be3746d8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021fc3b83f) (leaf 0x141852))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xd4da2246)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x7e0dc17827)) (.fork (leaf 0x16e2bc538a3) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x10960b414)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xc214427849) (leaf 0xee5d5254)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xb5563234)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x121e3c272)) (leaf 0x1ba36c6685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(pinD h 6 1 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 21 7 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 14 3 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(prev h 28 4 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 25 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 17 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 32 4 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2023846c8a1)) (.fork (leaf 0x1021c437851) (leaf 0x13b846))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xbc5712e0)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1b22844c889) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xe615429843) (leaf 0xf3de0258)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e23b4728cd)) (.fork (leaf 0x18628c41803) (leaf 0x14267d284))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x12581a)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xda1ac2684b)) (.fork (leaf 0x1d22e454889) (leaf 0x2b5))) (.fork (.fork (leaf 0xd619431823) (leaf 0x10d613266)) (leaf 0x3786c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1d239c63867)) (.fork (leaf 0xf21dc39837) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xca12422843) (leaf 0xcb58f240)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x18620c21803)) (.fork (leaf 0x14e29451883) (leaf 0x151872))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x101dfc260)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x16228448889) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xe65c5250)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ba354668c5)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x117e2826c)) (leaf 0x1b634c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 19 3 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 26 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 23 3 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 15 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 29 5 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1da3a472865)) (.fork (leaf 0xf21d439835) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xc3d802fe)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x87)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xfbdf025c)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1f63d479873)) (.fork (leaf 0x19a2444688b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xda14426845) (leaf 0xe05b924c)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1be35c4f897)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x111e1c436)) (leaf 0x1c23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x102a03) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xce12423843) (leaf 0xd2d9e33a)) (leaf 0x1f62f45d8b3))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x14227c1081f)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x10760740c)) (leaf 0x1ea3646a855)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x16e27c4c897) (leaf 0x1498e2))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x12a8a4)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xb355f2bc)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x11fe38270)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 5 5 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 21 5 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 27 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 24 7 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 31 7 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e6394718a3)) (.fork (leaf 0x1e61cc31853) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xc05792f0)) (leaf 0x1ea2e45a8b3))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xf7de825a)) (leaf 0x1ba3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x13623445883) (leaf 0x145e84286))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xdcdb2362)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x2023c440871)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x10fe18268)) (leaf 0x1c23646b8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ee3bc73867)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0x13866927e))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xcf597242)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xba1540e815)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x103e003fe)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x129822)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1f63cc6d8d3)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x11be3026e)) (leaf 0x3e86e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(prev h 4 5 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 20 4 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 27 3 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 30 6 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xf21d432855) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xc758730c)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x610a212422843084)) (.fork (leaf 0x1822844f899) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xfedf63ea)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x15e27c4780f) (leaf 0x14c691520))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xe35bf37c)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1de39c578a7)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x114e22442)) (leaf 0x1ba36c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1d239c72869)) (.fork (leaf 0x2022043f861) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xa212423809) (leaf 0xd65a5348)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x10aa13) (leaf 0x10a60d418)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ee39c6b877)) (.fork (leaf 0x13225c4a889) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x12b8a6)) (leaf 0x1a2334658c5))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x11b806)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x13a844)) (leaf 0x1c237c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 6 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 22 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 14 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(prev h 28 6 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 10 7 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 25 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x133622a842089971ff4400894688b31164481893289871e5c26144c98fe21fac4a344c786260c5416b44c591da1b7c440886a893f127c3bc84c38f360b72260c29505ad12a62bc88230aad128e2ed89bf0ba9115e22a84570c810e861c583a111ca128a253c0fb01fa0b6a252c8e711b6109a251c6d310f620e2250c73d0e820b620e1c933038625e40df449f92721dd414d877886130c3418482d6893b24c41b3806d01ad126e188830f05ad126620483de892f0bb417982da892b362c6cd43c387862ff2249c3c317f512461e18bf8891f0f0c5fb448d87862fd21b4c369162d122e1b48b1489130da4589448786d22c42242c369161d0df61be8b0889070df4583448186fa2c1223fc37d160511ee1be8b0087070e0c575447987062ba223bc38315cd11d61c18ae488e30e0c571446d879e2a2a235c3cf151111a61e78a8688cf0f3c5424463870a29a21dec3bd14b1117e1de8a56877f0efc52543f7877e29221c0ca3b07ee0e04516445b87ee28a209fc92d027d04ae494812a810f24b4043404d925a013221fc29107bd106e20484198ae61762207c5dd0ac616da206c5450a8e251a205c6d110f620ea1ffc6d110f61be2032c06505ad0fee60786e318210f0e5f8800117e50ed63988735128d08be499822f0afa18f21d2c06d00c50e0e56f831915c10df657e857f15fd0dee576897315dd0de658c859916350da658583231619038e0718ab48017002c5628ab506f2002c1e383cf158a0da453d8a8b153a002c5638aa5155d0de6547896d15210da655a8a7112ca29ca005c3fb06f60f3c54683c714fe0f0c53783bd14be0ed41bc837d07060e941b4800b1b32365c4f7400b801627f21b4c36914150e961d28a1487070e0c511437d86fa28ca1bcc37914850ed61da8a5086f70f3c1e38385077a0efc5508aa315222a2c53d8a7d14e629ac52c8a4b07fe0e041bd8a2b145a289c50d814314310ffe51d8527146d0fee5528ab287ef0fdc50b82eb14310fde1bd8a1a879f2a0418d8a82878f0e141e18a6c870b0f1c1e7838507020dec51e8a3f146e28ac5168a27143604ec50c43cf877e29321e3c3bd14b50f0e1e183bf076a293a1e1c3bd14b90efe5228003148d0ef6529830714a90ed61bc838514810de61be837914610df61c1837d14410e0e1d2838314250e961d283b51b2e36544f643b5801627ea1d2c36914110e161bc8381145d0de61be8379143d0df61c1837d14210e0e1c183851b2a364c4f54385801627e21c1c369140d0e061bc837b14390de61be8379141d0df61be83811b2636444f44381801627da1bec36914090dee1bc8a0d06f60df46c78d8d13c90df600589f286f70da4500437986f20dec6c88d8f13cd0dee00589f486f3280c1b4c92d13fd002e49489f0801300244d2800a868b00244d1800a868700244d0800a867b00244cf800a865f00244ca800a800f00244c4800a800b00144ab8006864700144aa8006863700144a98006800700144a88006800300044a78002863300044a68002860f00044a5800285d700044a4800285bb24bc495894285b724b4494894085b324ac497893e85af24a4496893c85ab247c00542d3923a002a167c91900150b3648b800a8597245400542c9920e002a163c81100150b16407800a857f203400542b78dee001a159c6f5000d0ac63798006855f1bc4003429b8dde001a144c6ed000d0a1e3758006850b1ba400342838dce001a140c6e5000d09fe360800284fb1afc001427b8d7a000a13cc6bb000509de35a800a84d7163c00342698b1a001a133c58b000d09962c4800684c7161c00342618b0a001a12fc583000d09662c080068493155400142478aa6000a122c5510005090e2a7800284831444003423f8a1e001a11ec50d000d08ee28580068443142400341d58a0e001a0e9c505000d07462818006839f1404003419389fe001a0c8c4dd0005063e26d8002831b1364001418b89ae000a0c4c4d3000d060e268800682ff133c003417d899a001a0b7c4cb000d0596264800682c3131c0034157898a001a0a9c4c3000d053e2608006829b12a4001414b894e000a0a4c4a50005051e2518002828b12840014143893e000a09dc49d000504ce003849b000904be00384990009047e00384970009046e00384950009046600384930009045e003849100090456001848f0001044e001848d00010426001848b000103be0018489000103b600184870001039600184850001033e00484830015033600484810015032e004847f0015032623c8008817b11dc00440b988da0022058c469001102b61c28008813b0a1c002409b850a001204cc2830009025e1408004812b09240004093848e0002048c2450001023e1218000811b09040004081847a002203fc23b001101f60a7800480f705240024069828a0012033c1430009019608d800080c30274002405f8136001202dc0990009016604b800480af0254002405581220012029c08f000901260468004808b0184000404380b6001201ec059000900e602b800480530154002402780a60012012c0290001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xaa145c0050515104619e841080bb000c02e45578632155a0dec1bd126506fe0df89328383070449942e185c224da48dc34512350ba6174893685bf0b7c49b48c3918624ea490c009124122fe45f893a9193232449d48c5918a24ea460c8c11275108e211893a92ab0c1c26f49438bc6224c2da447793ae1c9a1dfc899087a20da054c47701522b4c56a8acb15922a944988103156a2ae455483bf08d32a3c28f8a90815311a455a894312622a9455483bf151e02a45484953844a07fa4a8cca70dda32a24a7c29d05420b5a4a6c7dd13ae1f8a4a5cb4b0bca2d323d9c38f05ad11f6004847c8833177420c4259894609642f082dc8f5f1ebc3d98946922b245451c446988d22af2474c8e91ac125264748d5e928711a455f48d991b22992463c8c714e90c36060830c928306644ba819c8efb1b543be48a798c60bd4632430d860e0c344534651973619445ce493f994e1e74654493d973619545ce493585460a7c3ef492f97ae08a45ea492b97522eac5cd8b9d171e261c5c3463b8c7624ca494c93101ae259c06a4409881224da493c4c708512496201892387ba263c1eb491f89921f8a48ec7990f2a251a266c4cd1275246649880df12b2036a48bc15d040a07ea3a2c93309f6142a357c4b10e4508a611486af1265149610581f48957082c0fa446b89f614c2231c42112750f3e2be85d0878f05740fa43858ad61d321c1c16503061c8219dc33b0f3a24e21bec4bf05cb0b9449b437b85d612aa1b4c7490e8a0b62071cc63060a3192062c7e113b61f72005c37b122e0da41be83bd15f60e0c235846300160e141e383cf15b62b2456e8a8f154a038c5478ac914c2031449840e394d229f40718a911596149453940e3951629e45448a9f155e038c560446388c62a645528aac88d72a942358aaf1586002c56e491786f22c921bdcb37166a245c1bd8b26922f0ef457b8483091611e61bc8b22877b11e448b846915860ef42358ab0922f2b642348abd156a2b5c565896f159111a61de8aa515590efe1c08a94877b0e042318a9a870311a448b8919077a0efc48a8380923323645334917918e29da48aca37097e28d2483cbe3000e2f92482cc1d000a307a481cc2b054630b2402ccd7100a3352478cd31113a34ca474cd5d087a356a473cd7b068a35f2236cd8300123612235c463153e11b446383c714f5118e23588e711b2118a473c8c714f12366530893100f2298a469c9330afa1a8432148c794e213f453948a780de018a443c93b0e8e20b2440c6d30ef9217e2b985d68c730a1c1408834837715fc27e863903750f2e68b83cb1a31217641d89d310791dce3b9893884b3174412c85d48f4f24cc09a87a6887f100421f4425884a24ea425c51b108f1a94298443d91b210f449d482f9276207c4618245107120b646a8815119120ae1f283ef128920961f9815907b120864b0819a9023071c092819c901f129c16d803701c1203622181cb0331201e05580af05ad1fce1cf839d05ad1fae1f383f112891f1649b880b05d11ce6397873905b91ede49c86d50fde1d1c46a877485470a8c49b47b592721de44e9877a8f6314d40e785308eeb1dd449c45478f22151c3c347a7838e07023c1c1bb037e01a43b6c1c905b51a5634a893106ce1dae03b80d68ecb345c43f8d188ebb24e416e84e309861dea3acc7e5136a1f9a3a7c5ed128d1d360cb895d03351bde1ee899107b117ee499841d037517de2fd85f7128d14b63b0852c8deb184430786f38df60b62378c75f0df61f7a32bc6570ca6251a377c5d91352175a376c7ad0f4e0b72016c02d12610b8e17189368d6f201c35b46eb96a22d92374cb9b039a2e72373c791135e1e2a372c39508020f5a36cc77d1271063e27b818f0a011b0645386b48d7f063412282d88a7b0e2c29e46bd92661aac27a86170b1d1aee2af85568d6f1ac431946b587ae265c1ed46258802189220dc40708351ace0c981d50a6d1aa66a2833d1a8d151e0e985468d3b0b74367877c8cf7200c28046799186273446446779902324a338cce1065e338a333cd670ccd19ae4c984268c8b191449946698716108a1a1c3431ae1199e1a18d6e8cc721e443b89468a13164c2bc85088c67243c49046278c4e14da318c2af05661c82313c9a90a7118961c383d68c4724dc20082e48b1f163c49945f98aca0b722f5c6050aad173e21d84248b1b23f42c645ad8bbe178c4a345ab8f52251a1a1cd6b068635b22d4c61b0c320b622d3c4d3117d163e47a858d8afa18ea2c2c75b0b09162e49987530a1623dc286864104be0b722c4c6170c2a0b622c3c57705b116163ac82d88b0724cc32289cb0c79160611e826305b915562e889c10ba5154e11f82dc8aa316c44e085ae8a231444499454f91d623c44a3453d8a7a24ea2a3c2b705b9151636a88d5106d127e24f89388a7b10e4213452d8ebe0b62295c93705ce263417142e785ce24da293c61312751446309850a85270a4c14682d689830a64260450f896617842dc450d8f0e0a143c6450b926623dc31d45098632182c2ae85568a0f17cc2fb84c28a0b081c0fc45038dc21e1a280c78f13aa1e3227fc8f30e7e1e1a274c5930951137648488d3113e246a26dc6970d32251a26cc93b118e277c46144d7926201dc10380da89a7208441182d889a323cc49d427f84fe206416c44cf872a) (ReplayFast.packedGroup 6 0x984321453b8a7626bc29a4a2d8daa05f6391817d0e551a7649c849f0986139c34e4a2b89860b74367877a94530574513c3ed0ded289649d8a238876108a510c4f712a9287e0b383d6943b059c20383d69437080c10e81f8943324cc2be84fb11fa18ea50bc93909ce280a4ffc9f913fd28562b4889d1079284e16c859f06f5044634785950d15043e088810f1289284646a843d0849167e2d0859f05b1168e2d183d8941f056416b4a0d8f6214d40c189f89417088c0ff459b8b3a166c16c4a0989620dea503c93909ca23945014a058b361ada501c9390daa1372500c9390fde1b5436c8775107208ec4fc49ff907e20f4368856705b90abe41e82af106d27f640b881905b127ee36586c293f321ec43e82dc89bf13ac26f497f87b225fc1ef47b3871a1eca3b5c93104261daa4fbc251049527d649d843b084927ce49c843b00de0c9a4f8c137023925ce03b832692df1c6438e88368ff7088c105815103fd0db62898954854f0db43fd8938854b0a9415382d692db24c425a87f70fde035c03b893884fb207440f82d884f709ec13e886889bb24e43f78774868b1fd41a2869909b9257e49880df12be03624b3ccfb1a1912466788ccd092125966558cba925f322464e491599123262483cc6718f50fee1fd8c52920b30fc6294903987e3162478c907120523a65d08bb491cf2e845dd45eb88b62e2a246cb75171512165ba8b90874b0e945b2448196562d0a149c293167911ee5958b3c88cf119c4978c6888cf0fec4828c5487f70fec2338481091a301a1fdc3fb1881119e23d846712e62f3223dc46f12de2eda237c46112da2e8a230c45b12ce2e3222dc45b12ca2dda22dc3a5122a2d9a1d2c37f090a2d4a1bfc29308f62cfa1bcc3070026126c1d2429388e20de4596402b801e00341758047052600aa031c307015601b403142398b3e206418c85790ac217aa098c2390261022e1bf808a828311840a0408988c20222096c46f02590e061c08ab908b623c45684471870211c44738aba8d531aa447448d991b223a24bbc6a912ed27be46c897693db345469149eb9a26348a4f4cd151a41279e6898d2093cb33dc68349d399ee34124d9ccc5100926966518cb69347329465a49a1994632d24cfcc811929266e62f8c72932f318463a4995891e312a1e1cbc10785264e5e183c2931f2e645d6498d972e2eb24c4cb99175d26165b68b808017002c5af497d80162d721c0c97d07022a5a4beca93155511b66ba846c891735cc23644839aea35e223ccd731af102a60548b4688bf02a45a2400b8152002c5a443bd88be2cba054c97d08f2122c24180a9077a2be24bec45f166525e622f8b3088db35dc23643439ad20d0a474cd5911d125de6ab88e8929335544a449759aa62522354cd2f0d51236669686a8918f34a446c485f9a4e231a402ccd310bd124e66884928ce3333c338880519b519c63388ce6925f3144482c3fb1879123e606848e8913302c24444879812121a481cc0509010fee2468903120a300c1fd8c12920b24146104903920630ba1e1cbd3078511fe5e8847e88eb2f3c23a49079796119a246c973091a241c5e4892f17b1241e4838be692e72ecc4b7cb9f12db2e244b3cb7312cb2d8c48acb4f090b2cec23dc379165111c6567845a86f323c41bc848508f62bc4566847086f30de458e48f1956e239e5498aa687ef289c1fb4495944a0fda236c49508da239c6c0446d88da362224ac49511e2239c6bf48f188da361a354c6a91a8623c469c46a98d52353246cc8d91a8223c469b48d98d52352a463c8c71a7e23c469a48c78d52352242fc85f100a337a42fc67119d5124e249880519b9124e3388ce8892312444028cd8892319c4672448f891e12441fd8c1a89232414614448f920630da244c489091e0fec60c448f920a309a244c9031869121e243848907f6305a244c9051849121e4818c328903120424383fb1829121e4828c228903240c61843c3878612044978be08903241c5f7447f892611fc4978bde88ff241c5f64475892211d44978bdc88eb241c5f54467891e119c4978bda88cf241c5f4445f88be12240548af50901117e1bc8b2088b7116c243847f08ea2bca22dc379163d0fde23388c711b2117c1fb845b122920b669d84091a791d3e3cc87950e9e130a3c1c783126501961ed83df02da0192271c15d0a49137e18384e309bd20862ee885e90230c1c035806281070c1c050808300c51aee0e381251042204235bc3190d7518ce416893a8013002435b4631801218ca117c225045d08ce114823287ff00141ff44a9863212a2274c31909d1133e267893a88ef0abc15984770c6111ce3ef89b30fcd0d5e0fa897d03f1021e1ab834507de11ca022c04509fa021a284c8230a11027e18d809e884f109c49d4421884224ea321c643126518fe31f89328c831904499463d8c7a24ca35cc0070d710c9e19389388d87000436148a9867a22a237cc0050df124b61a2847281b7036c498477b8ef624e23bbc777127104fe2bf813e827b15fc496813c810b13f44968084902713f4043424b8002092a3bcc7791271135600184d4865f0cbc409411d86320472192c32512710ca6194893886570cac49c432d865a24e22c8c3230b212566183806281ab035449840df81be24c206bc0d71261036606c893081bb0374498495785d6))) (q (q (ReplayFast.packedGroup 6 0x2cfe6b284591ac52cf64998aab04be154a2c6c58d12652cee49984f90c2e142a59bc7510eaa0b6259ac75509f22552146c30f04a20a345504b3391ae2b8214cc16d001a0a640188b229663146c594492b975624ac5c28b8e965f1c94551818905b92cb60fd896903e52cae40a89f910e12ca63a98b2590062532319c8f30c652c8e16b880712ad2a265448a6b05b90f361e689448143028405182d6912b2bec68046918d22225448d46f18de21f7c37e85a8964301dc3db498b93160caa290c5230a420b6226ec07700f2137258fc56b10692c7647b88ca96370a4449b4b198d4618ea4dfc873137e21b258bc8d5102a26e203cc07912612c5600182da85c70b8c17384090dc621a2589c60911b6232a4dcc839137220fa588c61311ea232a587c12303292c3637086c2961720744fd4963926607044b181bc96130484583c213032927ee37d89fa960b08640ca4abb85b209f455d452d8a5a232a581c2d909a61b8437d86c2957f16542db4aaf902a23cc4654a8f8e5605f415882dc950b14545104a638d3e2a3a4d6c535135a14e2080c19500f6066207fc0ff020225124d9c6a5022119a649d84370cd1169e49d88f50b4d236649d89b3073e23624d9c93b0876109a46cc49b13e911c61c08471157e2ad224ac43b064d0a4e24a8b39150a2a94149894b0dd520b641688d892f3298c4d94491955e298c248485f905a217a338ca630ce123c624a8978890f2994478446f94ca121a1fbc49507ee11bc5dd448994ca12224caca651329117e24a845e877b12541de40a9892a02a21fdc3f7092a29941fd45eb892a0fdc2f54461892a0fdc230446787ee1254532846718f52c061fb849505252bfe1fb849508de2ed21d2c49507ee0e92238c49507ee11c21c0c49507ee0e0222dc49507ee116c5c84985801626124f7c82d13dd1aa641686a892ef20b44bb48c7905a231a4f2caaf13c9274e55789d28927298c249480594c6331c4024afd955e33ca57dcaaf19e904e609c811c95f314543b087dc95ef05ac0b682d695eb1ba45d449cf8c1e1844350857d04f60b642cf8149079d1de63bb89cf0ef12a6e46a8a9a95e7026c16d4af18b7226e42d94169880e05a41eb4aef8062035a0dfc2290d5606fa576c93900ee112c1924aeb9276184c47b88be95d323dc573c4f30f150d5e103835695cb24cc47a857d0c852b8e2b5856903392b8640a89f910791b6e16e86db0a8d25f613e897d05b12b7e0b3822303f52b763cd81cf0f192b6e36982dc9117345c4458d1895b3089405281f886ff0fdc24a837f12961baa178c2ef05e225123bac07700f21dd256bc6fd0fde1f7a4aec93101b2257406e44b7896e12b41bd4ad580e207240ce46398b6a178431c82dc8ed724c401d83670ed52a2e2258a8a95a7088c0fe4ad1914e315c61c8c42959f31ac63688a718722412566c4390e99271631e89c50c752b1e059820706ad28ae03b893092fb23543668836801712544be8ac71672061c515800a958f117c0054187830e2c9a557cced103633ba24acaed0ad62bba1fbc3f7096a1252531c93114c528ae1de80a8911b28ac49c44f58a2a13d44aa478f8a3212f4504415b82b62aba01fc28305621e3a016c03f005a255a445c88d11160b72562c36106d62512561c7f706aa11ca560c519097a0dea55fcacb02062b22143c28710e12af61aa834c95771b2c41b4ab98a2a146416c4a539272294a31ccab30c72151c41a4ab7808e2aba559c29b05021e42558c2b105061e42557c02f12ad055e0ab817f0a652ab63fb83550fc9050e0a1813b0a612aae29b81530a612aa60b3822b03e52a9e44c85690aa12a8e39282890e452a86139824a850f0a1c4344541885610a229fc5410a7e251a54fc15d07db0fb41ec4a9d8bba15c42ed4a9b902a230a54cc8f314fd2a5e27d864685f70bec16d4a958bba158c20789a70b7129161118a449527074411e85329523177416e4a8f8bbe1752546c4fb0f0d1b1636286c2951701dc5374a89973619645ce4381954a0e02543c4b501ad2a1624a84b507ed2a0e6218c569503345c4468d188073036c01c80d6830f2d2c0c38b4c94c32984499474f8e9e0cbc4a34a7f89861b9c28086df09e20b7253ec57310e209a42ec4a7b8f3613c43c64a798cba0b7253bc6df05b929d623c848a94ab0f3c2be8a548be32d2c2f88b4c94e72dc45bc4267926615c42ec82670c8929c649985710c86099c2ec4a6f82520652536c439085129ae5cd865d173929a60e981930ef1299e12082210ef1097e320825f0c7528d636c823b0ee9228625988a1146929965ff86d71801298e66482a719952986279878d0482190252fc79103a61e1a52ec6d51081296e1078203128929662ac855694af23dc27d874504be190252ac1570bb1292e3248a4a94a71b3c39582b10db129462b3887d106909de13b82cd128d293e5658ac9020f041c08682da949b155c16c4a4b8c9e251a524cc9f196106260c481610bb5291e14f8a1c948b059c0f94a4388020f7a13ac275049529060b2814f0a6528fe11281f282df16c40b785b6936f26dc2d94a3d86760b6a51dc64d05b928e62c9859705b128de5bc8b8e946b1c944e787268807100c50f455389f61e3428685530a6d28ce273877e946312c416c4265906e099441f44af895e0dea517c9330ae2192c32149af84d6) (ReplayFast.packedGroup 6 0x23545a38931185b23cc61785cb10e221f425d8c2c985f2cb411488f314fa12ec616c8f314fd30ae40584091822105c3ab830f183224c42cc815d104230a649c87ef11e6235440a88990f6e1b5403c86d90f36130c61184b30b6a16cc2b4856b160930662048c110eae0c3c49c800111aa2d1c5c0859305b224c459682290aaa15f449982251572304e27b8530970323cc49c8b81165a24c25c0c8210452128c2f08a7e968f244c2d48aae937b202c00b8011098e1d5c18789390fde1bf428c87e48c1724dc6088417012602543058c271832205460988b5137a24c45ac8071040e24cc02b80591702029440184bd0d562d1c2984c1381261d5c20b8c111826182c04a8937184e306440a8c29116626f45fb893098530c3c49c88d50eae2aba612c4bd17ad2fde5ac8071040e2c740f08b2b014a07e41148ae4965724cc40186ab17ed26f62cb831b083a15a459983df148610246118a770972128c6108229137a15fc0e080550bf529de59589f90ae629dc4394c238bc22a444fc86df10e52cce2cb83f507d62ccc2f084ad0b69306620b830f1272000460b8c2518460b642c98c18982f105c00085891816305a613c3f302ba1bda611cc2312661aac3a24c258af215f416c893318472a145ac89308c17105c000860b117224c46118c1b1571308e4998b590a122ae2305c4170002308c55c860b0c2a305a611c30f127223543ab8aae98430f7c5218409050e2a442eb4c1f87ea0fac31c8c1d8bba16d260dc0ed0212164c2af8577180d306660a82d8982f24cc5ac8930982b207c35b4c1392260c3c49c88d50eae304c60b86091829305e3ab830f127223544898aae982b24cc20b8b591261304e3098aae9823024c04a8c109623244c5884c11943a24da598c9131661072e0e581c5128930360528c0c981f129460588ca92b724dc174895b05c9303611285049817182c30682d89813318c39c8c64978f158c32585dd0b212f1611486a10a092d660e48071163929965e38219178902a653280a913062d02054c0a916b1260e5a58b4d13062ce2603c27d149930162b486d5180720d4600c9e1106d2ffe10280bf02ba254a2a1c5430a920b72123c40907ad06460c8824705b12ff61cc813897f701dc109819497f31024200887097ef24cc47b8bf589f62cf25f9c4fb15552fc61a6835b069e25125f7c93b102a2302137c26f04952fb637e84ae97d724ec24d8a2294870e545214ab782be2ada494c93106ce00ec4944be981420de241cc83913a220f229ec53d1275144e289851705b12e2649b804b06ee0b7a4ecc78713b21e2203ac2db0eda01d404fc05700b22e2404f4391872204725f3c0b3041607d2361c6c906d21b0a5f2c93f19592f8e103880703e916ae3d085aa97c317745efc5650b6d2f7603b819497b7130c16e86df0f212f6610380b303e92f5e35583ce95b723544fc8ae1162e159456d4961833625840ce49898e8e26225eac75310061f725e9cb9b03ba2e725e8c4491259263e0fa896b03f5262646a88c0930f263c4c48b9b173a2e4c5c3898717092ece3f9842096b7235c41b4afb8fde1d1c3f449cb840e07fa460c93b1182272c4644ad3922607d24f2c16715a5274e55a846907011cde6318c650e6d14e60c181610a71237e331894711be20e2402c80513c911d640289d288df11d4237445f88be2d62532c0a916b5279657d89e48a572bec681448f8a5632ac65f4489891229942478c4c95fb122462446718912311a295c67115f9124e66184928433086449842e38a560b8a5ccc2a51765273608c8b988de327343784bcf840e07e25e6c2070166059c5054a858e7613945424b138e8e2c4a1c9c73f072525ce49c844b12e51e3e2cb878e956f028c55b4a9b953624ea52bca57126528561f58a1486db181c272836c975724c41aa84d686f300341bc439b853a2eaa146c39b05192c2e3aa8a84879b1d7c58543cb9a2e34641e583cc8ef31de449c415b815e056a5e5c60709d613841b6448191e212024e2c9c512652f2647988c8978723dc4624bc1872e0e6416b4bbb92761fcc2114b1392262c4a5dbc7f304952ed646a893a97670a8c3f787e4975f24ec39f88f3153507de47984d8816b1f943ac81f7016a24c25d6c3eb07b12eae1cb8aa0974733042494ba18e8213dc28043f987f224b25cfc73f12752e664fc856710712e5e2b08556972321ec36f886c971b0a1c16e415382fe054c2ed456d8ada29621c9c8db07252c7610381988727180c58e40dd81ba25a406a439187220e4c16b40c186ee0d3205dc0c112b102de05b80bb05ad25e64bc89d297170bfc4b2894486830d0449f89389713012402a8198970324c4038891896ef32b449acafd197a19c2442c8851a3101863f7893480b30164030819880af015c02d8198952317845484b758c22183c16c426984d20b725a3c4fd09f62d1a1a0cca7068232a25b9c8e112352596631896518c90bfe6328c6305fe24da181c2ff060625124b2c303126d12464b2849096df1d5c3ee4b6798ca1c0a379c6fd0de52d9649984f30cba2d8e32089bd0c7d22ee45b88bb08e5027604e82da96bf24cc5c2865116bb2e3c5d24b53900e24c25a8c44b00ee067a238c931154a11c23b6c1c70ed92d3e498803b042603525a4c931014a135a5a3c09f039224ca5a2c565106d2d0e2ee85710bb1)) (q (ReplayFast.packedGroup 6 0x107460880671262176c27f83a91a1230e45d88b6116e2261459c894b08be2dac5be89870786265403c82070202313c49b8d2518f22cfc49f8c97190a32e44e98b290a32147c2c48c1709c624cc5c380e3164e258c3748b93171e266c23d892b174a19dc3758bbd17722684246847f08de23a43388c43090e316c62b890518de31ac4838c7f18fa24546478c8b0922327c64d8cb1195a2e8c49a88050a5633fc6878d0b13da18e20c5c4e90c1622bc45b890905260294606898f09c61414499859904520eec0c58ae505b2196432f86550962204c615429394ca23cc5d88b6116e2261459c845f16d62df44c383c3132a01e410381950ad6040458e89390fde349463c8b3f127e325c6428cb9156a274c2348803157223c424f8b2b17ee2d0427b86e9039a038c5aa862713362da433b8b7913422e544958bbd08fe19c462d8c6f18fe323c64f8cb1174620143548b870de21bac149847b15922c9c2a48a9f140106fe0ae8a9f07b2226c0df48139286132a378ca651a1212145d28bb908de310c62b8c6b18fa322c64d8cad126a14ac68789ed091a23a42438905120e24542488cff1a1618e2354c6ab0afa191a31ccd1f118e1aa41a18a750cce252442f87651a350ea603c8207032a15ac58e893714861b9444d85990c7222f445c8545075206f459485190a3e162428281a1126518e644d856b0fde18e434b88b3116e15141d481bd0afe204c0528c0d0a0a24cc5b2822903162b9416c86590dfa1bc2409c7ef10062ae453d849f165613dc0c781cd0a1a189c4ec876915220e0c427859114fd0e4e45c88b5126e30341dd8393126617744018c2a8de312c4597469795722ca20c5c18b0b1d13fe18780170022131c3ab800109fd18e62b584e889ff244c49c87ef09fe182a071cc6318ca038c17d460b91aa2aba2fdca4312f61b922edc30f0f6d172e09a85b489ff1bc430c8520895b176c2ec84bf08120b7a24fcab905b21bf43f244998b720fd64d385b6877702942f084b30a1e16d410c889b15b207e424c8933045229521c9c0a5181a24cc2c48ad7028e141411484a285cf046c097888c837f20542a2413f8d1a1a4c4a3406780ce24c209ac5df0bc6132a046c00505b901f64898609136501ee53d82dc80cf01ec25f893718220c3c49c8093012a019c08c811f011a0f7c30584091041019e49b8095184e0c3c49c88d5061e1d5c03e809300ce24dc04a83df082e290c2048c28811b0fd41f58ada80cf01f44798757061e24e400083f507d6205403380ed0af230542af8b470b120abc0468a91100629ea033c3eb07ea01f403388f3126e105c3ab830f1272024404981350bc22b6c18d8497027e10242008c28827f1f1453f413580fa01ec25f8c11002e00442638757061e24e400084a30d5602344898521168e2b5a046c933182201f403d84bf094608a409a806711e624dc20b801700221d5c1878939011a024400a8c0d16b2125c4018a7f0006013416d80510282022440985fb0afe04fc2eb886107761e443ce828a826b01f449b84170eae0c3c0498095000204d41ef8a43081230a209ac5091272200c09a893911e615a43ab8a7b166504d616c8c0b1509019e479807b1822107420b8757061e24e4000807d00ce200c00f801b064612fc0088015026a30ac2f086ab094504d64998c0d038e013453f80510bc202242518813037d019e40a88d5064623cc5a38b13162203b449981c70e9a019c534407d80f612fc04980950b32165c1eb8803183101ee49b8c11083a105c3ab830f12720244049809500020b9c498881500f616542cc859707ae1b94123807d0b96200c60c407d965a08a44018c2d0aa901ee09a807b127224dc613832300fa01a43a685690726205449c88f3126e100431c8803181e30aa1c9c3df07ea0fac40184ac80fb24e4479807b126e309c191839300fa06f424f863909fe205460744ff900630aa24fc3df05ca0ae21c9c815127223543a685690726127c48483f507d62854256887910ee132c34b85df0b6d04d649981c712662054479807b127224dc191874d0a1229a42bf81351722200c40a88d511e629ec53f8a910976308425185d7142a06fc42284fd09fd258e1de8b4116aa2da45bd86eb181a274c23d4639881224e446a88151622200c1e88c2f170106f620083c880f724e446a8937184e0c8c2b5807b00ce23cc24f83f507d606f440184ac837b07044b181bd045213f44018a7b183e290453f44ad8afa205442e88f311aa30ac08b85e10c72053c25685d70b12211460384f909fd127e40a88f312720f7c521840918460f7c2048a43102a23cc49c88d50a120e4c5348c0f185629dc3dc849e9847308c40a88f31272303c58e84c300f21ed43f74c23838229a411485790bb2200c53d8c22893f139c24f4c2b89862f6c2798500981f15f41ef8409022e29544d48c2094d307044b181bd045213f44018ab914d10e4e4798c0f072607044b181bd045213f4401851914d32aac53f49bd838e066a305c5990ded0b9e49b8c110eae0c3c49c80910126000430584970c460b941738409101626f46158c31126e182c24b80910126188c17282e7137a30ac40584091822105c00b8011098e1d5c18780950b3224c45348119184e30a2534ca6913521062534c9390fde23cc5ed84c30f1a29a40c988af0ef61c1c3f34c31902a) (ReplayFast.packedGroup 6 0x4ae2b5812a85270a4c5af419182960642243c5eb090d32f6499861109f21a842c64cbb897614d265bc57b163132d60358194895f12e42574cab80d6020a635cacb159231ac5274b19926613ec58c4ca5994a0b744fc840b048621ba652c87d0ade21ba651c439084532766588c97193d3266136824a95ff2bfc2434c958d42324e2fe868a8d4f23e43534c73974a239a149cc730525322664b8c9a98db130c4fc8c6d05b9320e2d4860a990315ac0ca446f85ba00143b643f787ee11ba63fc4370936108a439c9f910e531f635d843b00e907ee10281fa98f707340cc4a6f887229ba61ac6eb090923a608f8c348bd717ac37488e88ba312f42e84c7989ee189a636c6df0da61be24e2c93311fa13ec355857d138930666368c1898e731cc5d24c5f95962b2462f8a4e98ef08ac0ff4c758646038a639c651170d2e5e5cb848698d700142a14c698a56343a5cbc73711d117fe2ff8b968a4b201c29241fd844a07f2633cb5f0dd22e925decbbd08fd2d565aa8b688be317c454444e589ca13d2630cc6b1831317e191854292e310344fc46018fde11ca27ac60109e90a2e176828a8acf15d443e85670c9616420cbc19712e206624a4c6eb16f51cde375848c8e67318c63287370e66251a333c9490ccd31666228c5698ab24d46218cad18ae314e64d8c0f98d630646454acf959e306253eca5514f92d7e5bd8b8516be2e3c6074c5199362dda5dccbb908dd31363758b7b171d2e362238944809b12fc0264a7d94fa2e32625c6d511aa28d2624c5dd0aca16d25cbc57b172d0dbe2788500805700c401541bf842e0dbc0df4953814a081c4a94bed89722fb2623c4c31741119e16c836d89ee0db21fdc3fb08ce241c620c8a7187130fe44689ab0d390d6e1ad892c987b24144834c3b8d922c3261bc5ff0c020b6261ac117098613c433d4c3392760c2c33446a78d4e2482618c4bf12ad1f36091811c8dbb1f3454846c58dba1b122abc5770aad096620c82dd09760962617c6df0dcd2b9e3cd8ae6985b02fc51f4c2396722c046114c29843a07fa305c73f0c15308e4a586ea959f313c49b8c4518ae2b3a404c8091241307e60f811c9843046408f856715c1307e0d0819a97071b4c53b4b6d89760b7211ac12117f905065cd81dd173904f6119813d028208d25b0c8030fd12d66090811c944724ec1858a228a83113c2a04201840208740fd4b3f89f623f44ec497592ea199a215c93b0856113c213446990061f921bfcb6108d20dfa483cb3f120d0fde2348b6107ed267e59f899e8cef2cfc33b43fb88d22d841fd45eb88d22d842f5446188d22d842304b0188d22c0257fc46916c22bfa1d2c46916c20e921c0c46907011bae5b086ea88b72d84234845a930b2d844c2400b96c2002c5b68b8286872d641a1466796b2199a60ccb3f18f92dae5b08b6a96d32d845b44c17967e31fa60ac57310fa21ba51dc64b1475119e5b08b3f08d2313c2334c118dd22e12124c9390daa091416c8369031a280a122c245049220da003c0071289303e5d38b710919303620b8c0791aa01dc49c48e791ce11ba01ac03501a92fde091841c813b10f41d786d5107d017e02f80430139280636a8a00970304a420e4b599ac623fc6b24b3f98ee1d5c63c492b972a24aa0eec1e103ba0b6a57ac933170e2e4c57a4999927626642104b338eda25023e6c5bd0b860a1a3dfc7cf0f7e1b623dec7cd0f7a1b62597c8951a1d2cae097811b13f21b7c4df4b13825e046c4fc4a7790f620fa507c36714ed057e0af8a0e95af23a42434a77806e0b4253ac87b137129ce14182b3137d0ade112815d041602940ff4285850a0adc4df478b8dbe26fc15b86e68a9b2b2c564854d0a96251a3c4c78b13ba1e22538c89b07b529a61518a1d126d11c6234847085272dec5c7829294cb19c462d4a458d0a2ec250cc079032926664cc84248c0b181430382d883b3125c0ec82f08ee724e43b989db0eed282e1c58a28940324e43f786d88f1f1bf43c749ed8f8e1f5429849e187d60e2c1ef49d582ba274e1f983da938f03fc08785349367059c505486f90de275443849a784421ed24c9c56510b925a649986ab1431258e10283c692bb11bc5d28bb88ca7194c2c841fd840a07f23b3c767117d21ae498895d01be1fdc3ba446f94ca11ba243ca65090d11fe532847e902729944c943c394ca0f0a1fdca6507f5119e53284668ecf271c46446f5887a2322378c0b3126118e6103898e886710cc49646218dfa1bd22edc93b12261d4c45f44ff975224ac3288a72893f08ec3b48767151d10762258194882f10f446b81948777226c1f5885c87530fcc0ae83d887272b7c4b48a4484cf24cc13389b114e10a4e3748ba484d3226c1f5883482df05bc13485b6837f10d4496409390d2278443540678bb60c3c0338095083a005c00884c70eae024c00085691272139451c84a50fde06fc149850f0c4212a40c542939272139451c869d152a18ac2ee857310fa16420c5c803093d019e20b85db00f224c427f8207032a15ac58e8c4f126e019c61c8c11083a005c00884c70eae0c3c49c809101260254000894b075223cc0c58001012a024c00b8011098e0c3c49c8757082e304449885db09fe01e410381950ad6063451c8293014a138c1c9429394ca22e400080950126024400b8011098e0c3c49c8757082e)))) (q (q (ReplayFast.packedGroup 6 0x352194c93913160ca21fbcb7915ea2e5427f429388e223c45a08b5516f6116c14983f696e7165454a4aff86aa029a303c60712a9295e49986a314ad281e1f383da92532e1c57f43f58b5a16542dc813f07e916e62ca85ad0b711d2649c8749140d0d761ae893091f7003424d806f12b123d640188fa8bb724ec47985da89df23d4277864691cf081c56c46eb926201dc1098928890b1fc45b943f788e223c45a08b5508f61bac2428b7108c20fdc60888e698d724cc27d8cc296c32bdc4a94b0789662bc22b7cbd318d511f628d8c9283b711f40ed851b0e76018217dc89919c50b8607d84a705f609c4170447d88fa076c319435b8ade027a182c3e9042e0d6a094c129160d0bee18282fa896f1cec5b0447d896e0e2c50e437586ea114c23e4d218a1a28ea649c6a3192534564018cc29a271b4c53a40878892021a687c677134112de25b89309a1b10f42fc4b898abe206441b41638026005c0b141d785da0bcc0eb44b7896e1cec0ed851b10061f8c3f744b7880e226439d8a471036200c5c484b699872aac2a946db935e1b6a0b1c39f02c50bf63b682fd03952ade55b82d68ff31cec68047b98d261fe20edc1db1266244c49d8cc3073e0e743dc893093271a3c2b485b68f97159443e885c8f73059c3dc446f88de0e123dcc8070446272a0edc899136a330c40d891312760e2c39d87b90f8e24c4675899283af076c0eb47b9922624ec661838b0e76206c4da87cb0f7224c467589928f971f2c39d88030eb1264e351899293b7276c66a4d078e76200c6784d058e7623743cc8a0099871f2c39d8cc310062d12661c407143d314e40b8cc2968b0a8c3f78758951f17842da47cb8f96244c49d47d18daa23546718a8f096209f45a247cb926222643e88a4710360e2c3e5829f080e2e2425b45b9827e16e22fbc7990bed2b9e47e8ae6985f226c1ef4c05898630bc16e43b191ca0ec25c1c93316ea2c622fcc9f9107a2e0c2fc43b19132301204fc76d013e0b6a1d6c3b1075a1d32600c1a90335230649d88d511812f0e44c855f103e1512468c93b0c262f0a3fcc7f911a1042e08582da8bef1e5426184b30bed246e49a8c531959242e0d689408c6724ec39f863291a3242c468891a8d5f1bf43574211928a072c108819881a7034c0804a338e7628ca134cc0104d1340e48e86e69a03200c28d894c99f71bcc54744a191360f7a0ecc69d09860762233c4a108cd077e3478b0483b7077c0ed82da8beb17d448e48c79a4a231a4e4c55f08160b722fbc5f70b6518fe31e863f139224ca442c8851a2d305e27d84c30dbe23f43c941dd83ba1d32130c56504c220d2483cc17120d2e2647e857b09f61a8c4ec85030dc6144c5c4899389f62aac47e8a7b1325027e038809e932727e44c98552896f2f34499426b896e0b62130c26104d618f267bc4f70f0d276e4ed874906d21bcc3574cf589f623f428182d892e321dc43c897093a705544e94cf38dc60b92678c7ef0de61f925aecb7916ba2ee20dfc3ef037d33be351846a99db134c5864ceb814a33aa52cc89d07bd15be0e38cec82d315bc52c4163880e05a41eb816305ad33b6093874c99d7059c11589ca99d30e2c1ef473189661cc43964ba5974a11fa046c659011a077260dcc9b183532de49988fd196d33962388ce498df31bc4cf4ce795ae19444d54ce589022d52671c6d50e453386505893699bf0e2c5134827904e1c8a143c9330afa295431d864303a20a1a658c0e306363022517ca2f1961337621c8422924313041d448fb89f61e32438c4c30bde2472356c80111f61ab4490428790e20a1c4d782dc99b708144c748c184fa230266cca8900060502236c29707510d6e223835a86870d0c2364b1189a62c4250cc9330d4217f450c4cd782be0f6266aca35151e1b625ebc149029a2f5a669ccad092505460528150814f029c06045d18d4a1742668c15d17cd174e42685d2999f2bf462d4ccd847e189a63acc751811086e10d8432943324cc2b8864b143128ce3cd8a32934f269c31e4ccb82ba2f621e7c6a10b4212f41e74a4d8b3e2932664c07f027926c64d8864493f727f44fd82d8998f15c4321423582b208d2662c2050329158616c89fd0ac220da4b5c15d12c625ac0fd4cc38d9a2c32245c43d11aa108a23cc4790915330636f8092945f324464f4a198c8a26c451745e99596150c56445e78bce17a44a3499d8f6a10f450c45cf944626742e74c77933a108a0a8c20b02a231da65fc38108f532466378b68991f325c48a45cf8616173a63fc87d0a8d319e21d80770331312e565810f1591306e6568d0f126a14aa02ec81516210106020805c890b2dc45bc848518cd305e627890493572dc42308ad718222bfa0ecc9ab0ef5075e0ec81d705e12fa668b887f1a31175625d85d4977f201c498439180260e425d9c013002a2fa2361c6fb022a1b0a409c1150c2a306a14cc011001e0a62244c81309110f0e1e18488932b204c4ca4483878626521a1c343090511e61a18478933f305c4cf4b6b982e32425b4cc17191d117e22f8b6a815302a45b5447f977e11fa5abcb5716d12d1e3a98b4696bf31fc49d49cd976624ea4c4cc4b1271027644d809c85cf04cc173407d8a3601f22ffc11f139917ae4c4893a89cb1d2427240a3903217fa015c0a3005515b62c9856c8af7183c40c857b1409) (q (ReplayFast.packedGroup 6 0x24cc43e861111fa27f43de82d8821f1f7c0f881ef0a3a07a449880b3014a02ac49b8bbf10061bdc1eb8d75054602d4598893916de2cc440182a3016a24e408787571449043e33a867d0d0e1a145988803054602d45868931100624e41518aad0632326449d89390cd6114c227889b100624c427b8b0b0a6e01e45f083f107ce043c0bd80d499330b6425e8d7a96df2dbc5124bf58ae617425dfc9370fbe26442048a1d0b2a1a9420c4b538eaa33da54bc6a3152d277649d84550cd50fe622483f8937b1b1c16c487585b21bcc43a49bb994e0cdc6544283927201dc21d82828fc324ec30c85da8fbf1f7c05989308fbf2cc449d839d073e2d4a3e6c83f137620ea1c7c7e113ba1f7a0d4c5690b750096012838d071e2efa0cfc3a3074e0652062c127137900960cf8025053e24da012c19f004a0a8c0f881ef0a3a07a406280a5126103165988803127624c406286850cfa02d449c866b0cd223fc3ab849b0f9a19ac091811d03522d4205ac7ef0e7602d2062cb6f018a19a449c486d900624ec3ab8b6f016a1a1433e87ef127219ac47f84550f9b2fd449947bd8dc221b20cfc19f016624c20cfc93103d21ef449c81f11a5a112c0cf87bd1272048c49880af16622faa0cfc19f015e1f3403e8c988f9b19ac5128beb11fe1d5c3e68d010afe06a43428b1899331ef449c81e91a5a2fdc49880af16622faa127c24f1931362e47f88f7084d1d0e39f874314d517d628385f48f7b1ef44984d89848e17623dec1f103de07a405986b508121cec49b81db0d4a165420c87350fde23a46028b310ff2200c261825911fe35dc05a86cf0cd610f43de4d87881225ea09cc1230271184627b89330d4623f4308825e9b0b226441a4d838d1e2a9a29ac59907ad060e3d8853503060b722abca390aad36062b4859a9aab0a4449b49c3938616ba321cab90de61f8231dc36b1aa909c60108023126e0a4424b82710802256a0e8c64303a218ea22cc64508b218f24ccc8ff11e626626bfc355150d35f6612893299d312c417d489d87d633a2134c89d04d1030618483510181167607286f30b3935ee151859c8b67046c08b8a910b6612ca39ac4bb0bc2128a1bac227080a0dd22f7c7350bde307a6bcc94f143935de47f84269aeb253c1eb4d2989f623f46944d739276114c213492d89f6200c351851b0a6d083e107892c9ae325440018a3c9adf226c37b4d3591fe23dc3354875966e2c32133c9330b1a13cc47e857d04ce295416e89f90dbe21d2143c93311fa0a1a5adc0771a691ca644c8b5a8e4b1c944e887289adb0e7c2634d6b8fde338a6b4c25b06760c92682c931040e036a5d5c9330b1223dc59e46f18de22eaa0e0c2290d560702423c84705b9030605f80c0995f24d4647cc8f195d33b614f8b4a941301dc0ca8c0d087623222cec59d141131de49d8c77084929364fe8a4c8b37166c2d84ca3840a07fa5a6c8ff0a790e661cc83d696970c2c57f42318462012c0c24a8b84262a2a275c4e109d6255256ac20715a929ae651893a83a709040e9863c942704bc08f85e893b71ba453589329303206c1c5841511aa1b543a383b1113220dc26e856b040e0652480c2d9097a284a22fc45f169602a41de8b2713022d3222ec9331202117222dc9db12710b861708936874b03b422d41d983b224e2149c3a5052530ee0898cec96c724ec1858420961b205c5864a2b8d1e28aa5a2c29f1689086e1b5821a8b9f173c49d46a7914a1a9a500c73d187526c650089388723003c1c8466b927619ac210489f96c624ca33cc6791275020e18880828f7324cc4d886428e83227c3dc465d9a0a24e2046c65d01190db63a0836c8d8703bc3614a3d947a329a5e4cbc91275359e25a80d697972f2c16c497b87ae25ec1ef48b1887a22c42114d658ab620e26b1c81511ae27fa104c3eb07bd021e10480868927124c6568caf127e321c48a4c1f914622a2141c283127122d640a8bc882ff1a9425d853502fe128a22cc459116a10820f2c1e503d6307a559cab305b92a3647e8a8c9ac30c8c4a84d5f908a1e1a6aecaab05b9356e57b83d69ab315ac09085508f2323cc3c84d57866e19ea04dc93900ee0c9c19581010136027a1adc93100720d6a6aac3f117a1354e0378194947b32a41a08a3c908f15945704517897a145c4234d4d927209744b9428384a20c9a140c28105061c9a285c615045208942bb850a9a971e841974d4984a20e6a468c8d11275351e28f876a9a8b16545f04d438ad2235c1574aeb9276244c3a988d191a2278c575427d84fa24ea6a0c8d711852ede5db82d6810701b40414d3f8ad2235c41e4d3d8abe13a235dc2050d7534ee44d83d89a7310f446b84229a6f16641ec4bdd840e10ec5ee4d35887604023d5c7a30f56251a699c0ef01ca03b40c54d3188b223dc2104b0d8d962c324f0c40913c134be3c7850905b109be49f8c86849b0934137429385262ee23e8c9390fde235444c8a0113121f42696c077126128ae10c8a2b032934ae12b82d09a53200c2814d27892e0b8a691c6d704aa226441b4cc58432066217bc2f70395324e03c8100982315ac6624b9584262f725adc56916b52c0e3a98b02956f253c55b4b7b945a0b72557c8d713171d4c557486990fe2c5a27fc409080215e4434445b8af22932092c2130eda027c092874c820b24c40398361020a) (ReplayFast.packedGroup 6 0x1a2a64cc819193133de1478cf698b7056462d48b5916a24ea275c51509d5176e2ed893a83df23540f7428986b20a22348c8e30d21314e4798d768c77085c31d459d81da167206ec0dd1261161607785848ecf1d9c49d4b5390062d4a39ec73d18a5369e25d853a8e3b2c2c43a45b18e3e1c742d84da5966e34026d1c56913f21b5447288408353165454881a89b431bec3a88b0c894b129434e45bb9522158c2dd4d818d1e360258fc987163d2dbe1058b6e9b3f2ef41e14b1f963e0f0a6cec933170e1ba44c64d9b870223c26ccc933170e1ba420b465192662e14328841680e703ec03980e088c313ec47e86a883c723a4602419b885e078c0cd40d388c2034a6cbc56b1805365649882a701b52d161f98b4491f7004c47d4ce795e2053c251439b80ce0e6a494c07708762c22069cce71251034625380d101a5364e204889c9b23132426587589b1f1b5c5db4641832608843204be5925e2f926c6c0210032081c3b68071128135ee6058a849acb24ec61dc49b144925fe57b8b2c8b4725fc1ef85a3081229522c2c1150b0a30ea6b0c8030eb1356625a803b0b612efe5df893a9a9b13ec401878696a3049c3b68b50991f1ba456b4aa9990e24bc64749d1814a2aa22ffc8d7102a358c16e89d10bfd157625e86a50a7510761328cd485f301dc20e42e9926e0be4174455785b215742ab4c1988760e5421449059832313c4824d1580ee040267bc359014d2ea65d48938998324e41b38d4c997705b4372474592661aac2bb8744996f200c1b749c3938616d2652c55f13721b2c16c4c9990fa3592577c93100ee0d9c1038aee98b70e7c5ac4a278f66289a2e9c8450ba5309603b880c984723dc2c488be980f22643e54c0181de039444c84b10b352f4610c868f03f12f2e47f88f30cd505361bb80bf06160d320a4c14d0292128a32cc659039a24ca5e3c93b072a27725dfc39513b92b3e6278937132e266c620867091f3326c5678c8a90131a9448888f91011281e1fe8a06901322944044ba986ce0a0a5c9c2f905ed135625d84d496df05740fa4b4582be0f6a590cb3912960b3a58fc3f7177905160a2814d0b691d8639d8757127210ec21244eb8ec213aa13cc27902f92ac6611848c94ef358451e49f392720c444f94997932e313c62d4a0d8aee2e0a4f8c8fd1982144243dc4071ae911ee238847a866b24e4039833506c20cb23e6c6d110f61f32167cb4116a90b261bb8936857f0b3c15f82c9128d092e14a824a92b3102429a46f580ee066463386f48bb720542ed409980da256202fc05f094e026419249d591fe2f6c2ee84a293a701e459047df91e61cfc46546d9843a089c4a245cd8812275229bc20703f111ae49c873b0db1116635584fb08b1105e5c98ba887ff1a7c358894687bb15c45e3436f8d5611aa19bc7490ac10a261b389390fee1d1c3f141ef887a301c19341e9880e0a444e94185852227520bfc36517a105d62b58b1f13c620ea0b2c8150da2102c53b856b082d04ee4fc89711975043e27e8516804b00940528930804b04ec3ef8025148e24da05ac4c306de0b72012c13b0fbe07c40128923080e24da030c91317a900963ef813b126e00944c88a1c804b24c40f887df07ba226c28e81ef004a043c09d81e900c224cc5348b31100602d449c8937015635d418c813713e215ac3528165097e12f40c28b370b9217340ba8d010cea16da0b2c8030f6214c427b893313e215ac18c889b0cd623fc401853b02ca060c5068289156220d43ab817e82cb05942b5889b0da2102c39384b113f9059616e81650e4e1b2c480417f887a108a09dc9310166029440180ab015e0ffc49d80611266043c3ef802503e2147409d84cf13ba1d5c49c8537126d04ee40189371ade05fc11c8c0104721a9433588ff066e340409d8687177e2d145b786e11795300649c87491a0d05fe5568d010d0e05fc6008319103235d45f58409127223a46524c01955a340433a8931127630043358bdd17d623fc09d8d589803200c49c8d0709862e825dfc6fd158104ee3528bbf10061ec4278813b0c4e2cdc11f8500977f1e3c5b7c803168a1b7c37082dd05b213dc5554b4590062d4c4fd4aad8e760cdc49c43ff955a24c2142c6df050a29cc1ff4aad81662cc2546c33304ae0c923d5cb590242300219bc7530eae2892003cca719520cdc00387aa80c30184052893080c3018449c873b021e147435184fb10062aac261867a8a6f2d1437240618a6e01844b4423d89f61a8c11e45378fbe34d4087851d0a6e1d4c51180a51261288e35184fb1a2921b614f86e48f7b13ec401850c8c23200c54645378fbe34d428e89dd0a6e1b7c49880a510062d4c677857d172212f44fe45378fbe19ac0d7893b1a6a0184087851d03d214dc05289308a6f1a8c27d8803155624c4633857d0a230b7451d84f30c8d08f64968803047a357212fc1af18cd01862888939126e1f7c0f8806111fa097a030c73b0d021a143ef81f10a3a01841eb8a1d18a610246128b748a23184c34287df03e2147469a8a2514461d5c49b825f10061f7212fc61312760a8c1eb8a1d0dca10244e7410f821e24da0bdc9330d4613ec12f410f9262043c499817b0c1e32da0bdc7df03e207a428e81ef021e02cc0528933100633bc27d86a3097a15c459b8511127605ec37282a3168a24e44368a2482f7))) (q (q (ReplayFast.packedGroup 6 0x34a25a8c43d17752d0613a8b52819b033453bc37117e129462bb8b3686c72ae44a642ef85de0d8c16845af82ae29042d7426b957209aa51dc6e31a99217e0b3885e85170a2c19cc33306722512449c915091d17d62fa88931239061e0c382ce8beb17dc2b185f5093127a63fd8478934b33f44d2448f995a123a295c52b13d127be2958d10912b22544f449a5912a34424c6cca11965261e64f89a4930b26144c644818902261a005c00b130d25de4c2898692eb353c4f749559a9e25da3fdcd4f12e91ee66a889ee8ee335444bb47619aa225d2393c07912a91b16489893a89cf139c49c45f380362d420d4c68f035117464228b788b931e542e845bb826616ea134c3eb04d1125624a893881cb039439342f797260bda2cec7530ec113ae2b285f2871318342754139871204e2291c5230b3917165b4893685db27e45a082dc846319dc4d1410382060cba0a8c9330bfa1ee2025c04b0ff605420aac2ed1a5505464998151100605543b8415182a2012a09bc7ef0d89012e34785690096165424c85c50d1e15a460082391b421814290811080971a3c2b48c01113226d4489893b154e16542e484b5093217942e289370472368416c8307197a059c4d78407009608c409b8d79129e0e7459149af9006304a444cd1714ed1dc628d8cee888b1dc464343e987d21114107c36b041d22160058d9c89df28ec27742df910a0b7c2068888906b26bc41a44ed98ae2b5a1f8c90d09d9086e1f8821a846f1b544728a71046e29445bd45f38aea17ca6dec3b11271317e24386911a32317a6ddcb9d0cb22e6a68cc0230042038a68bc11702323022348c12f02663022303c0190036038a11bc3d714e21ad440d87cc8117022c11b4467897a119a276c7f50d21058627684e10c0d053e0b0814f0e41222668b8d19110a222c444853e9b732ad42434c8f88f61cdc64742238fde11aa0aac1550d1e22642b485c882ab05544e282231261322e22784288d8b1cec6b0436986d21b12111c223041600940ff4b418da22102525c9051915205e5a088168f73292c3dc47fb804a1fea5c7cb87171e24ca6dbc8e50d9a26e255fc223004a07fa304c60912262aba2e4c5c9157d33964a48ce49b6b321c648416989a605a2638cc6115f9310e49c836700da36d25b4cccf16d10cfe653833f19512e366218b8c971f25245c74c35929230d23cfc79f0f112de6421854690e7297c439446596f231c2098c13108c92e365dc8b8c924b206c69c485f872a24921f6c38b07d9199e3338d2510bd281640c8a049b6b24e412e8437064d36ce08c811f026617fa6d8c02517612e5e3fb83550fcd232e39f88ca8d9324cc5c386e9172d161637d86c90b092c0e3648b0296d332445688b689b571ba45ae4da9914617625c7cb8f15531ba44ae4935955224d26c0c73b0d392c1e44c8be115222c1c16e4a278e6a301224ac07709290566009800f02b2289a328c65116e20fda5d3cc43174d0e9608480ed13fa0e925f2ca9105ba12cc4e1485990b224e25b9c68f16e5240e622890295532f945544d7f9006146c3518bf285bf345c4448d1881c7038c49b40f781ee0b7a6bec94b197e1cda62bc94b0e6d2e365b48c4f18ad018628d806096af10241ef4b5582ba08140ff46c58de61b1416c4a758d4a165412c48e384321a3c0fa4209870e1004148820887c30e2c1f048978ad2238c44b8c02930711045c642218326088431f447188e22d545ab898308f5179e21e88d70849139e43e89f90986139c2f34a5d80ee35fa438c6d114e9216e3748cd690b30d544b94855865600e4579481796aa061c1c047ff8ffe1fb43f44777913229722f3c93911ca1dda2e8c7990bce21c2231c5a10ba10ac640b881908c62ae415888151036215442d885916a5215627d893313ba24e4683446388c60a7c49b472791323602231c463080224da231c727060e205449d881b07ae118c1898af688c70ac439388151276206c27c893308aa118a393c9fd1036215429a872690ab100449b472790aa206c2018d7d102a24ec40d845508420c4c18a8d5b080224da158cdab126624dc6d4885b10b2205440d82b105460a4440a885b10b2206c3938a250eae3532393c89910b6216449c8d6b09622d4c4fe42b1927624dc65d83d702d6359449c880313b10a6e14d82b10e4d36be01281fe9b5b126c60c430196a627f217bc2f706021db217ecbbd159d0bde17b82fc9b5736ac42d8859100627623d7c7af152136ae40a881b13ba24e260cc45518311dce23d87368483088412087729b0312c46c0472b8daa1fbc3954da9880224da6cfc6590b21335e5c287368ca70fcc66b45f390fa17cc32946578f2a247432b85f30b2133964998b870dd231c65c78ba487030e045aa8b57130632fa62ecd9b16412dae593894b19c92c7e4c28b1e891b1204246898715ea367a5b4cc7116d12bf66388b6a933f31c44cf499795fa265a5dccafd18b919c63388996974f19c462e447f974e11fa5becba71771117e22f8b7c96ff117c5bf400b88be002a054c0a916f912360548b7e890302a4005437f86fe1232238c471090123c623888f087030e042404da3913610241ef4d779132368a2ddc11f0b75030614780c09847308c49d4557986e155a3b0c7611275329665288389ad335a449c49018a2624021d2c11507491a6e2ca869b0d1a) (ReplayFast.packedGroup 6 0x2a945548487174e2e346e3442b927622642b4838b195e33ec49d89c50cd20c441878af7071610dc6298d730eae0fa40258caf164e0ef45908aa508561d9464b8dd3113215a44a58c3919722ce43c789370dee0f8c6258dd51006368444c85690fde1b54602811b09661784516838317ca2c642da87d5014a31e451c4dd5990e13bc11c8be51baa21d267dc93911ca1fbc39d8cfb0d3a164c547c4b3151d375636f8b5289df2efc684888516fe2bd44ca847b19ca19c45c38bb1165a2e3c6858225067e2e3455a8a49090e2e8c67f880509dd374e6e8811b1ba6374436888990ad22efc47e89371baa24ec47e8669071625fc51487570f7a2f926eac2851806206c69c87570f79374e49c88e51b031fbc6c04dd191320b7454884b303522c64052851f0d562dea67dc9390e9226c43f786d519f52c6644c856909c62a9c2da859911c529464998b1914a21ef2645c95d09c63132277c9e719361ee45bb847918d213ba519c8e50fde1b545194b03847232f40728874952b2dcc0528225147e2f442cc8a9489b717742b185730cca2a542f688a309b5129653f88ff17961292542c5090e761fbc6998c8b0a121cec3f78d33150a2c0c6974c8b8c1a322a4bfc93b071619a43358311061e06e44bf44e589ca1aac401873b11fa29fc5b48a390e69373e39a82dc9a4b19c46924dcd90060964278867b0a061e8411f87a90b5a189c2ec8579157136e63de8b9c937705ac57b894f000209545a08d2e867f26ec19f86d88c6b239c6dc413982722f8a0acc20b02ba28a40ac81f5071a201a301c603045208945b4846109f6200c55c8aab0c69305e60b81f4989b317459c8b27129632fc6264955974625e44aa47d192721d1c5e186f30fa111a628f84689b972ad45938cbf1b9518063a386009b97252c39b4dc99276235c0fb4a97927623dc54b4d219922313c532463591ee18d46904daf840a05746d789168fd7267c4bc8c0f0fd625523adc93b0c1a1d6c4614d259a1e2e346924dc799fe240c6e343dd90fa0f726e3c98d133e2de26e2c38b175937061ca84cf0802327a396c6f30e59263e102815d131d2e4e57b81f492ab2cbc44a895489db34241048cf88283050427649e982822b5a477c677193629244bc8b7719a626944774955988a25545c948ef8eca27a21a1cc6913d625d46e08342801323bc00449e98a5627a26e1cc6913d625d423c8dc18ff636fe3b28c4493d325d462289e89b3b1d9468d4d5f92962df268fcd0f1a3d35061238d3b08c627f42fc4d2594922de268fca2f16f134765978c4480172dfc0054d1188be002a5bfc18716fd335e40b8b7e8caf159432b4b7d986a2aa466b8b7c8283346430381408927325c2494cfd9492263449f8cfc892731844c68c9b09251a9e40086a69567297c5594aaf9b422aba190c321190d342e33b8b8d12962e3a67fc90314952b7627e8502876f0e9c1db8422929324fc4a4488395ba2f6a332c665110616424d4cc0f1043313c54145ed904226a420c45c9898617b42e44cfd990e303a5bccba3100a279c3dc8b7908f1267e64b899e98df30d423f457796ea15da5bccb2f09df31143b043f9822e13ba1b2c11b02662de210ac365042a0fe22d3c93b01da169a0c3c8f1030e2fca40bcc5d1b36205a463cd1f118d255668e89548ee334743b84c459a3a231a5dcccff1a15259e67e896695fb31145dc47b99a4a1ee24bacd2512e920b6692882c930f31bc4c3499f933e261a33bc677130d268663789a09347267c4d04949933e268a495c949125524164828afc991b24146464c6198c232321fdc3fb126d32be5148936973b17f46574007867e001a2f9c0230be50a6e47e829a97372e6c49d4b4d88023442077c8f31699039607780e4816f05ac57b80b711f515de2bb82d891d724ec46688eb11910a2e12b828a952f24ec3018d40917f04845ce47af897a0dba35bc5df0bc61eba0fbc93b102a07da2bbc5770d6d192e49d864b117d0e1e200838712f524be49d88f3102a235439f86788efb21843c3464b93c623122bac93911aa1df2137cb7704de24ba277c12f0c0613ba14dc5fd0c9615d454b428185360a04373489f966e154a326c93309e6193444f4caf91fa15f4350851099172c0c60544ef8afa1aac27747eb931a2e8a216c3fd07c60f7a106c9450fd608321a9c42d089e1092106c353041a10ca644c42d191524be4978cae931b32244c64d518dc22e0a53cc1af1709196632c8a789a9f24cc30989689a57223c2f74d298dca24da688c409182926ae593894b1355141e283891c86a30c241a8834c99df048c08e4b9d834e25825cdc38b084524f63a988f711e91d163a289329113181c44443b597362e7449e8a890cbe0ed202bc05705b5169e08486150b4d32ce57b894f0d6932b65a982d8994313c43134c9f853e0c541898d5a8e8b18543a2477396721dca42dc16d11b111fe5d2885b08fd1dce593894b0ee5315e0b58398818705b406181f290e720544394c17861e0c4457b45598ab20b624f7ccff13dd30063648c3c90531d9444a48279052209a4f9c9f309810f1e10283c697e723c45904bbb96fe2bd2507c2f3141d2e4e3fd847889570e741cf880709552dee4018bf296f3200c39d8c1683b31cec0ec440d881a0b720c3c18708e1012e02583931389210e4218d5e955f302c5574b698ea2)) (q (ReplayFast.packedGroup 6 0x321c49c893b1762054465c804b1672252c4e285bb126e0a4445382cb19f2226464b833f10360e741cf87cd100e2dbc59383bd154a2c845bf800b08f624ac5de83c305aa36843c783dd0aae37443aa84e109e90b565c38b8f132e2f8c2cc8af70956020c55a861f0bd2254416a433f8096054449c82910596325c67c894b176232e459c8c27164e0ef45528b2116fe11ec4958bbd067e19ac0dc8b2d02da05ac6b2433f970e2e3c19f816d02d6359219fcbb100160f0c4cb893b184e2c9c49c866b089e114c45382910b76321c49183d9165a0ff41f78225067e312c55a82d59a1e121c2778afd145d0b2e49d838b0cd20c3c1888af7175909fe1d8827f126e0544148893b07161cec1f587ef009605641ef8d37081217b423488030fca129439a84ab04520b5434f852905962f442fa850084ff1cec13f456792760e2c1f586f702da05ac24d866884ff1fbc23941618cc617ba0a8c27f02a205843a482390de505860a889390fde058439d847284ff159c0b0827e8acf054449c873b02c2159c3158b6e8acf27140a881b192720ec439d8da10e9223942b48899136206c451c8a8f098512ae25985e1136e2a3a21bccbf16f905460a8816104fd0dee28f8b2884ff1e3c557415182a216ec13f802502c2368411c85210222082c68088031b4a12f43aa86430dfa16844b6837a8223368411c852107e203942ca868f11322cdc3028cfb132610dc4a68111160e04d42de84c4886f03944c9868f0c0a170c345415184fe24ec0b081510ace2c0c13f4151926623f42fe88d30afa1a9c65e86a1143236841f882390b3e1bcc43a8521192a0e3c257862d0c521fb45ce81510da2223c6014363854634a213fc93b02c209fc21b838b08461d5c401894d0a3e18721a0c80306c509fe49b893b02c209fc5b7815d0a3e12ac4018aad129909fe0258161127627142dd8d090eca368467c8bb1187232e459c8b27129622641d8878f077a0b3c6438b7f001611ec241892b177a19c44018341014a02ac28f80af156a25343f987550eae2cdc13f8d3919321f342ab85e9170e30121a0cb2700962ce423d83bd12960b3c5d88341171e081c28281f50372216a1a0c04b167230e4593894b1762002c24183bd059e2dfc23d892b177a19c42dd8d09171a325c33b8d2509de329c65483410f5a31d467e8c4f150518ae28f8b248c3b24ec1038c17144914b6605852c8b7724ec1ca89dc8b2321dc69545619b42158449b88751ade0c6411c839d0a49043e401830706f2043c43a4567871632ba277cd090eca2de21f3c68509c50e464998cb70e8a2ae211ec803126608f43d78a50860329544f8421b9762322a0d4c32f039e1e220b0c161043636cc0b081a90436235c4ef85dd023e046444c8569102a15cc4798da113f216441c885dd0ad2047c08c89f90ae6164433088d71132205442086651b421424487890913be244c45c84ef100624dc6978ab902b213dc5858c790cf618ac1628aa70602251a1c8c8c30eb6302c30e8a39096216ea180c70f183d086e02581610f1e0e44099811f076224e430f881b043627f45e5862f14e9086e0d4893b07220ec449c881b0cd6113c2298bcb103230e40258b3902c217742b388851762120c5df8c4f126e342464b8c8719f22a041918cb90f1e0c044fe8b3710a613dc2f6867b0b321bdc5968225043a2ad466b8af5177a19c4532871d04360f9c5c5833f1a3d1c7661c804b167222142418cd715ea2ef43388b8719ca3014653833b149d18be4298b528c3f17742b4811f023227e42b985910f1e22644ff861f0c5e15b438e44ef856e2a521c8c1a902c206c608f8119113215cc4bf893b0716012c2ee86690cd60c3c1888af7126e337c37b8b7307662cb411481b107222d7c659894f100e102458c84ef0aa925fe49c87490fde1b546bb86af13f913be25a8c30835305842ee8567126505860b081a91b420f8e1c48d2e83530584489890f121206a41f1442b880235d21f1c8d7113215a440a8da115c234fc25985e11632029428f88031a5e25c463c41a983520582149c8f70f7906a646b8913113215a440a8da105da12cc2f08b19126e029428f81590b6a200c697859909ee2cb41148aaa82c3271465c81a9022e04bc50982930352284c0978117138a24ec025894b187232e459c87650716325c5198939190e0fa43348757061e0c4457b8161173a25fa0b0c93714521bdc59383e3077a2a9459084ef136a08e40728160852733e451989511272321c64b842b12762efc3b28d0912a2012c4a58c3916722e745d88d73073a0e7c4038b6f164e0ef45528b2116fe002c23d848312562ef46928293156a020c5b04d738cd606e4596816d02d63592215c42b136a08e43c78cfa8857012c59c8885197228cc49c8c87177e325c3b28d091426252c61c8bb10906339415b8ab518ba335c57a8aa5177a2c042154cfb966e0582672cc3916722214241894b164e0ef45908b7f08f62bd4672842b971e34920b0c16110e906a62158d73085622642b481a90dbe102c40d8bcb060106a621589c5177e0ec46438da10eca342467c804b1672374c4428b87113230e465c82dd152212cc0d48b191762029428f8483156a200c2f48cd715ea2ef43388c0502ba2cb41148aab19f61cd26b9c3b112710c063c7830099f713dc51c4c05929630e459c8b27189a) (ReplayFast.packedGroup 6 0x15a414f84c304fe1d2c18a831314fe140457b84f105ba0e8468988571a8109fe39d88e914fe0b7447f83a1084105360058937053e01f4025806d0b2a050c059835518660c2c0a68abd047215a440586a50e6a202428d8b7307e222642ab82dd0276102c492852884d304cc6a285ed08ce206c6d1407d80fa01b2125c5950d4a289a0a1c93b00fa01b6005806d17b102661a9893a80db002c499827f016624ec50d893702da05ac26383891b7a325c0b5816d00961664499800b04fe24ec49b8dc11a120a7c0598a1b17622ce45b78b27077a252c1678bbb177a123411e8c33156a33e41d88cbf05aa15a444c8765190e265c5478aa5028622642b4800b016605b40b584c7053e2af41b883b1047a200c1aa8375049609a440d87f30c3e102c03680991a0a13f42a186270fa619ec376832d068a0ca20a1cc391a162e346278a830286263464d847513ce1ee423c8761188a2cbc6698ca7195225443d18300871324ec1ba829f01662e6c1c58541086210b453b8944868b1b5c1df43018bda229426d427f801624dc0598b6f03ce081c0fa41e78a121e3c0f38939100623cc3a98599060205ac0b6800b01660c2413f830701322b746974301860222641c484ab1ac5079e2c281e684ff05b43d989ba84d30f7c64483fd14b610cc4a2424b87a63224415423d86122bfa0ddc5970b2625f20a1cab5170e24cc6078c5f1495002e00586090285056654882590dde08a40dd41458a7e10320a1c9c5001623cc3a9815902a2092c1a289370522012c40a8143014a13d40418a3f15b21fcc2cc816b15ee086424d8251051a09d44df8b1310fa200c3c38a5f0a5e12920a1c00b047a235c1a288f302b214243a98151049615a449b829110060f6c44d82691842051411e800b02b220541258937068a0f6c44d8d4302a2235c50a880311e6012c28487530ad20c1c055837909fa140c33d878710862ae451c82d9109e21343138143097a175c11f86dc828b051457b827f001e2f8a13fc151126e0d1411e8af70522002c40a87f3048e002413f41458dae00041ce806704ea2d4c5598a3905b217840a2826a82870024401881511ae23cc28487530e6a373412c88730d32242427886e10aa2050c29643db801623cc0a8829107b6002c183830087b70f6c1ce825100ce09d45a9830087b72bdc005881502a20a441ed8409001209fa11ec3450496054449b829107162eb40b6816b0936002c47983e3188608f21f1c16d02d6126c1c5800b13750b1e5328a83058d0d160058dc90c1a0c066d08d2e85970b7c650888a858f325c6388cfd133e25520c2c8910bc616d20acc151126e06140ac815100162054204800904ff1ca4365871111ae15a41f188710e520d1441c85ff15221c6c4b884d4849724e412583b084a71aac1ee8dce8497002c40a8151126e082412588f31655092e025800b102a14242b489390e8e236c3a4878f0fde285c1a287771aee226436a86f313f62a4443c887709761cc41ff85d2847b002c54241e79af60b62088c27f1879043e03382530495039624880d993de2ee44f588c7105a11e46ce86668017002c352851b059624ec0a880d90b760e5449985fd126e113450c84fb0cd634d411e845681b324ec0058151059624dc11c8025060211f406c80e5021e24ec1c5881b1006012c00585950d4a1cd40a885690d1e08e428d87f305d60a6444c8b37097e103c2e8884b0f6220ec27b89bd05b9039649d80d90716206c180800b059608e401280e50096002c2ca85ed10062024352873502a215a411c851b05d60a6459b84bf094614ec42587b114c6178c27b89f905ba0b6436f878b0d8e1e1444b88df058e1be2072c7f3021d03660a8893b00160b2c49b829104722714180847d0a361a942ca88030ad21a3c01283670cd6114c22780e516ae091c6d183ef07ca079c6ac89930b8e271c06c40e58096002c2ca86a50bda0c040a8893b059624dc11c847d0a3615a4088890d01c911f6012820b0076309c23e880305d60a6425f884b08a111f624e87f288a313dc43a4301859627140a8893709ea158a14dc8090b2a1a9439a868f0bfa0a6c23084fb173a0c0423e86490c9e1b7c451890d0f3e251a226c93b051a02941b38395052210042ca843f0dca356c52c866b07de0f94347856903ce01b46ac8451089a03fe07f80e081cb08e434785951132360c07284990b622a3c2ab870d0e361c5c59b84a513f21d6436f86f90f4a04d22b1c93b01061fcc5b0801717d5155e0728cfa860316542fe86a107ba0c02294c6d11b0913d6023829889df24ec1c58bad0cd20c3c57b44e1964e35f2165c93b126e054416584090522227449c83b088cf16543528735047227e45488db708ce128a165c04b0016165435283370096002c2ca84191272239416543018afa0c02252c2dd1522339a243cd0f145e13ba1e1cb1b16ad0cfe39d88e8866f17842ea42f389e618f216acb871266313455442cb9b0224e2020c0fd006e0bcc020427f976217a431a41d98eca3112005c15100161c1c37d86fd0e1624ec0ec838b04fe0e7c1ce880710361c344e2856916de154441b88e317a205b457b849b06f206d42f341d9926e0b54005893702a2309c386870b0e121c1c15183eb1a6e12ac165856703b10b561d8833f138907660ec89388597158c60e427f9272239419b400b84fe))))) (q (q (q (ReplayFast.packedGroup 6 0x2f642cc8505043e08b449b8cf719da0a7c0538189069e0a9c1c58a6b12721cfc1bb8a6d060a081c134858f085a13f45f8844d1022066c4a08af7024e01e41278b151119062649c829f071629ac47b88b10c2e22f430a86f304aa2cac2be82dd14fa06244508b5684ab0a9c49c829f0716100425086d508b50466015838b023224dc676848b12710466015800b071629ac0b489330c2623dc05f8bc50872081c2338595054a04646768936823305a4499802b00160e2c53588f70c262d942338595017e2f1421c820712721cfc3a08937053e244c12a8119023612cc236847d0966178449986130e7e16543b48af10ce62cd45f68b1088fb13740ca856b17ca143c4a18da30d1a1ab448e446d823604643bc8079032a15ac5f2889b0b45095649c87ef16ca24cc12a846b0d9e196466382dc854b319c4a08acd070a24e403c806b02461cfc3a08779054a1e6c3cc87950f2e2a4424c868d08da295c261446d8b2a12cc54789430b72368c265863088cf00ac005838b14d6081c5458a6f12721b5439f84dc84ab1e5c4998659198e130a0b4c02b1956239c21c8b9b16c233ac28d825502d2244c3f784b680570c4c18a8af70055119649c8c7501c61e6c51a877b087a324a110cb71164e0ef44a582cf044211ec61a422196e2117c59383bd12960b3c1fb847b08fd074626e8a871ad5011e3b98c72805700ac4368936805700ac14f89368057254c49980bf139608ac5ec857d005608a40238bd9023e04cc1cf859515223622023c00f1ada24cc47e857d061624e418b82470b2a024c52a86df098630ac16e87bb04421ed2015c30b12720c5418984c703a20a9449b804700562c8c25a88990fde338a0e8c0bf139608ac4a9893304522f641858939062e0a8c23284390d6a0e2c6c584090b2a2d0c0e88625126d074649989cf0afa29540e887c917b5119615184c705d6254c4998bd9061624e418a831706260b242be8cbd13fa23f449b804700562c8c171859511321f2c25a86d50fde15dc39086e115ce1ce222bc93308aa09343c1416980021f3c3e487d90fae23cc474824b02661bf40f385950b521d0453a869b114624745d081690de5113e0598505143629dc36c444d80fe02c405e8944886f1e3c43a40438dd22dc45d888e7177a2ad402185c486db24cc3748b8716e2366c0548d9906d910ce28f851b03f10e66200839888630f74410440f881e05ac5ec893b1272235418c820703ea147c0fb842b9272341c0c687b6883b1b5c58b440f925e24e2206c8990e6a2b6a1fccbc108550fc600589308087205c5ae403d807a010c4af43e3961e0b5a1eec3811672252c21b436d870211921aec35d06aa0db449c42559272095442c43db972e035a1d8c15d153e34ec49c87ef06d90e8648989d087132ad45b88b7d12ba2c041c3cdbb0add0dd646a889906db1b5420e435396e2366c0548c5d07ee2ce4593894b197e31ba1a2c471146e002c5b84301926e2e341488c3885ab08a435081f8853724e41aa8494842f01dc10b8449033106e66488c0f037109fe0b683d302d630ea134c229044a2b920dcc99f131a06e2129cc5904a506de23a81b684a731c462089048473268456889a2846f29245d18b2f188a1d8423c877113ce25e44cf8ad1130d083659c84e081472e345418a49181e2e8c64d8b77014506de4f38cd3036d080e6278c5483ff0e7c41241e792221a9a051c80518d214ac05141b992f22e8c4f381b7965e028e3dc80a2836320b43338478814731143b0847881333164036ccff1882303a031c54715662102025c2031851002e00583dd00d9002e49b800b00c6079c49d829f169624e439d806d11fa012c04c80a30d821fbc0d881b70bfa1a842ca864d14aa30fa0dbc00b01462f620d8c1e71276018c04c800b126e028c14f804b0d822d2c49c873b00da23f461686a10b2a29546dc40a383ce24ec031800b02da05ac04c838b098e337449d4099801624dc14f8b4b12720ec2031c1e71276002c49b829f138a018c0ae8a07141633440d883b11271018e025806d03fe002c05981e71276012c05188e30ad2271449b8dc106ea01b427d86ab11fa15f414f8355061602641a6880305362da41b881f303ea06e40db8a5b16c6018c1fe881b139a29c45c882eb0b5e30dc28841ff89ca24e2051c06d00961aac2cc80a30e6a1aac47e880316d22ae43d7889e83cf079c03683f90ea623f440a878b05ba012c00580b30ea601b44e286ab0e6a14242ca85990c0607ca0f3c04b00da002c49b8753053e10040ff83870d6a079a0ffc3f9053e0ac454b8a430dca226c2cc8d4304a50536530858a828713cc117407d81ce0382036c04b028624cc03e893714160534036800b02ba0a7c50381b112721b5449c836d11ca08e46d0851b0e761fbc51985610de6167c11b84af08122fd434e41b180160a7c10580b302ba07fc113821d06162af43048371013208320a6c06d009601f40a18937141608e40058933041602cc0ae81ff04520adc236881b08fa24e436a893911ca16544dc87350e76139a03ec93300fa05340d8814d1272002c49b829f009601b42ca814304d227841c58bad0e7605b40b584c71332078a134c14d1272050c49b807d04d201b20f1c6a50e6a17b40f1426980160a7c0258269100609fa134c68f0b2a047c134427f86da1654352873511ca) (q (ReplayFast.packedGroup 6 0x441fc887b080a342459c8765102a344422f880311e62d34241808f156a31741fb8bbd0ce202540f0814b189e31ac005807716e2082c5d886e9101a08045c582c712ba28dc5c386371985025600581f7087a05e45fd408f82ba02940fe83e712d100d6489898f00020954130881b073a023c04a8011002a2f0449b8035015a1fdc4ef8001126634cc2c48968815b000412a826110360e740478095002200545e08937006a24cc47b815d041607bc26c858903c212f465b40359226057450387651a1232e431d800b00ee2dc41058cf91762277c374895315be1aec0fa8247156a2ce417f836118ba117c0f788f307ee2c7c26c8bbd189e2b3c01a86fd0b122e1c51b895d04ca30e4163403586c201dc10584690fde0cb419a8333015a00d416d426587e600ec1774261922605745f34255871a2a7a123c80d0db2245a119c01517c508be6388d090eca1faa10dc51f0a3607d20f0c51f0d1207d20e9c939190a24fc243414d92661d4c27d814c83a308a43518b2c829708a43528b2c8233147c28d8356822b059c55f8ade80b30cac01c805915e5022e499811514190216518890080ab01fc0d18055010a022c119405b981e050404c402b9262002c10380b3005624e4185843b06aa319c03b8b5b0de20a6c02d8854805724dc01583950802327c0158395045e052c12a802b072a122c44c822f1832133408c811f15b5052e499814b1266095401583950916226436a81d303a21b54132893311ee22f413441d1884223fc27d8260829734c40a5873f005608bc1ca848b0daa173c2618222836f24cc27d82e10a2e161a0a5c4fb1006130c3c641198daa130c111407b8f962262015c93100562f3408c8255126e0a7c117807b06260c5c18a8af711d22f64401814b036e08bc49b829f04aa24c4005802b179a046403d8317062a0c4c57b8bd91006052c47480b30fe6104c01681e1113106de12381b703a107864fc87cb08de21720dbc8991a1a314a0a5c81b048e17b42618a7f1742215c23189fc80f724c40158bcd023208bc0e9807b1036205439d842111d2200c47f89d514fe12f420c862f13f901ee4988255126e0a7c11780b3180e01ec1ac834d0296202c623407b84aa301c4988937053e08bc05981b700f6202c2618ba0836f0954117814b980e226439d843711d2272203dcc07157a052c50888ff050a200c39d807a829722643f786d50bf207843e78a34805724dc498802b03b62b1a015c93311fa00ac27d893f192e0a9440d8b8504aa1d946848cf9126e313c11781d3156a366c498800b16e202a42408207016631742be83f7146e18f45c88a8903122e946338489159e321468781b7097a200c3d78a9302962a7416e41b79006366c0548c5d07ee2e1451b8ba512d224cc2be88fd127e325c59f86e1170616245d88ccb043608342e28ad71492026464d81b6854b2e1449982550eca342467c8937053e313c11781d300562ad46cd893100162dc40548481040e325c49f84fb11fa0a9462e857d12d20fdc51b863d054e05742cc8353041a12245678803167e1b7c3708a89031231cc6338ccf047232142e28a4905c22ec456b8099193606dc39f858914fe12f454e41b7927e06da170c93309f6145c5c142a7926615f447e8bd9048e0f3c6a88092854b291c49b4255871608bc12a874301de200c53f425590060e2c4988743060a10e449b829f03a602cc152893101de04cc08f8305071624dc14f81d303b6165412a84bf097a29d4498800b0e86081c0598409114a228c5ab8d87193e29ac53687411a9e114c153800105c209d467982f707590b8637389d90f2a1e6427b855907e90a9e6ad806b12162042152cbd9158e14140b5816d0b32131c493825514d602f425e842d054a24c42a0844e854b24cc3a286bd19e909562ee84a2845f24c41178bcd12662b1c0158d7e845f24c408c873503a724c4059819a83a31e2c53a419b84521a942824189839a1964499412793f202fe54882dd0ae6367a015c02b1261029e114867d0a0900ae053802b040e02fc6758127023222640cd86d50312074449b83770fde074c0e88127014e22640cd86d5017e1fbc117843d0f7e33ac601856504aa130a0e9c72b1ad628b425a81d3126e0e542678401091624cc5e2873b08d6130c4358323153a12fc17041d383c210f4245842510360e7447f8c0702d229cc49982dd178a15f40e989330e7613cc4d342698aca20d212ac119029e08a42828b550cda16ca117c02b0f92049c3e780a703361b5444c80bf0fde062467581190846109440d839d11fe301c0b48933178a30ac0a7c5e1029e128a0f0c89918062e242b2845a83a333b449b419b927233b449b4189824e062405388d5126e33b43e887b70fae06344c541898e7e029c46a81271132081c05f8189102a0d720c4c6d5113207420b4ccab16c1049e0158cf7126d04662cc859517b1029e015800b014e10e40388b1d03c236341c589330afa1162053c02b126e0a7c1c58a6b19da24e439f8377017e04645ec859902d224cc47b8ceb178a029c2ee8571095a1b8c6a640a7805624dc14f80a7054e002c1c58a6b19da24e439f80bf023214145ec816d02d605a449988f7178a081c093879b09e62ba437181891162299c117418992721e6c5b2864112821dec0358d8e824f00ac0b48933001633ac05f8bc50232) (ReplayFast.packedGroup 6 0xecc4e98207032905364018933072223dc2c486ab0976053203dc07b139504f62af85b6814f029c42f813c814f200c0158931040e0e5439f87ef0c021d643f288b91166147c0f084e3014e16640b5816d126e056401586011262081c401873f0fde1f940f0800b02d6166445c88bb126e253c0a98439196a15ac50084a9157105662008153185e056422a89330e8a05346a682791571056621c802b12621cfc3f787e50c0222cc45c88af1176002c1038a6d00ce126c6ad8cb50ad629ec3f78a53151e0b742b68ab90dc21b0a0a9c8030e7e00ac30088b314f624c43f787e50a3e081c0f0816d02d6029c28c8515117222bc45d83751786329444c8a2d1b5a1b6c55c413d8e7e24c409e85990562200c49b889902a6147c0cd873504121f2c54c41538e7e00ac09e89371132032439e880311e6166415888d517aa082445c8d130f9634f44748a99152209ac377886116a504f61ca8923080224da064c40105220e5450f885110ca219c431857f0ae615f42bc893308aa032420082911139032658b86cd15721b4c366873f1006032401588030e7e130c3b187e31172054a064c79309e213dc51c815880ff200c54c4069926e07ac14886e5052202bc05587f303d606ec0e081ed17c6002c11283eb0872048c56683e119de079403f8069019204f2112c9390452090a0ddc1c103d607b45f18319052202bc05587f30a3e24e43a382291382165c4ac88151b8a34ec00488d5037624e43e588d51a261d1c1148224837706ec16c856b0b4a1b3408e8b170afe21dc43c855509762b6c1208a350fe2132429f86b8844b23a440184f71ab907b614880af01561fcc0f5802b0a3e000403381ed147220546e28d3b05de24e446a8d13000228e43e589c104521b5c58b88370b4a200c49c88d500121d1c112887910ee24e4242891f0276051412086b885df23cc5a041ed815e02ac3f981eb03da102449141ed83da08a419b893907d6226c3a388e915b5089648488b909be04ea0f6c0af01561fcc0f586f68383244c3a9802b1a0101ee49b82910e8e07b448982291b8a205437281db11aa0704499822510061f7c4798681165623cc39a807b09860b7427885170f261b8464142438e8e1fbc4c4840c8383235447b8613102a232a0abc1f9165a05ac40341538976054c27b8d3d086d054e498891311ce081c4018153015601ac0fc822913da14c452085330f82152448c82fa82a7054c17788e71261054e40181c10a3e146c498820713ca07e410d84e305a608a425d8599000229040ab853302a62ae412188990b6907060e089130c1507064988803155608a439f8baf126e182c48789090006045c0e080a7165a1db4057816b15ee09b431387f31732019c5db897114da1072177c9130c15070640181c115550a0e033828282ff0fbc0bf417b926605ec51142a797be17da0f7c02b054e0bbc499893b0c2a07ba177c51b0a3e081c5ec816b005605b400587db05de24e41aa8077061200e404d843d00410bbe01587db0c650b8649c879711010b4e1038b92854f0a9c01588f312750a9e3ed87d30056192a152c7970d6e36a448e429b9272321449f889284d324c4134815d17b109a6015893b102a09a43f084510b4213dc3f088750de612c45604269853600ac49d82691006145c2d48da0853700ac2ed426984d22ffc499426980562baa0b1c06b16a21372010c1631275006600c801f0042027a11dc43d0876280c11d89b084cb23f45b242619272126c5d4425595a624ea123c3a11275088e6128ac480132294004420b8b3a3402100c21b165107f6466893a83f71d4c49d41ef96d22ae20bccbdd073e04aa0b1c753116902fe47b80be8217101c0b3816307ae0e745f140bf8b122312056c9390e7615f447e80ad0266046c0978b9118da2f6c13984010e5e1f12056c0351262081c49c8011002a1fcc47e86ab015a041400b8d7911fa1cec40188f51a9a23a412c8735017e368c53f82cd17c104162cc859503e902fe2be82590e6a0b4c45188450cae29fa056c57d00161cec052851f16f6200c3de88e913f229fc5fc856514b20f7c42e812707662b3202dcb7100b502566278cce806b004400a803512761fcc00b815d1aca081449c8931001609541d4897b1a760f643f7893710f636bc04a86870452102449c873b0daa05e40a7841909862674111409580162dc4008801512761fcc00b815d126e21ec59c845f1a220fe461c8cf91aca24e4102802b19722ec431c8483156a31741fb8bbd0ce21cec6278a65192e23a40e981791a2e1a4463a8c0913f201c42b280bf033900d6498891304aa05744ef890f1212082c01a8939012a2f9c4a981e102961fbc056839d131224e436a88d5100607dc21588f3027620ba056c03512721fbc0ae809512a6082c0a581e104aa23544ef890f1212005c00a89211a761b544c48815076220fc3e3813a812b00d449c88d5000224cc47b809510360e7426c85890f1d0256499809504aa00d449c88d502ba277c4878909002e00544908d3b0fde1b544c48815076220fc3e387d513f225c425d89ac812b244c4b5408f86c2041408580d4806b00d4489800b0416057404781fb0876319c18788b9012a10a2047c03512f605741ec82611972095467c808f126d02560d28968811f244c00b8015124230e431d800b16e2082c0ae8bb113be))) (q (q (ReplayFast.packedGroup 6 0x1d4c04f405d80ba059c05b8047126623dc27d87531006031445c893103a2046459e40c590061d4c02e8931005604643ee89370546042a05bc93119d60172050c0a106f22ada053c7530e8a062a04fc51b02f501fe25a895e80bb24c403f8939019201dc21d8753008e24cc409857d102a00ac1038bdd163a02dc080856b013a02945e281051676226402e898f013e1bcc43a84b1151e029c0028aa3094e365205bc04712661d4c409809d00fe24e4064893117ba15ac03b843b163a081c02389330afa205447b8b91102602945e281051676029c2f084a3097221d202ec8150ea624cc47b86130a36234c02e891303ce099c32f8655119e228c43084cb0f220afc3f140a7926615f432c812709e6160a04fc939008e24cc47b83670506081c0ab8937052206fc31c822d016e075c07980f105c501fe01580471266204c39f807f0fde200c5b48ab90fc5027649986ab100613ec5b48ab90f5e2eaa03fc047117225a203dc87513622fb444c84b100d33124261405982020162033cacb1592284c2a4812680c333343c6405598fe26fa023c931008e0e741cf8807083e10540158b31040e26cc0b480c905a614140358811044e015458e4047813e081c03489b30336019c49c804700f60c1c03f88f30e7e00ac47480611aaa165412585dd0bda05244f08da309a6029a03fc07f052224da03dcaf700f60b4a023c09f00ce24e410380691366011c479829500021cfc0cd802b11d224dc03f851b00c2165412580d9018a17740a482d880ff1cfc474819b040e07d42cc873500fe17b44f08da315b5019e04f8753100602740088066813b081c01580c918ce01a4072802b00260272072c0e5001a0272072c43b05ae126c47d81ad0851027659882d280d3027c05780ab00d21d4c401806715ee0272034c025005602941c9809f0a3e011c49c80e500d20a545968599126e031406c8d0681cb029410383930221019e1b380770876005c0338261052a27dc12886e306621e743c840d9900623cc39f88e9052a019c5d08b5309ee1e5c37182751522043c36b8b171086213437740c58056200c479873f11d200242bc88230f162a4437788a3078627846d180a71a7a157c34f88b9077621e448f409f808e30e404e859902ce057409180e515ee04740f88bb1013e047404e80e515ee019c000812300561e3c0648bdd0ad623cc49b837b053a22bc45b88b91a4613a413a8cac813f24e46428937053a00ac0648b711672344422f894b164e0ef416783f7132a029455a83530ce20f745c68ba7189e2a0c4a489370e7e32fc28f8cb91a12325c47488f310060dec49f88b7117229243c58ba31522201404f856b15aa31d46078c9b16ee03642488915187a1b2423086ab16f6098c2a9409f917222dc40188f30e7e019c000878f0012081c064804909d2126421c80c5049e0b6404f8c791742000c44182c50f3217b44518276823b02740728af700ce048c103802b019204e421d8c670852069408e4139813a16640b3819b0e6a039457b8067024600ac064893904861cfc21c8a6d00fe2cc449b85dd0a0a0a7420d81a507be0ecc3a640e5824630e401580c916e202740b38b391a22117c4a5815d164e0ef416783f7132a011c2cc82071972342400a80ab00d6066c64b8b311762239c0ab8bbd156a19c465f83dd01ca10ec18888fb036a10a2072c939190a090c49f8b8d1b1a10e406289411a1e313c52480e3034e10c45d186c9181e201461e8c9b122a0a6c0724123813a05ac0b68207005603241ce8981083e1fcc40389391022319c0d1811d966214da04ec02b040e086c4a980c90ea6200c5988201165a07d4484890f115e22dc45c814b126e02bc05587f30dee226c04e82070056032418c80dd17ba047449c81a11a0e048c0ce409d85ae253c6ba800100ce1e3c04e856b09d20b6463c84f716162aac39381d515c229b40d28940813b019c49b802b100623cc3a9820701922f7449c87ef013a01e426e8b0b0dae341c13a84fe813b06544c4813b0139048e27b872681bb200c2b58123055e20f443e887710f204ec0a28150808f00ac064804712723064188806712622bdc5b0820717ba15ac401821b02962cc45f1813906322264594878f115e22dc45c883d15762c2c27b8c7903aa2aac4fc40c9801624c2053c8d51a261cd442340538a26304c16c404991321512023c937014e0a8c1ca840302a622640ac8adb014e0a8c20083950a6a1cd400180a705460e545218803008e08a435586a5126611543d3804900a61cfc48488b30d621a7c43088a31a05014e2f080a7054610041ca8535008e032437740499262081c21981570512019c126839b08ae0b6c15e804900a603720acc117023e1cfc03f4151900632820a6c813157232da088c06902ad011e61c802b072a029c5348b39126205445b88d1108be0a8c2fd8b27077a2c841fb89950802054c5e186fd0df60b641838d5b04e6315c65d8c4f040e274c36a87ef127e33e444c88d51972252c39f8c97029a11543748dad190a0884170867114ca2a94687847b12f230d40ac8ad5033a2fa42328c911492011c0d588690379011e5d18b87112a011c5418c0f19362ddc4d28c450362346c4b3849105621f2c5a3811112290536499814d0b1213e40528bc50b1905662b58c0282a7029c151802b08720824521893102a2) (ReplayFast.packedGroup 6 0x19d4343889917c224c4045830b1ae20cb42b5802b0192081c633843b16e2020c55a8d9b0152120461c8b2707020fdc4ca878f10061a144a589b51972045459c8353197e19c461a82770032342407181cd192e1d9423083a5189e0ec459b887514ca08e4510818f088a028a050ca8f1266043465b84fb011a16fc322408b80ce19d4343889917c200ac04188030cfa24c41038025122224344da80c91272197439d87ef0bee04dc4d887b5087a01e4359819502022c1c2b58005093215442d684b50e06037c083832e8107019c34386751262081c012802b122224340648083056e254c0b68899057a2f8449c865d0e76022a041c0670d0e19d44988207004a00ac488890d0192020c44c8be10142019c33a868711322f8449986851262081c064873b155a23f449c881b072a0cb463382850ad62d945f240a18142020c03386750d0e22645f089330d0a24c41038025019210ec03b832d18ce15ac2a884b51ace257c068800504ca2f92050c9390cba022e3f785f713621ed421e8079032a15ac24c85510bc6177c09a85ad096a364406f87030205020e65e8067126624c433e86850b1a13f404184211271020e064843b00ee2ecc49b83ed0849019e033802b0192020c49c843b126201dc19a808b126600940ae8ca31252200c68087510eaa2ab447e839d036e24dc07a80a081170094015815d19460694105408380561fe2033c067005634043c78da50b3a23fc045406788c600ac0648b71164e0ef40548481113216544988c3919721ba4033802b12621fe449c808305fd019e55a87f91a021e3c6d28207070224e464387570b3a157c12f8c67083a30941fb843b183223fc2298a8f170e0db44ca8c971a12085c55283450ce21d944fe8285024e019c08f837f1ae2313c639841e88d333f44448a4888cf15ec43a446380560424089875506810bfe5b080110579085e03b82ff12ca3464303821688b730f41e7cc8d079d10d663489eb1b7e0a52217c15d17c50fb614e803483ff258c0ff8035100d0e1e5d880c916e22ce422f82fc86072c8462e83bd156a263c59341878eca342401580c91972061c2e28a491746201406789e707da0a541c38c450132306a092c43d15c6300a025cc6518c603240ae8ca3024a012c113842f086a0c0a22ccb7116fa2a0c12989e90799115e60385ed1036361a227c1db18b9113649a81d9934a20a40ec8294886327bc62241e39b26078a1f6c3ed006a057a0f1c73b0b2a078a125c38b049510ae53c8b8682832dc4638814112090fc605e8168875b0fc45b883ac870f2e145b88dcb070d0c861908c84885304cc2b28126884f24e43f781e70e761b5444c865d13620b8451a8c030f2a2c1c2b286930d1a04fc0b084c2884b2c2455b40b58e6a02d2211cb8512662ce432884170be20b3a1c3cab515ae0e1c4d544218fde1b5444c857b0d5e21d207cc8fd11e903de07c80f6883f343c051441d8876345220cc93f193908c65c68230882b325c1df441398e22522201cc61154a0fea1fcc1890c79077603b825d141e2cca011cb9f0e6a17b417b401b8046006c0ee863c824b3464303812487c724fc118410d81fa043449643e194920f6667c8ba308ea033a12fc73b0b3a097c49c40cf9a1233e43b280ce879f326c13743cd98e233f21dfc9a1130e24fc6da43bb990e325c33b43b792662e1c6d543b192662e1c4a587370dd231ca1d6cb2708e211ec6af43a1840e0d3a1cdc077038e04042f98ae3077d0e4e6588d711235085e3b68217042106e65468938819f279c68e8294819b32440dc87ea80b3016419340cb819e032c06642618022005c1304233802608ca185c20700162d6a14ac30b052a25d21c4c767141224ea0c3c18707110e46423893a871b011c5bc408f811e24c21bdc00b07c50de6023861c86ef1a5c49d408b81da022a1bac0b306f624ea11cc239126d09fe023827e86bb02cc23443598c0224ea149c29312750c5640d8314869f002c5fb433780162c7219ac00b16390cce188804713e901b6036893684a7094c49b4099813224da198c00b0d750cb60058bdc81d703ac55a432b80162dc447880a885fb0fdc58f82fc862f2c9c1ee430b861611e218ac40907bd0c4e57b8bd88017002c498430b8ff6011c3b0409f813e24ea17bca9912750126024893a83a7011c0e940bf817e24ea0a6c14d12750bbe40a893a858b23dc49d4237808e08da051c047014506e602381b8857f205449d42bd808e158a157c04709dd0026004893a8537011c1db4295808e1ee2144c57512750a0e489893a84f324f449d4277808e2f1a13ac9d3127505d60ba893a82cb059449d426b808e31da133cd3d1275098e3c8893a849b2f0c49d424b808e2d7a121c98912750906606893a844b2cc449d4221808e14f2100c04717d507c6409893a83db2f5449d41e595f624ea0f0cb17127507461e6893a83832ca449d41bd967624ea0ddc04711b106d6570893a83632be449d41ab8d7a24ea0c5c589127505ee2a7893a82d3011c21341598ebe24ea0a9c81d12750526456893a827722ac49d41398c2a24ea091c6171275047630d893a8233205449d4111919e24ea087c81f1275042e4f1893a81e3243c49d40e5921224ea06cc4e9127503160238422816f186449d409f808e24ba02ecc97127e3142023c047016e0174499861311ee)) (q (ReplayFast.packedGroup 6 0x20c6968595012501060258939019210ec00288fd126634b400c8219020224c403a8367004a00e2016c04b1272032421d8007010634b42ca802d0dbe024c003804b127200ac21d8083005a0104498890d1a5a079c08f895116d601bc3d487a10f0216b40458d6080831b7c00385951b42012c49c801900a62a440338033005e1b7c02589390056032421d8937003217942e385c31522200c28d8d0112621ec43ab83670082081c04d40678056019c1c786fd1b4a0284003802b009624e400c8da10b2a014c033838f0e1a1c142ef85e31132079c40c855f10de154443c8693027e04d42d5853f065d024e16e8b0708523312037c02b01922dc40038b27077a02a41fb8c4f126e02843b28d090096321c00c8cb910061e3c2788c970a021d5c3aa8b371982119c5028cf9148a01ba033cda10a421a0c5024053913200ac21d80690e1a0e3c28e8521096a1a5409e402d8056028400c8093006600b4029870d0a360e3a029c04b127200ac0508007012600cc016843b010634b444c8595003231246808da50eae206419489bf0dda27e427887888067001c44c8595009624e421d85230962171c034402d9b4200b448680a10126228c00388990b2a36840f3801902122064502855f137e0a14337887902de166c2db83f50e2e04d43d081a8805b2d4c16c4007800e006449b82910751001e00c804b12720fcc0508d09190e206c1c5839d073e33e402987f309822d140198409182a019c003893702aa00b403b8930805b032400c87650876065c60883a50c1e24cc0e38d710eda00ac0648c970982057c5b88cb9126e313c0f4802d16722fcc6d8845f07ee01be17e83b7177a0312003c02b00a61fcc17580071b49019e00c804b12720d9c498405380560064064804b127208541c5881b000e351c1f9843b066601bc0cb89370522014c3fb835f056a0e3c3858707182220ec033887f08a6072c1fe8a07082205cc0b88d5280a7012c49c80c9066610ec037819700a630441d2860f126606946d740c5999e171411b40538032012c49c80c900de0c4421d832704ae0c1c6a3887512621bac5a78213083a041c2ae400780960064062839f000e0aa415589f2800f006400385cd009624e40648333018a206c05080191b4224dc0f4843b00de065c60a80f501da014c3508b75035e0342029c933034a36ba003c937009624e4050802b03ce243400c80c9042a031440d839d168a102460a815f140e1014003840717e61fcc1758053192e2dc459c845f1b3234441c58cf9190e32e40778a45177a12241db89971a1e25e40678ba31492313c2e240ef809624e406287f305d600646a380ef166e21d408180791441040e00c804b1272032406287f305d60e740af8205168a102420380531266101450382150876065c0e5835f037231f4012802c81eb032405080191b420c1c0258939066623fc062843b00de065c40d82850b3e351c43a86f3095e0b740c480f50d4215f40d782f281eb012c49c80c9066610ec0378197126606946d7400792a2164400340ef8af22812029c0a11b42031440d8019009624e46a3843b0d4215f447e8b7501a2014c0648b3509f201e432381cd032d034665e859f050d031600c804b127210ec062830f0622194c14889368143012c49c843b04d60c440258939003224dc146840105220e546ad4083822e020a034c9c300d22bc2041c8990b2a046c5478b0700d315ac515404b9006012a029c0c9087634b4233819705d606bc0dd404b80561fbc39d80190eb21c2c025890d00d1012e041893100561fbc49b804b0e7600643ac843b00ee022c6a380a10fc619fc1f688e900a50286025802b019201dc39d87ef0eb21bf400c870b08761b540948b950ad60e9460188750ede2e82045c0190e1a1c2c06489c30b2a15ac5828af08107177400c802b0e761fbc3ac87050daa079c2e485010bc617842ef8c6d0326073c3bf88dd0e9d019e37d86fd126632f42be86211499014e015873b0fde00643ac87050e1624dc0f483f305221a9425184bb18da27e42b9841b0bb22d1444e8315060e21742ad8cf08097012c0158019126e0a443f7873b03b6165440187590e0a1a9439a805308ae0cfc636404b8b2a226400c802b0fde1cec04189b510061f943868c490e0a2444486865d0096178c2f085df0a0e1d3c63681d50f69012e01587ef0e76020c4da88030fca019c2ca8427087a0064386889915e216d42b589310096077a041c02b0ff101a6349848480cf0e2c21c893703b60064148816911fe078a029c0ef126e076c00c829103c5012e44c859503ce197436a87ef0e76006403c877505ce1ed447087950d6e0a9c346813f0cc6228c45485ef0e2e01a2017c933197a119a00cc02b00ce26d44988c39004a1a140418ab500320574651804b00ce1a144b48931065a15ac064820718ce0064494802502ba019c6518083100619f434281a3034a23ec0dd8937129e0bac01789571b420e9425f8052809724e439d87ef026e34cc49b8c4f054633841b183ed089e25a40258b87036635fc4968cb706ca118462d8581097e0e9443a830702b60b5a025c02b01922dc455a8d9b015212041fb89950096266c3748cf9197228dc5d28a65192e074a00cc08300ce1a1c33e86850cea24c41038025136a032444c808b065a319c2b584990aa212d44af80a100ce) (ReplayFast.packedGroup 6 0x2a0c5328c9708b2006a012c7ef06b9006e64b8468803325241dd400f85960b7c6d34007926e001c0078931040e006c012810503f208a40fa816b02da006449c86d50fde1cec49f8c85176230e40648b71164e0ef4054848109060d5c59083f7177a19c459c88990eca00bc4738ab5062e32fc5d38231005a003c61c8007176203245b8801b164e0ef40548931004a0d5c59083f7177a00bc4738ab5062e2e9c10381f90452041444c81f502d605b400c89390fde1b540a7873b0902120c338802b038e06942618cb1008226c2016c03300e201ac3ba8465087a010422a8c4f005900be003800f1262081c0fc822906ae041444c81f502d605b400c89390fde1b540a7873b126600bc2be800f113224e43f786d5029e1cec49880790eea1ed447084c3168613ac45282a4805f00cc01584c301f100ae08f84288033006c44c80071262081c064832d18ce0064100849b0ad60a6c017881b081500960038931015e00940038bb1001e30e401580c916e2006c59383bd015212042418931014a2ad41c083f7177a19c4401851f015e02ac3f98aad129a24fc3f786d506ba313c3b282a314d2299459c8317197e011c6d0878f10062264007843d087610e41708b8918060b642b28c7907061d72023c169192e08e40168455078a1b941588a431266356c13f80ac804b24e400c8025126500b63f98c9702d22a0c53286d500561fbc49f8aad040e032465c8d09005a10ac0a08a491746201421a80cf00ba016c642807717ee092a016c2070056032465c8c67066a321403884650145006e0038931040e00ac0648917126e263c0ae89630466147c05788030fe62ab444c894d07da0b5c18c892916b2048449c81810fde1b541ae8d331b42114450582a306c60f5c202801b087a1dd4124819d034225a200dc0c916b215fc0908229040e314c0b487ab0e9a006c664400f926e0a44003800f005a2ab41ce839f02ba1494498402d8056200c003800f040a057410d894d03fe24c2007c007005a24c40b68011001e2f8a016c931005a24e436a802b0fde1cec49f865d190a001c1038b27077a22645d880c916e232e4033807900d61dd402382e70f6a1fcc49b843d11c21e6c3ca88a7052205a464b8a910096239c08a8455156a2c841c3835307ba343c04a8c9108322e8c402805303361ac434f83ff06ba198c45187051151012e3cd8a91000e01ac49b82910fde1b5439d8775087a368444c893300d212cc037857d126e0a4406481bf19d618e4052859915ee14145e285d90b6a02441f8840900960e12037c9690d5612ec5bd8a1d0322128a034cb8512661e6c5488007019224dc148807116e22c9c1de80a909022ec454484c3082e0c8c5de8497091224cc003873b192e24dc49f82070d56184456786e31a1e01a4627802b10062e1449980070fde1cec64b806b127e252c5d8851f014a0d744a6836f156a2a9453484bf189a2ce4311818680d30d5c0828a9d08360df2023c04702c5019e01689390daa081c44c803300ce147c05280ab0fe601a45938007014a2ad401589390fde1cec1ae8a69167232fc1c08387190a03241a98bb116e20f7462785c507c6147c401894d0e1a1c1449b82911132081c36a80330eca01bc015894b01922dc465c81eb034e0d8c5d686c91a1233e404c898d071901be5968599189201bc4748c6d087a3204547406f900624e436a87ef0e76197444c82e1136228d43ca8b0705ba02d416686b10d3e05841ff4069926615f447e8cb70d5613ec1b284bb07f1019e0038899040e00b449c86d500661fbc39d80c916e22c9c1de80a917620d5c282810516420e1c11483f7177a019c37481c911ce069c0d281c701c62ad45c383b70e6a083456b8afd008226c451a84290985019e49988fd000e03242828229040e04141ab802d12721fbc39d865d1132019c49c86d50fde1cec44c843d087208ec1708c030aca1cd416e4067832a15ac547802f026604bc1708c6d1856238438b85ca80a7033c1f589e11a6e0962025c1d712b50106015822119f232e421e8169072a325c0e94033819206644a08124805f24cc47e857d11322a3c093818905e500b6003820701920c2c6338019126606ec058802d03760e541e2820102d6248a016c0250a0a0de405e838b02f204c422e402591fa0cb42b580c9040e319c28f80a5015632dc3f9880309f612ec556850d00c2049a00cc0c9040e319c0dd81a5165a055c0b5839d0401001e00c804b127210ec696893104c2001c012833515de06ec0d681a511f62bdc4e540078142001c01687f5009624e421d88990b2a006438f806903ce1fb42d688ed008231240418933005e00cc26282dd09e6196c31f402d800e22642ca802b009624e421d8019005a15e402080690e1a12c459b8d608083012c49c80c9014215f44998c970dd22dc40038b27077a02a46cc8b871b4215e421d80830ae6254400c89370522313c24087651a12321c2e085bf1642148c51b82d9174a0c1c2448acf0ee600ac3748cb918e6333c2e28237055e33e2016c053000e2dac0258939005610ec04180411262047c4a8802d11fe16744768d2d03ce24340378d610f4216b40454053805600b447f859d1a0101060298931005a081c020802b019223fc2ce804b1272001c6968899087600640ca856b0aa21c346b04053809624e4064843b000e)))) (q (q (ReplayFast.packedGroup 6 0x340b681f4801b24c40178bb1006230e40058b7113a22ce4688848308be003465c8c97000a129c6438939014a081c5c28933004e00340008010804f0b5c5f18bcf131e0c1c2cc807f060628dc3288bbd0ce20254498802f176200c461c800b16e2274459c8d11090619c410380a512720014253807f060e003465c80c3192e01dc64380b11266064c5c2811f022e0c6c4ed84f31ae2038c16d895d1a4204cc1188a490de62e8c40280df007a1dcc01380a7120624dc1c981d91132017c67c87230802209c419883119e6200c0314095822a226462486f31ae230245518d0f0146336449b8c4f149225745418ba30726201404a40c980162dc45c28772817724c4103816b03e9029e0178bb1016224cc0c980d115ad02563918aa3152216d44198cf903b1004606480a6801b00bc048800d002201f449b400d927200bc04880c3126602ec006809512d102ee498835500ee029416b8309179e02ec079834c812b24c404a831281a31ef466c40c392620a8c05280b1040e24cc0c980d101860a7c49b40c39262002c49c8077000a129c10380a501be12d45a4836b06c200c40178bb118722dc40c78b391a22120c22f82a317e619445de8671190e325c06183010cee32e45c28933126e313c5418bcf0036087c116810b131e2e8c40285990ee622645518c4919b232c46b88ad7187a017c1e580da81a304dc0b281f9045208ac068829f126d03461c787e710021ff458680c50322051c08c84a3011601e42d640c3926202c40058b71170a24cc061802f031e2ec45f98a3712ba05cc66c40c38546030c14f8936818702c423940b7818a0592042c93707fa0ba2002c005010a02c4499819302ca028404986f3161a05c2051cc91189e299204fcd09030d02363d982d7129e093a042c931014a081c017809103ea05b403e8936800b00140b08931014a081c04881f502da01f449b4005926200740188c39147a325c68c8c87014a002c5b88207197200bc0c7810b176207e4195898f167216644bb8483060619440428bbd132e2e341188a49174620140028cf903b22ddc4d48c9a80fb24c449c829f047900164988899000a0074005893900ee081c49982f9128215ac547808d1266064c0a1812680bf34241018434806324c40058b7100be00ec59383bd015200c40178bb1013e063c59082fd00fa00142118bbd12662ce462782c3055a0aec01b8cb912720d9c03b8c87192e28f40428d0f0b8a2924039844b1ad2057a04fc031016224cc0c9816502b6024c3798b0d068101f6498893900ee029410384a7123101ce49b83d9087e10041e0895a80bf24c4018893906ce002c03b8207014a01cc40780e100fa03f451e802f176208ac0028b711672117c0758d9b08462ef462e8b1f04ae32e4643898f192e0c5c4cb8d0f126e313c13882910b8a017c1f0407d9262081c052802f03f1017e498893906ce01dc22583eb00be0b42018c93112720d9c03b80a5040e00bc04f8299006201f4061409f926200bc0488297127202941648350812324c4009801706250086498820702160082042c02f17620eb202bc9311272081c0bf40478a86054416e402f827e24c404f802f0122015c023851b040e1bcc042878f113202dc05a86cb01f21ffc00480d11272040c05188491949040e09d81350ad6053c045807910ee0fd2068c057008e03444248102823732e41ec409f84d2046a02bc09f00ad036e0368935122a14ac248843105290206129841880af046c498893906aa0204498820712720d54225807704b606c402b408195da25cc49883490696081c0058355060a112c03b819917ee0c240b686b5126e10141fe805701b6020419c4057801600e406d810100ad06c60598930813302640d841b79262011c473402398e20062003c007004506d600384d0813f001c04f41b1800e23ba04ec007013a24ea053c007014e24ea010c007004106be00382f68093001c02441ad800e08ba0d5c00706e906a6003840e817f001c05f414d800e05320cdc007081a24ea0cbc00705dd064e00382c4831f001c123418b800e0b1a0c4c007057d00260038008830f001c1a14181800e370a0bdc00706b105e6003839082eb001c3e8893a82e7001c1494171800e0dda0b7c00711d505a600381f682cb001c3254163800e0a220b0c0070505057e003827882b7001c2d34159800e308a0a9c00704e9053e00381748293001c45a413f800e176a09ec00702c904ee00383888273001c1334137800e234209ac0070cf104ce003850b127504c60038262825f001c5e44129800e2302092c0070499048e00386328243001c121411d800e090208dc007044904660038bee822b001c0f84111800e2eba087c00703d9043600385ea8217001c12a4107800e0792081c00703c103e600381d081eb001c0e040f1800e06f2077c007036903b600381b081cb001c54d40d9800e09f2068c007110d033e00387b71275032600381aa818b001c0c540bd800e05ea05bc00702b102d600381528163001c0fd40ad800e0522051c007027502860038138812b001c2934093800e048a048c0070239022e00381fc8107001c08c4079800e0442038c007021d01be003810a80d3001c5da4067800e230a02dc00701e1014e00380e48097001c4ef893a808f001c3624041800e2322019c00701b100be00380b6805b) (q (ReplayFast.packedGroup 6 0x2ad46cd80a912ee1ba420b8bb1177a1224567806f126206aa037c93107fa101410381f900ba001449883fd00da32e45d8800b0dd22dc44738ab51b3602a420b8bbd080e317451b895d199e1004684820703ea2dbc1e8820d15ae3164037405d9262001410e820700163094415805d0db1019e67c806680df001449888a706ce002c03b820700ce33e422581dd024606e2036c931000a081c0058c2501662f6404381f902da1b641b8809106a1019e3b280cd0246321a02ec44900e5015e0ec84ed030d00860c980b6801b24c4151800d0042004401fc1531262081c005819f004e0f7a008c931000a313c61c802f1762002c5b881ab0656239c55a820713ca2ce440b83f7177a299417e81f90df61bf464b86e919f2054c02b8005126200bc0a988e71006081c0d589d70daa00441e38bd90fb2166444c8125150e1bcc3908c4909ee31e429c803f0a86135c3ae40579272010c1df805715ae052408e806f02b22e1c106817701ad015e49881ab00ae10f40a44057800a24c4643820703f224e40218c3d122a2ec40058b710656239c55a89e51672205c1fb8bbd14ca324419b8101034e0edc5418cff19fa124c64d847503b2123c01c8a3c8093321c60784930899010e4988005040e002c6128227043a085c2248b8a804324c40028c4f001a30e40178bb100162dc40d5832b11ce2ad410389e51672205c17e86fb0dfa325c0108931000a00bc00581ab040e07e4113821d126e0a8c091893905f2088c1d3842c804333e40918005126200bc5d8800b16e206ac19588e7156a081c4f28b39102e0fdc5de8a6503f2089c10e86e91272321c1118355067a259465c8341077e32444bc8aa500e205bc0ac8b87076e2a0c67e8c0f1746326c0ec826f0292002461e807915ae153455840118df604941a0400d926200341b3812312710036498800d00ee048c49c400d926224dc01082090022081c00581b50106048c0a48939087a047437a856b001900860028931002200bc0058b7111ce2ad46cd80a90546081c5d886fd0df606ac4f281f91672317417e83f7126200140178227043a06d464b8c4f0016081c04181230292056449c8c8700ae10f408e8b87184a1bd4021810101361db41dd8a3d04ae06e4524832510561b6404b83df010a0e9c1a3811a802324c401b8011126201dc0918938802324c410381ab01ad003600289390106200c3b68257064a0cec098884f0e0e1c2c41d4005800a24cc4b480a101620272002c011004232e40028323009224e43f780b1019e058c44c86d5093e1abc0064049926200bc0108cb917b205b4048801100fe012403e8936809324c4052802f01220174151823d126d008605889330326012437e86fb018a008407289388093004401089390fde001419180b11132017a010c931005e029410381f904562ec4005800517a62dc45c2802112ba2fcc51b402192620294002807f0022002c10389330092028404986f300ba321c2258443005e07e410f822d08922e2c67c8c39170a2dc45e989851762120c1958417177a19c41158b8d077625e40108931014a01fc4998049087a02c41f3811880430084607898d1746076449a80c915ae241a02ec93100ee081c3f7831f150e0bea024c07f087a02c449981930106019a01ecc85190e0c8418e8aa080432e140058b71164e0ef45908a3712ba313c5414011926224dc45384f5189e01fc21e802f17622e140058b71000a2f4c4c280a5016224cc0c980491672117c20b8bbd09122b3c0088939190e112c67c80210106046403383e7017601f41818cb9146e257466781ad18b2032456b4021926200bc052820703f224dc2008291016224cc0c98a3b01ed00460028011005e01245c2800b16e22ec45e980210ee62b5a010c931126e00bc024829100fe02941038933032607e416a821f045a0084220844707d60e8c21682f10786260c2be80830aaa0dcc04040219262001449b8933014a081c16a893f005e2ec40058bd3170a2dc427a801100922c9c1de8b21146e25746278b3908be105c5de8ccf04a6316400d8c97114e26142448acf0826045403f843d016233e423a857d004203c42cc816b00ba24c4052807f087a00bc49b8005170a002c5b88bd300922ec427a8011164e0ef45908a3712ba313c62c802102d624cc10382d50afa03c404181f9022a01b4642807706ce03043f788990daa2a1c01e872c80bb326c66981d900ba32e40f780c100f5020625f82e280ff24c40a98931000a002c103810080cb1004032839707bd01ce107893080bf01a436a8cd4809324c40528167045607ca01ec931045a24dc17a800b02a601a43888715014a081c499810d009220fc02d80530ad62b8c15983b5032a02e402f83ef07ca0b0401e405f989e00bc5d8800b16e22ce422f894b164e0ef41678651177a2e1451b895d199e0bf449b88a7052232e420a80c900e62b5c040403d858603fa006c7d7001900164988005014a24cc0c98937052200f42be805f010603ec07480e71a4d017e498820702a6246201ec931005e029410381f880632bdc67740279262081c00583b3075e0652002c0270dfa24cc37d80c5000a02c40c980e4804f001449987ef1b42044467480c4802300bc0ae8cda801b01a405889330252044c05f400592620294103893900ee00142538d95126200bc05282070176) (ReplayFast.packedGroup 6 0x8c5938cbf0022226403b8229053e32e44a58c970036116c1ec8aa50d92034c5fe81a716f6284c2b58030806707645d1898d06ba303c3f78c86804b0094643403181de10f419b402d926200140088cf9001224dc003829f197200bc5d8800b16e2081c56f8b3908be06dc55a881707ee2ef46278c3914ca0a740ab800f00860bf418b8a83004625e46388b27197e1e3c025894b129e0c1c64b801b1746076422d86c90326353408a86e105b100464988005005e081c0048937000e0a740ab800f0086002c03b8229053e32e44c882a117622dc456f8b3908be06dc55a881707ee2ef46278c3914ca0bf402586e91296004422582f9069e2e044a08b87076e0dec2b5880717c62c9c1068c97082a06840d28a83060e04141ea878f197e2b5c0168803187a2e8c1e7880503020eac44c80d91a120f240da843700661cd437180ad0056018a008c005126200bc1038937053a055c150800b034e06cc4a0806b129e1ecc018400f800a24c449c87ef005e081c0048937000e0a740ab8229053e0a8c0058adf0096200c1ae87e502160b4c28a859900d605d44a088990e6a00ac02f4007800e01240028931005e002c00481b7192e001c0a98cf917622dc41038adf1672117c55a881707ee2ef46278c3914ca0bf4029805b1296003c0088b27062e226465f8a83008207e40598cb9007e1a7c3558b870d921cdc0a0802d003211d45d181d9008e0f3c61e813d1a2e1ccc0458178807f24c4004802f00822cb42cc820703f2001c61c8cf9001e004444c804b008e00fc6328c0918922d9c389835c807f00144988007005e081c004800b036e01044018adf008e07e40598cb9165a166461c8c4f156a2dc45d88cf9001e004418b8a8311321e3c64b81531672117c40b83f7177a299417e804b082a0f344bc83d9007e06d409e825908a21df2024c939019e05d40c68110808f00144988009040e01040db843300960544278823f0cf501060028931000e30e467c800f0022226400481b71006081c1148041197202cc0f787d70f862974082872518922a8c0c184bb008e1bc2020c931000a00bc5d8800b16e2081c0048adf1672117c0db8ab5102e0fdc5de8c4f1872299417e8043082a001c67c8c97001e004418b8a83079a11d411488990f1e200c0a9893700960f6420081b51b4204f401f845115720b643c38061060e21840138259072e14d201fc931000a30e4627802f001600240db8ab5040e2b7c5b88bb1062e2a0c59c845f102e0fdc5de8a6518e22c9c65f800719f2252c092811518020122007c005126200bc0058009036e200c5b8820715be2ce422f8ab5102e2ec417e8c4f126e0fdc5de805300b60c640098017012205ac1cc8039001a055c65c814b1a12010c007818a807324c4002802f040e002400b8157001606dc55a8adf1672205c5b88bb1076e22fc18b4027926200bc40382d2802324c4004802f0021001e0028931005e002c00481b7100600e43f78027126e081c56f804b0daa054c010819f081228a469b88990bda001c0d78229151e0e0c0be84330abe31e43794039800a24c401389370012002c103804b127201dc61282f917020fa44a0856b007207140da819f11320ee401080831a6e10b42028285151e072c562812715da13c46ab40279262054c0134039926e1004010c03f1261004601a842e801b24c4017851f1572000416940098012048c49c4009926e001449880b1005e081c0058c2500ee003400881ab00120d540108931000a00241aa802f0356002c03b820708960d3c4a0835b03f22f640d1816d061a0c24046402191ce07e414f83c717b202440f7821d044e16640b68803020e1ffc3f48a5d1132312418487f51b2a032c02c843d0892251419e802118f2152c2a180bd050100860028931113200bc00688e70f1e02c43ff81ab040e07e411480d90082329405e84770a9605445b6853a801324c40d580b100ee0034103880301ea11cc07683db0fea1fb449880b103560034561851901b2081c03b8d6712622264058816f040e06d40048da1086e04ec2d68a390abe05dc2da4011926200140588c97005e002c3748b7100222e1c4c28077001a081c4a58bb106ce229c0d5832b1b322ef424480211972279459c8bf3100603d40bd8473076e03b428c80390ed6321c38c8997164e323c57e8415192224c40028207001603641cd8a3d14922e8c402805711f22dda010c931051e00bc0d583670162002c03b800d040e2f6404881ef00da05b4401810707fa0f9418483df00b2206c21e812e802324c400680110a3e02cc0874011816224c4002802f0016081c0fc81a711ce064c37a816500e202d455c80c5097a32da006c0b1001a048c49c400d80422e1c0028931005e002c5b888e7156a366c0548977040e309403b800d05461ba45d88417177a122449b8c4f159e101c20083fd080a01bc61c807300ce32e40598bd901220d540b680110612112c1f480cb0421008600689370326102420384010afa2f5c13d802080e724c400282070016309403b8c651a32181c10b87010dfe2ccc3b6843d1b2e0672033c005126200bc5d8800b0dd22dc44738ab518ba28dc4ae8a831b3602a420b8bbd199e3424103807718e2008c0338b81041a2b5c61e8c8d131a2e8c402809f192e0f3a037c02f001a001449882a3126e313c0058b7111ce))) (q (q (ReplayFast.packedGroup 5 0x55c0098017038e072424b8251165a06d4041880306ce0a44025876d000600dc507801507a2008c4988005001200bc0068b2d07a2001c15c82c307a6081c007800b02ae004c67c81f9016632e405781b71b420d9c55a8adf16722c9c65f8b7117620c5c49b8291129609cc6a4862306fa053436480150eda013401281c300a2007c0448044804b24c40028c4f005e2ec40058b71040e002456f8b3908be06dc55a881707ee2ef46678253126e001c64b829105fa01d451e803d0131008e6798054802f24c4041889902a6001c004804b040e0cdc571843d12de300c383835c802b24c40a9820700520352009c0051262002c0a98937000e0a44103802105f20fa44a083eb080a0ff41d581c503ba09b4145400d800a24c46d0808300160024401800706ce24dc148804b040e08a410e8227002e003401083e907d609741fe8b4d035e077419c8aec801b24c46d08229002e22640a98207027a008c00a89311132054c009800d004a047c0158565006100960028931001206dc103878f0026114444c8153027a06d4401804b00c20b72011c00512623684008800706ce003c44c802f0012081c56f878f02a6014c02d804b100e009c0828a87060e1cd462482d905ba157c27885b5030a19ec2ef85aa802f24c40028009005e06dc1038adf09761cd42cc8a39043626ba009c931040e003c44c8153027a020c00488030f1e001c029805b0212164c2af8139015a091464c8179194a25bc38d871110ee21e42da85ad028a352a008c005126200bc0058009036e200c44c82070f1e054c49b80070522014c02d83190026005c1d0809102d60e6400681571972052c0cb813d08a22aac0088931000a00bc0058009036e313c5d88b71040e2b7c59c845f156a205c1fb8bbd001e0c5c6678b27197e24dc00388a705fa1ba44a581a700562e1c36485e904a63164552801907f60f64630898c8023258419b843d01b9003e4988005126e00240038291005e081c0ae8917006a0fcc01d8a07085e089c0d4807700ba0d9c1988155011d001e0028931005e002c5b8820700122b7c59c845f036e2ad440b8bb105fa313c49b83f7177a012c61c8a65000e0a8c14e829f02ae32e40078043002233e401184e3085e00e411a8a83004a06b2011c0051262004467c802f040e002449b8007053a055c0078043053e32e41518bb100162dc456f8b3908be06dc55a881707ee2ef46278c3914ca0bf402583171506008c6388979005a02ec0198005126200b40098319001a0024017816b040e24dc003829d02ae003c0218bb100162dc456f8b3908be06dc55a881707ee2ef46278c3914ca0c5c5418c7105fa) (ReplayFast.packedGroup 3 0x14008800706ce00bc0058153189e2ec45b8820700122b7c59c845f036e2ad440b83f7177a003c18b8ccf164e32fc49b88a705220bf44a5800d03f22cb40ab80b3015e094465c801319f2000c49880051b4206d400582070f1e054c27d80c502d21aa421e8c7a80072e1c00b81c70392125c00186c9003a09b41298c59147a00644bc801507a60f441728c97003601341ec8ba3009e07640968b770256326c0ca803d181d00560028931005e02cc65c80ab126e001c45380090522313c00581b7156a081c56f8b390dd22dc44a58bb100ca0b441ec80c7131a2b242014003800a24c449b8007005e0024103800d03f2)) (q (ReplayFast.packedGroup 2 0xc49c80cf10060014000800d00420fac104819f0812062469b8c15035e044435f8a8e801b000c49c8005000201a444c878f04920442002c0051262020c004804b000624e43f7812100d200bc0d488990016081c56f878f02a6055c013880704520c1c082819b0e6a250401582dd05da157c1b440039262) (ReplayFast.packedGroup 0 0x24c400789370012001c148800b040e012c0a9878f1132))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4a0088060000000a0009000000004000800004000000824000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4a0088060000000a0009000000004000800004000000824000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4a0088060000000a0009000000004000800004000000824000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [50, 53, 59, 86, 107, 122, 156, 159, 173, 175, 205, 206, 215, 219, 229, 231, 234] 0x4a0088060000000a0009000000004000800004000000824000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 25 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 = (z 0).1) :=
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
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j8.mp hpred)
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
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
