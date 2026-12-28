import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021e43b869) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023e4748b9)) (.fork (leaf 0x1da2f45682d) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ce31c53867)) (.fork (leaf 0x1ba2744d895) (leaf 0x138840))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xb0d5a2b2)) (leaf 0x3783f0600bd1742d05603c)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1b235c64859)) (.fork (leaf 0x16228448889) (leaf 0x131832))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xea1941a825)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1fe3bc758af)) (.fork (leaf 0x15629451883) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0xd0d9a244)) (leaf 0x19e3346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x103145) (leaf 0x2102202402803004)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1f63ac6586b)) (.fork (leaf 0x17e2844f897) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x11e80c)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1422644b889) (leaf 0x110619430))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1ea3545a895)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1d22a453889) (leaf 0x143856))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12681c)) (leaf 0x1a233c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 0 2 (by decide))⟩,(low h 94 [93, 96, 90, 86, 126, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 9 3 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e636c69893)) (.fork (leaf 0x18622c41803) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1de2c45782f) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f23a4738a9)) (.fork (leaf 0x17a2744a88d) (leaf 0x124e42274))) (.fork (.fork (leaf 0xd619431843) (leaf 0xb8d6a236)) (leaf 0x17e2bc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1c23746d8cd)) (.fork (leaf 0x16a2744c895) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xb615429813) (leaf 0x20238440861)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1f63d4798b3)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0xd7da8248)) (leaf 0x1a23346588d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ee35c63897)) (.fork (leaf 0x15e27c4888f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xa212423809) (leaf 0xde13c1780f)) (.fork (leaf 0x1e22c456891) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x14227c4e899) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x120810)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ca31452865)) (.fork (leaf 0x1b62744d893) (leaf 0x115623444))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1d62ec568ab) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1ea1d439835) (leaf 0xe3dc024e)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 2 4 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 11 3 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 58 [57, 26, 122] (by decide)),(inc h 14 6 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1b635c698c3)) (.fork (leaf 0x1021fc3b85f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x17e2c4578a7) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ba2844e895) (leaf 0x1398c2))) (.fork (.fork (leaf 0x10915f) (leaf 0xb4d62234)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1be36c6589b)) (.fork (leaf 0x1a62cc49883) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1722dc1c837)) (.fork (leaf 0x16a2944a835) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x2023c4778b1)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0xd45a1246)) (leaf 0x1b633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ee3646b897)) (.fork (leaf 0x19a2b44888d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x14620c11803)) (.fork (leaf 0x1622bc54831) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x11f80e)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1b22e44c889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x17e2dc578a7)) (.fork (leaf 0x17e2ec5983b) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ea3cc72875)) (.fork (leaf 0x15e2b4558a3) (leaf 0x146685286))) (.fork (.fork (leaf 0xf21d439855) (leaf 0xe0dba24c)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(inc h 1 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 10 3 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 13 7 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x19226444809) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x7)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f63b47586b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x128649276))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xbdd742e6)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1722dc5a839) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1f63cc69873)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14167b284))) (.fork (.fork (leaf 0xee1d439863) (leaf 0xdbdb024a)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x15e27c4780f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1da3946686d)) (.fork (leaf 0x1c22844f891) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x121892)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1de3a473867)) (.fork (leaf 0x1b627c4d88b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1ee39c6b8c7)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1d62ec558a3) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0xe65c5388)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 3 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 49] (by decide)),(inc h 12 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(prev h 15 4 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x102a03) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1fa3ec758db)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x17a2744d81d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xb2d5e2ba)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b235464859)) (.fork (leaf 0x13625449883) (leaf 0x106605262))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x7a0ec1682b)) (.fork (leaf 0x17a2d459835) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1de39c6786f)) (.fork (leaf 0x1662ac51883) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x10616d) (leaf 0xd259d338)) (leaf 0x1d636c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1be3646b8c7)) (.fork (leaf 0x19a2744688b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x17e27c4d897) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xc357f2fc)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1722644a889) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x17a2ec5583b) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1722c454889) (leaf 0x145683286))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xdfdb824c)) (leaf 0x19e32c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 0 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 90 [89, 94, 26] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(bitC h 53 0 2 (by decide)),(prev h 9 6 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(prev h 5 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 13 5 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1aa34c62895)) (.fork (leaf 0x13224444809) (leaf 0x12c828))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23a4728a9)) (.fork (leaf 0x17a2744681d) (leaf 0x126645274))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xbbd702de)) (leaf 0x202304588a1)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1aa2744a815) (leaf 0x10c611266))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x2023c440871)) (.fork (leaf 0x1822e45b8b5) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x108a0f) (leaf 0xd9dac248)) (leaf 0x1ba3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x19e27c4788b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16e2d459893) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e23b4668ad)) (.fork (leaf 0x14227c4e821) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xcad8e240)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1b62744d81b) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1da394668c5)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1762bc5588b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x128820)) (leaf 0x1c234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 3 3 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 11 7 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 7 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021fc2f83f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x10613f) (leaf 0x1f63cc758db)) (.fork (leaf 0x1de2fc588af) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1d239c72869)) (.fork (leaf 0x1422744681d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xb6d66234)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1f636c6985b)) (.fork (leaf 0x16a2744a893) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xbe16c2784b)) (.fork (leaf 0x16e29c4b837) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x141852))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0xd5da4346)) (leaf 0x1d636c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ae34c63897)) (.fork (leaf 0x19a2b44680d) (leaf 0x12f82e))) (.fork (.fork (leaf 0x101147) (leaf 0x15222414809)) (.fork (leaf 0x1822c4568a9) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xc758723e)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1d239462865)) (.fork (leaf 0x17627c4e89b) (leaf 0x114621440))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1f62ec5989b) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x15e2b45582b) (leaf 0x147e88288))) (.fork (.fork (leaf 0xfa1d439835) (leaf 0xe2dbe24e)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 1 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(prev h 10 6 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 6 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 26] (by decide)),(inc h 14 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ea3544a855)) (.fork (leaf 0x19623445883) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x6604c)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f63bc7586b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x10a163) (leaf 0xbfd782ee)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1fa3746689d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x134838))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1722dc54839) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1e61d439853) (leaf 0xdcdb224a)) (leaf 0x3b06e0d019a3286208c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1a224447889) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x14227c1081f)) (.fork (leaf 0x1762dc59893) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1822844e891) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0xced96242)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1d239c638a7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1f63ac6d8cb)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1da2f4588ad) (leaf 0x14d693524))) (.fork (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xe7dc8250)) (leaf 0x1e234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(bitC h 48 0 4 (by decide)),(prev h 4 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(inc h 12 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(inc h 8 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 15 7 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ae35469853)) (.fork (leaf 0x1021e42c839) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x13a26c4681d) (leaf 0x11de34270))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xb1d5c2b6)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f23646b859)) (.fork (leaf 0x1a22c448889) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xde19c17827)) (.fork (leaf 0x1722d459895) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fe3bc738af)) (.fork (leaf 0x15629c51883) (leaf 0x1408d0))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xd1d9c244)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x15a2444688b) (leaf 0x12e82c))) (.fork (.fork (leaf 0x107145) (leaf 0x2402803004003004)) (.fork (leaf 0x1822c4578ad) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1d632c5586b)) (.fork (leaf 0x1be2fc5089f) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xc2d7e23c)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1b22644b889) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1f62f45d8b3) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1722a452889) (leaf 0x144e82286))) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0xdf5b724c)) (leaf 0x1be3446784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 0 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 9 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 5 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 93 [94, 89, 125] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 13 4 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x18624c41803) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17e2bc5582f) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e23a472869)) (.fork (leaf 0x17a2744a81d) (leaf 0x125643484))) (.fork (.fork (leaf 0xe619431843) (leaf 0xb9d6c236)) (leaf 0x2023045e8b1)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1aa2d44c895) (leaf 0x133836))) (.fork (.fork (leaf 0xe615429843) (leaf 0xee1cc33863)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0xd8daa248)) (leaf 0x19a32c6288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x19e2bc4888f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x13a2540e815)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1822844f89d) (leaf 0x13466127c))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xc9d8c240)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1b62744d88b) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1822f45d8ad) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1762bc558a3) (leaf 0x14968b514))) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0xe45c124e)) (leaf 0x1c2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 2 6 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 11 5 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 7 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 14 7 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b635c69893)) (.fork (leaf 0x1021fc3785f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1de2c4578a7) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d239c728c9)) (.fork (leaf 0x17a2844e88d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xb5d64234)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1f637c6d89b)) (.fork (leaf 0x13a2644a893) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x20230440841)) (.fork (leaf 0x1722dc598a7) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x2023c4748b1)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13be70280))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0xd55a3246)) (leaf 0x1d636c678cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x15a2744680d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x12222408809)) (.fork (leaf 0x1e22c457891) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0xc658523e)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x13e2744d893) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f23d4728d5)) (.fork (leaf 0x15e2b45588b) (leaf 0x144858))) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x12781e)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 1 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 10 5 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(inc h 6 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1b235462895)) (.fork (leaf 0x11e23445883) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x5602c)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1da3ac5586b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x12964b276))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x11d88a)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ba3546685d)) (.fork (leaf 0x16e27c4b893) (leaf 0x10de14426))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1da3345688d)) (.fork (leaf 0x1822e45b899) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1e634c59873)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xea1cc31853) (leaf 0xdc5b124a)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1b235c6a899)) (.fork (leaf 0x14224447889) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1e62d459893) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e23bc758af)) (.fork (leaf 0x1c22844e899) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0xcdd94242)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x17627c4d81b) (leaf 0x1378be))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1da3ac668cb)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17a2b45582d) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0xe75c7250)) (leaf 0x1c234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 41] (by decide)),(inc h 12 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 8 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(inc h 15 6 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e6354698c3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1422744a88d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x10115f) (leaf 0x11a804)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1be3746d85b)) (.fork (leaf 0x1a625449883) (leaf 0x107607262))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1622b41882d)) (.fork (leaf 0x1ea2d459895) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1fe3bc678af)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x123816)) (leaf 0x1d63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x15a2744888d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x11620c05803)) (.fork (leaf 0x1822c4578a9) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x13e25c4781f) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xc4581300)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1722844c889) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1da394568a5)) (.fork (leaf 0x1f62f45d83b) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1d22e454889) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe05b924c)) (leaf 0x19e31c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 0 (by decide)),(pinD h 1 0 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(prev h 5 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 13 6 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ea35469855)) (.fork (leaf 0x19224444809) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x5)) (.fork (leaf 0x1de2bc5388f) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1d239464869)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13b846))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xbcd722e2)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1c23746a89d)) (.fork (leaf 0x1ae2644b893) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x2023f44087d)) (.fork (leaf 0x1722dc5a899) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1021c437851) (leaf 0x12589a)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1308b0))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xba16c0e81b)) (.fork (leaf 0x1762d4598a3) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1c22844f899) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0xcbd9031e)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1b627c4d893) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1be35c678c7)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1d62bc5588b) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xf21dc33837) (leaf 0xe5dc4250)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 3 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(prev h 7 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 15 3 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e635c69853)) (.fork (leaf 0x12622c41803) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1de2c45788f) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e23a4738a9)) (.fork (leaf 0x17a2844e81d) (leaf 0x13a844))) (.fork (.fork (leaf 0xce19431823) (leaf 0xb7d68236)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xb615429843) (leaf 0xba16c2a853)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13d673282))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x124818)) (leaf 0x1a2334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1be35c63897)) (.fork (leaf 0x15e2444788b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x109147) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1622b454831) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1da3ac728cd)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xee19c23827) (leaf 0xc7d8830e)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ea39462865)) (.fork (leaf 0x13e2744d81b) (leaf 0x114e22442))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1f62ec5983b) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1d62b4558a3) (leaf 0x148689510))) (.fork (.fork (leaf 0xea1cc32835) (leaf 0xe35bf24e)) (leaf 0x1c2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 2 2 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 19] (by decide)),(prev h 6 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(inc h 14 5 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x15623c45883) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x6a054)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1de3ac6586b)) (.fork (leaf 0x14227c4d897) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xc0d7a2f2)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1ae27c4b817) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x17a2d44e895)) (.fork (leaf 0x1722dc4c839) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1622a453889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0xdd5b324a)) (leaf 0x1be344678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1c23646b859)) (.fork (leaf 0x16224446889) (leaf 0x103e00260))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xda19416825)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1de3ac7386f)) (.fork (leaf 0x14227448821) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xe21b435865) (leaf 0x122814)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1de39c53867)) (.fork (leaf 0x17a2844e89b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1ea3cc6a8d3)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x112a23)) (.fork (leaf 0x17a2b45282d) (leaf 0x1468dc))) (.fork (.fork (leaf 0x105177) (leaf 0x129822)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(prev h 4 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(inc h 12 7 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(bitC h 58 0 2 (by decide)),(pinD h 16 0 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ae35469893)) (.fork (leaf 0x1021e43b839) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x13a26c4a81d) (leaf 0x1388c0))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xb155b2b4)) (leaf 0x1121bd)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1f23646b899)) (.fork (leaf 0x1a228448889) (leaf 0x105603262))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x7e0dc17827)) (.fork (leaf 0x1e62ec59893) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1de3ac678af)) (.fork (leaf 0x16629451883) (leaf 0x140850))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xd159b244)) (leaf 0x19e3346584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x13a2444688b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x105145) (leaf 0x610a212422843084)) (.fork (leaf 0x1622bc568a9) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x10112b) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1be2844f88f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x11e88c)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1722644b889) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1be35c4f897)) (.fork (leaf 0x17e2f45d83b) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1622a452889) (leaf 0x144681286))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0xdedb624c)) (leaf 0x1be3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 0 3 (by decide))⟩,(bitC h 29 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 9 4 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 0 (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 13 3 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ba354698c5)) (.fork (leaf 0x14624c41803) (leaf 0xf15db256))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023f47d8bd)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1e23a4728c9)) (.fork (leaf 0x13a2544681d) (leaf 0x125643274))) (.fork (.fork (leaf 0xd619431823) (leaf 0xb956b236)) (leaf 0x2023045e8b9)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1aa2744c895) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xea1cc32863)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1f63d479873)) (.fork (leaf 0x1111a5) (leaf 0x13e675282))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0xd85a9248)) (leaf 0x1ba334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x19e27c4888f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xa212422809) (leaf 0x7a0d40e815)) (.fork (leaf 0x1622b448831) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x14227c4e891) (leaf 0x133e604be))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x120890)) (leaf 0x1ce35c63847)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1762744d88b) (leaf 0x13683c))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ea3545a875)) (.fork (leaf 0x1d62b45588b) (leaf 0x14968b288))) (.fork (.fork (leaf 0xf21d42a835) (leaf 0xe3dc037e)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 2 5 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 11 4 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(prev h 14 6 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1021fc3b83f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1622bc5388f) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1422744a81d) (leaf 0x12163b272))) (.fork (.fork (leaf 0x10aa13) (leaf 0xb5563234)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1be36c6585b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xc214427811) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x2023c4748d1)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0xd4da2246)) (leaf 0x1d633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1be35c698c7)) (.fork (leaf 0x19a2b44e88d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x18620c21803)) (.fork (leaf 0x1822c457891) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x11f88e)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x2023846c8a1)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x102159) (leaf 0x1de39c578a7)) (.fork (leaf 0x17e2ec5583b) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1762bc568ab) (leaf 0x146685508))) (.fork (.fork (leaf 0xf21d439835) (leaf 0xe0dba372)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 1 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 10 4 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 26] (by decide)),(prev h 13 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ba3646a895)) (.fork (leaf 0x1922a444809) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xca15424845) (leaf 0x87)) (.fork (leaf 0x1de2bc4782f) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1da3ac6586b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x11d80a)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ba3546689d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1822e45b8a9) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1f63cc59873)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xee1d439853) (leaf 0xdbdb035e)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1f23646b8d5)) (.fork (leaf 0x12223c46889) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1822844e899) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0xcd593242)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13783e))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1a233c668cb)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xee1cc33837) (leaf 0xe6dc6250)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 41] (by decide)),(prev h 12 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 8 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 15 5 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b635469893)) (.fork (leaf 0x104a07) (leaf 0x12a824))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ba2744d81d) (leaf 0x11f637270))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xb355f2bc)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b23544c859)) (.fork (leaf 0x16625449883) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x7e0ec1782b)) (.fork (leaf 0x16a2cc52895) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1de39c5786f)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0xd2d9e33a)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x19a2b44688b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xce12423843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1622bc56831) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1be27c4d88f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xc3d802fe)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1be35c6789f)) (.fork (leaf 0x1b22644a889) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1f62f45d89b) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1d22c454889) (leaf 0x145683504))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xdfdb836e)) (leaf 0x1be33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(prev h 0 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(prev h 9 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 5 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 13 5 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ea35469895)) (.fork (leaf 0x15224444809) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023fc60881)) (.fork (leaf 0x17e2bc5382f) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f23a472869)) (.fork (leaf 0x1ba2744681d) (leaf 0x126e46274))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xbc5712e0)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1c23746a8cd)) (.fork (leaf 0x13e2644b893) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x2023e440879)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f63dc79873)) (.fork (leaf 0x16e2bc548a7) (leaf 0x142854))) (.fork (.fork (leaf 0x10a16f) (leaf 0x12581a)) (leaf 0x1da3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x13e23c4580f) (leaf 0x130830))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x13e25c0f817)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1822844f899) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0xcb58f240)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x17627c4d893) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1458da))) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x1288a0)) (leaf 0x1e234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 3 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(bitC h 54 0 4 (by decide)),(pinD h 12 0 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 7 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e635c69893)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12b826))) (.fork (.fork (leaf 0x10a13f) (leaf 0x1f63cc758bb)) (.fork (leaf 0x17e2c45782f) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1ba2f45089d) (leaf 0x12363f272))) (.fork (.fork (leaf 0xce19431843) (leaf 0x11b806)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1f636c6585b)) (.fork (leaf 0x1aa2744a893) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1a233c2884f)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1418d2))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0xd65a5348)) (leaf 0x1d636c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ee35c69897)) (.fork (leaf 0x13e2444788b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x104147) (leaf 0x19222424809)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xc758730c)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1d239452865)) (.fork (leaf 0x1b627c4e89b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1762cc4d83b) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1762b4558a3) (leaf 0x148689288))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0xe2dbe37a)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(prev h 10 7 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(prev h 6 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(prev h 14 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x13623c45883) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x6704e)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1de3ac658ab)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13c848))) (.fork (.fork (leaf 0x1ca1a432863) (leaf 0xc05792f0)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1348b8))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x1de33c5788f)) (.fork (leaf 0x1f22e45b899) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x15229c52889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xee1cc31853) (leaf 0xdcdb2362)) (leaf 0x1a233c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1c23646b899)) (.fork (leaf 0x14224446889) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x7a0d416825)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1de3ac738af)) (.fork (leaf 0x1c22844e891) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xcf597242)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1d239c63867)) (.fork (leaf 0x1422744d895) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1b235c6a8d3)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ee35c5b877)) (.fork (leaf 0x17a2c45682d) (leaf 0x14685c))) (.fork (.fork (leaf 0x104177) (leaf 0xe7dc838e)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 114] (by decide)),(prev h 4 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 41] (by decide)),(prev h 12 6 (by decide))⟩,(up h 103 [104, 101, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 8 7 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(bitC h 58 0 1 (by decide)),(prev h 15 7 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b6354698c3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xeadce252))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xb255d2b8)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b235c4c859)) (.fork (leaf 0x12e25449883) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xee19c1b827)) (.fork (leaf 0x17a2d4598a5) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1de39c678af)) (.fork (leaf 0x16629c51883) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xd1d9c336)) (leaf 0x1d6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x15a2744688b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x10c145) (leaf 0x640a813024043084)) (.fork (leaf 0x1622bc56891) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x13e26c4b88f) (leaf 0x12de54278))) (.fork (.fork (leaf 0xda19422825) (leaf 0xc357f23c)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1422644a889) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x14227c4e89b)) (.fork (leaf 0x17a2ec5983b) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x102139) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1d22a452889) (leaf 0x144e82502))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xdf5b736c)) (leaf 0x1a233c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(prev h 0 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(prev h 9 5 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 5 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 27 0 0 (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 13 4 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ba35469855)) (.fork (leaf 0x18628c41803) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1de2bc5588f) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1ba2744a81d) (leaf 0x125e44274))) (.fork (.fork (leaf 0xe619431823) (leaf 0xba56d236)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1338b6))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1d239434865)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3cc69873)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13f677282))) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xd95ab248)) (leaf 0x1da374688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x15e27c4788b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xb214424809) (leaf 0xea1541a815)) (.fork (leaf 0x16e2d4598a3) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1c22844f89d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xca58d240)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1ba354668c5)) (.fork (leaf 0x1822f45d89d) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1d62bc558a3) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xea1942a835) (leaf 0xe45c1380)) (leaf 0x1e2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 2 7 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 11 6 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 7 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(prev h 14 7 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b635c69853)) (.fork (leaf 0x1021fc3783f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1622bc5382f) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d239c728a9)) (.fork (leaf 0x1ba2844e88d) (leaf 0x12263d272))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xb6565234)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1aa2644a893) (leaf 0x10960b414))) (.fork (.fork (leaf 0xe214427811) (leaf 0xde19c27847)) (.fork (leaf 0x1722dc59837) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x2023c4688b1)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13be704de))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0xd5da4246)) (leaf 0x1d633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1be35c69897)) (.fork (leaf 0x19a2744680d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1322240c809)) (.fork (leaf 0x1622bc48831) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13e84c))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0xc6d8623e)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x13e2744d88b) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1622bc568ab)) (.fork (leaf 0x1762cc5583b) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1448d8))) (.fork (.fork (leaf 0xfa1d439855) (leaf 0xe25bd24e)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 1 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 91 [92, 89, 27] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 10 6 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(inc h 6 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 14 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ea3646a895)) (.fork (leaf 0x13623445883) (leaf 0x12d82a))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x5b036)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f63bc758cb)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xbf57723a)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1ae27c4b893) (leaf 0x10e615428))) (.fork (.fork (leaf 0xba15422815) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1e61d439863) (leaf 0xdc5b1360)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b235c6a859)) (.fork (leaf 0x16224447889) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1422741081d)) (.fork (leaf 0x1762dc598a3) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1422744c821) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0xce595242)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ee3a473867)) (.fork (leaf 0x1b62ec4d893) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1de3ac678cb)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ee39c6b877)) (.fork (leaf 0x17a2c4568a5) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0xe75c738c)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 4 3 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(prev h 12 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 8 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(prev h 15 6 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e635469893)) (.fork (leaf 0x1021fc3b86f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x17a2844e895) (leaf 0x139842))) (.fork (.fork (leaf 0x10815f) (leaf 0xb4561234)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1be36c6985b)) (.fork (leaf 0x16625c49883) (leaf 0x10760740c))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1622bc1882f)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x2023c4778d1)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x123896)) (leaf 0x1d63346584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b235c63897)) (.fork (leaf 0x19a2744888d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x12620c09803)) (.fork (leaf 0x1e22c4578a9) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1be27c4781f) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xde19c31827) (leaf 0xc4d82302)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1b22844c889) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x145e84506))) (.fork (.fork (leaf 0xf21d439865) (leaf 0xe05b9370)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(inc h 1 2 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(prev h 5 7 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(prev h 13 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x15226444809) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xca15422843) (leaf 0x85)) (.fork (leaf 0x15e29c4782f) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1d239454869)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xbd5732e4)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1c23746689d)) (.fork (leaf 0x16e27c4c897) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x2023fc4087f)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1021c436851) (leaf 0xdb5af24a)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1c23646b8d5)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1762d459893) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1da394668ad)) (.fork (leaf 0x1822844f891) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x121812)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x17627c4d88b) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1de39c678c7)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1d62bc5582b) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0xe65c5250)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 3 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 56 [54, 64, 40] (by decide)),(inc h 12 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(inc h 15 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e636c698c3)) (.fork (leaf 0x14622c41803) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1622bc4782f) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xb8569236)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1aa25449815) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xea1cc2a853)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1ca2b452825) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x124898)) (leaf 0x1ba344668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ee37c6b897)) (.fork (leaf 0x19e2444788b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x13a2340e80d)) (.fork (leaf 0x1822c456891) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0xc8589310)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ea39452865)) (.fork (leaf 0x1762744d893) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1f62ec5583b) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1762b45588b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0xe35bf37c)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 2 3 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(prev h 6 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(prev h 14 5 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x19623c45883) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x102145) (leaf 0x79072)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f63ac658ab)) (.fork (leaf 0x14227c4b88f) (leaf 0x12be50278))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xc157b2f4)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1c237c6b89f)) (.fork (leaf 0x13225c4a889) (leaf 0x110619268))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1ba3544e895)) (.fork (leaf 0x1822e45a899) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1722a453889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0xdd5b3364)) (leaf 0x1a233c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1a224446889) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x15a29416825)) (.fork (leaf 0x1e62dc59893) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x14e29451883) (leaf 0x13866927e))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x122894)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1ee39c53867)) (.fork (leaf 0x17a2744d895) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1ee3cc6b8d3)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x2023e47b8e9)) (.fork (leaf 0x17a2b44682d) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x106a0b) (leaf 0x1298a2)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(filled h 56 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 4 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(prev h 12 7 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(conC h 2 (by decide)),(pinD h 16 1 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x28c06842b786fe0e1452442b3907a28f20d9c1b301a90ac672e89191cbd0a9e4ae878712910a960c28a6303110a3e3c280d2851b136c44f428b8c7a2adc31d42898f0e2522143cc7119090a1665c81b7197508fe4f588190ebe02464368ac310cd022e045809101a5088e18f8222844b1d844c38224807328dc38c84b50cfe08fa01bc75f046d008e4838aef1215008601b8a35147225940108023006e28d414280390bae095a0aec39d02b903f674980fd1d290a1637786ff03a50a0e4dd8ae513810a061738a9d05c509f66d38dbc81cb38640728e1a84f7260c4a942639d6a098a13cca9f0791099e3528a3684cb0c7c1e1424384863afa131c2431d7909863c487ae84bf0c64124425d8e261c840e8425b8ab22adc2ad4259946a1bbc2f08257946a181c05c8604847f08fc51b425589aa124a125c3df078d092651f83f3044508f64fa823c848f28e43d78af30f59090e75c80ff1d750906341868101a508fe4f6823d8b6e1a6a118c81b046108ee51b820113de1a8405a42398aa62b1c2aa42378cfe19f406942279152089a11ac5d712a508c640c80d2845b1f743ef8a4a845328d43028ad70c05085610a8a368447088c51f4227916622ec51e829f05c9089651d87d115e61f3a111c3dd0791088651d8221152e0a0a110c2871475087e33d8a3e843b03fc2034219860a28ea10ac67b0401084e51a86ef0bc2084651a845312ca1812106c397073218d2100ca3713de1a6a0fec1e703ad07ce2d9863483e327ac400886283d327ac51f41e38652077e1f983c083ab0fd44fd8a36839b0aa415580d0839716cc2c541c38ffe200c06941b98faa28ea0d6c2a1053a03420d5c2a7054a03420d4cedb1dd505560aa8d1a834f055468c41a582aa345a0d1c1551a29043e0878c348343043c619419f821e30c20cec10f185d066e0878c2c8237046c6134199823630920cbc11b1845065608d8c20831b046c60f411d823a30220c0c11d180d05fe08e8c0482fb0474601417b823a30020bcc00b17f105d60a38ba682e3051c5d2416f828e2e8a0b6c147174105a608c8b84826304c45ba416782622dca001c00316cd052e0018b64822b2d5c0a58115169105960a58b4482c728b411d40f9945a03e2037ca2d00dd05863b0890282bf18fc55d863c82bb0e7c0adc5ad0c79055e69687631a5d055668780011a21053e2db869c827728d43058ab10c1104be5be8b7f00db12a40368a3c823b2ff406f8bfe8237306c2dc8c1c822f302c53f8c0c822730dc61c8111825e176451a410f9852038a063cbeb17d229dc5e04089818e2f52005c00b17ca2f54082800b028a051c5f28089172e2e9c5dc800b028e04645f2808917ce2f345e78bc1176a2e940a78b94820b2eac53a8bac81132f545c68a6b171d002e0aa8089028e2ea40a28b9b02762e2c0988b7b0222043c0898117023604140058ee91dce2c2a005c00b163104160828b268237046c5984117822e2cfa089c113169d043e0878b5e822304745b64089828e051408c813100062ef45df8bad174e2e5c5cc8b8f170e2dd45b38157022a04445a38b4916862cdc0448b3482af2d5c2a38b5282ab051c0a2811917a22f4c5e0814d17722e9c5cc814f970a2df45328b7e829b2f045d58a6f1759052e0a58b3301ae2cd20a5c111166d051e5ce80e1173d051608c813b171104660a28147023204540888b5916b62d4c5a38b4916862cdc0438b34828f000c5b4414582622dda09dc13b000604745b5413b82622de2001cb6100062d8a098cb6f01ba2dc208ec10f02322d72087c113021e2d32089c11702262cf208bc11b022e2cba08dc11b023a3b9c7728b08823b002c58b411b820a2c9208cc10f022a2d2a087c113021e2cea089c11702262cb208bc11702323b947718b068233002c58a4117820a2c8a08ac10f02222ce2087c113021e2caa089c113022a3b8c7708b04822b002c5894113820a2c82088c10f165204440898edf1dba2c02089c00b161d04460828b1c821f043c0888ee11dbe2c0a088c00b1621043e58f810594622c6a005ca2d161900260048aaf0015040e0048aad001503fe0048aab001503f60048aa9001503960048aa10015001e0048a95001500160028a5b000d038e0028a59000d03860028a57000d000e0028a55000d00060008a530005037e0008a51000503760008a4f0005035e0008a4d000503565188a2d1489034e5178a33148503465168a311481033639680028197173400340c98b96001a060c5c7000d02ee2e280068173170c00340b78b82001a05ac5bf000d02b62de80068157161c00140918b06000a047c4910005023624780028117122c0014089886e000a043c435000502160018427000102060018425000101fe0018423000101f60018421000101de001841f000101d6001841d000101c620c800880c3105c004405b8822002202cc4050011015e200800880ab09940024053844a0002028c21f0011013e08c8004808b038c000403581c20002018c091000900be0478004805b0234002402b81160012014c0890009009e0438004804b0214002402380560002010c0290001007e0028025000d00760028023000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x2f6a07ec0fd06bd109e72d8e6c884b396473644239c66391a210ce331c89107e6fb819c883b37446f4441b9ba2379a20ccda71b7d105e6c08d94882b36046cb43f5800a35a2003ccdf000d0eb66708006872332dc665436b996e33321b3cc8d1941002e0058c7e8343002c63e419997b205ea001c19900062eca0cccbaf178d05d6760817483033b04763409d813a319a0b2c09d18c9002e04e800b18d104560b28c4e813b0d9c0c081a10332027408a8c1686cf0594629436582ca31420bacec502e9090e75b824286bf3a941af43639d420eb207ece7b01f9067e73b819e833b38240ce41579c0e055a072ce0501ca0d9470940e581ca3882002cd2b0009065e6948196832b349c0ca41559a460552003ccf1000d05f6677817c82db33b40b6416799d2059a1aeccbd06a732a41a3cc93063b320c0d4cc6f0337316c0c6c113189105ee5f7814a8227069c089819b031a303c5f6817a8227044c61d41a797ae06965d78bc2825f2d0c09741a3968204ba0bac1a302ea0d74768417582ea3b620d1c1a903460d7476741a382ea3b5a07ec0fd1d220d8c74340fd81fa3a6a0cfc19f1d1e0d8c742419f81fa3a620cec19d06ca385a0cec0e51c49055e0ab83651c29055e0728e22800b067400281571a7100160028d46833b0d9c6aa4197832e06740ab8d36833b00146a2419786ce354a0cac195032e055c69a4197800a350a0cac3671aa105560aa819502ae34ca0cac0051a8105561b38d4e800f0554003839119fd001e0038d0c82fb069c0be839119f905f60038d0a82db06940b6839119f505b60038d0882cf068c0b3839119f1059e0038d0682cb05940cf809d1826065a0b2c113187d052e0a5819d032a05f4608414b822630f2097c16d06a604bc0b3814b02ca0daa164c5970ce60f5210cc7890f1e1dfc10c82e2858b0fd416240e781be04d408380e6857b079407a81888577190c1a3405d81ba017c02e409581be0c7407680e680f3037404a807900b903c60d880f1057a0aea025c2c9147d011e0238049009628ec4c18634844b089451d441381ba095210bc179042d10460f381da8397037c0e541e383c628fa207cbeb0ad22fa21e4c1d31516075a070c3c9147d024e0708092881b0f2451f43c1878228fa203c6a3146d10163508a3688071a7451b42c3858628f2200c0010e7103fe07f8a0287ff1f3c51d41038206103203dc4bd146201ea115c00104550ff63db8a3887ef1f4c51d43ef81be039a160c2c114790b1e1638a3c87c3037402e403381ae00ca0acc1591469054e0a98a3487ab037c2c543cb8c1228d21e3c60b14690f163028a3487871ebc51c43bf8f6628e213fc27f14750ef64dd8a3e877726fc51f4009801228a21d5c9b7147d05fe4e08a3e82df26e451f4131878628fa082c0dd092500fe01f8a3908b228d204ec17f013a2fcc5f4856917d502761d5816f17aa04140b78bd5075602740988bc7175e05b41a9812f02ce052c1b581651682297c5a1410597822f140828130813b2eac04e8bac876f08140ee415182a228d217dc2fb11460b9a0f8c76103e101be036806e876b31ac3258c6c86470c8c06843b38012106a0adc64302b50ec64bd83af929e2bd44a3436b86d62d520b7c16f17b90d7e1af8eae875b0d7c75643ab82de2f7a097c12f17010d4e1a98b90874f1ec451c43a581620d3a1d0c1871502062a1c7c3a1071e29221d1ce8912fa3a2a1a7c0dd05420d3a1cfccb90d6232ea1cccdd510ee375a1c8ccf502f233ca1c4ccc7199232e465d8caf1522329a1c3cd830fc636121c0c69b146d0df61718a6d05d90dde1cf89891475077e0ef8a3e85e30bc417f82ec841304b40f281d8840328dc25d8200824b0e74092837a82f3082438e8a3682e307ac0e941698976154a0a6c3c1147d051e2db8634828b04b40e9411d859a21dc51e411b8be217cc069411981ae110208bc5ed0bce034a07bc0f70b3e28d2087c95d05f902266c1829b1b09002e08b8377021e046c08a8c19023a05c40b4800b023205140a38bf917d22fec5d5814d01122eb45f584fb16fd02265c28b9901122eb45f5853d171d02265d38b95174a2eec5e6808917c105a60b48bb502f2031c5e4417182f2031c0b88bcd17c6002c5fd43778226310a08bcc5718aa0ddc6228117188d0dde08a8c15033206840c0c113188104560c0837702de2f8c08a8171179d0dde5fb816f17ba2f545fa8beb14f22fa20b7c11517962f240a6813180062ec208ac00302d22eda001c16f06ee0df4098800306d604521bec12f17050dde1a98b9286d72d4c2388b50800f34040038d02800b34ec0028d3c86cf352451c83671a9209c46a5436794761e0c6a543659c16233c706436394723a044b88e7e86bf3aac1698ea886bb3b2c0818ecc82eb3b4c0048ed482e305a45dd817506a605145cb416982e20d74097816886bb2e541a9cb8d097a2e3a1a7c06300b90d2651c84531152091a1a3c5ad0c750d164af894c8683135426b80d286771dfc4ae894c862b1f8c51c41f383e6034a184c8e915d623aa183c83b147902b631a80ad0c710bf64a48ad912a10b861e38a3e85bf1c4c2a942db947e27ac4db42d98efe28e2169c9d107c228fa168c0af060a0b9a164c9cd13810b163b0886c857b299c0c442bb836203c40c542b987c606d40c340a38f261e5c069409f813e)) (q (ReplayFast.packedGroup 6 0x28e21a3c1a3068d134e2698a368adb1e6c3cc80d282ff27ac0bf43e18e9625741e140a981520f822b5c9cd147d15963a58a388a1b28fc40089eb0a19158e195824e82af37d40ab45618872093a2afca3912ca114c1e1455d939a05fa2adc0b301a1155e4008a3e8a43029c062451788ce145a259c467089e28e2200c7ff0ebe1002230ca3b095a1d6c259442183ce061a1b2c325064e0342167c30505dd0a6605883e0852b1d2c230419b86ca10820c6c295053229220b5c18d03360a1c0b58c5882c70b3c1cc8a3c804b0094013818681cb14f40b140319bbe00be2908df301c900b60168031030d00a6014802f030d155633c867701a50b3e6ea82cf1bad053e4fa814e8533360c14c8d8488031d0c20042959b0a360c14a855194760e1c51c43159b062a6c6c24299862a0a6451d428f8f160a3a2a7c5e712f6253a0b0c97902c11536093812b01a109c61388a3b0f0628e2015c183005606220d9c1b10365152e14f83df0799152605383c88a8f190c2d5863c8a8b28fc1f980e0847b08f451b454390222054069438999920e246528cae8a8327ac025409f81a2027c01944f98a3e3902061c0c3017e060a27bc4f909ee034a29fc67b13de270a29ec74d147114ee38883808a73243456989068a6f1bac25385308a6b239c56688ec8a6703bc0c1452b8ebe1002294c0eb03ea060a293c9eb1385149628e8a36899f0bdc151848082e727b41d5410198d631b40b9817701a9013e0c1804f030d03a6074810107dd099651f83db04c9107e1ee814a87eb06b424443a387be0b0a1b2c4cf083d039626780e48347068c1b24155892205520cac4910329065e2488196825f12441fa4113825e068c089409d834602720d4c1a3025e06a218ec12f03460c72188c1a3025e0c42185c12f03460c2c669419b834604bc0cd418d834604bc0c6417b834604bc0bd4003834604bc001436780160d9a07ec3a301f9067e1d1819e8847389c21144219c4e10820abc4cf02ad06762678df9033914867138e2e8a3f389c718451d82160fba208c2050821146e3758510826f04cc09b80d08a2f135c2f6844e827b04f409f80d08a2b0a14663451392aa256c52545118e2617ac371450f901a203c069450d939a0ef2285ca3b08de261c1ff4509947e19ec4f783aa8793079c1e44507824e05c2281cbeb0ad22fa2280cbab09ba2eb227fc91711d513f6069874311dd13ee09c820303b113c6102809903ad13b609781a3031a0ed414344e99182227a035c06900d60aca272cd771aae3582270cd8f1aae0fea269c40315ba0e020d0c77b0f02034a0b2c0a703ce0f2208ac95d12a1002e0d181a102ca31642688115001505960b2800a89a305ac62241a3981603dc606412f947204bc22b81a28923124451c44cf9bfa12ac6fd4115822a0272266c12d09970e541bd44c9876a311a263c0f502a113160538488808301040108032823313c42338118898713b427880d28983012425f42538456093c1298a3b13060ffa25fc03b006512d651f89ef077912ce51d898308de045c05644b1872e0dea209c4b5082508d64b2823483a304e410581d0845328d44b7859d045112be117824e895b28ec4c1846f07fd093e127822a895722ec51c44a9897608e2252c6430b56057a148c29101a9052e1f983cc818f12ec43140038006031c0a544a39cba24bc72f416b98d605ac63644a18b5a242c064863c893f28ec23780ac892f324464c449581ea060a202c3dd079902d620280b50701124e3a5895d08f50fde137826901a106e651d83f715da06e2248cd1d0e9a347a247c9ef0976080405a8404891b166c48b88e289170f5406941239b9a378a026c04d02450946128822a89130bdc172448792f6051a242c11d01a9120e3ad8741080112061748a9905c90e9e1d38ae7077d0896237822488ff232c25d846f0aa511f605382f705d111ee47280c111d911e60e88a8903ad11de05d88e288eb032c05b840688e71574561855688d728fc232c3df0261118e51e874b13c20aca230ca3908a625bc1e1445f896e04121c6c38d06f511764598453094e1be4298445b8bae17bc0b88a3488b328dc2db84bb13ea0e0222ac0a1014a03421bbc377073a0ffa0a9ca3502a629f40ac442f8d6e10ba228c9cd05a60b82227c449023111362f485e501a5112e10181dc888b177c2ed80d288831104068444381d604241f7444181d6047c1f7442b947a1d2c215443f8bc21b8a21ec26715aa101221ac0a70869039e07380d086470c84191443b93da28da091c03b014a048c0194107820e0fba21cc331065e034221bc069058510d610181eb02420772219c4eb020910c613a827701a110be11686b2885b1d6c200442b947a228c15944299b62372a205cdb11b8910266c48d9e87f735746b941679aba35e20aac16702a90ea665f8cd286bf32fc66c435d992a32aa1a9cc951961066e0cd8c848227044c63143479896318a18ec11318b90c4e6258c5c86230c2c1ae8cd4861706a41a98cc0835306a41a38cac835306a418e8c968353066c0d48c86833706340cd8c72831b044c0c68c5e822705ec0898c4c84ab233c18542459036126406e8675096e09520e3c3130621020e1898082834f0ea412241a588160fea0ccc409038d03ee20480fa8007000c0cc414b80062f640a581a717e105ee001817b034a) (q (ReplayFast.packedGroup 6 0x13240b542639ade358c6bb84e08013233400442538936104a111c74b056506960d2897b0c2d05760ae80b909fd07c62f58ae5044628e20d2c395072e069405784dd12f602340bc8208811b28ec04680ab0b4106961ca81f103490926075832c83e328ec13d8a38837b1d0c24e41b3997206f465d41a5834a25ec30b41a589ba0dbc1b8837300e5039e15482ab039a03ac0734023922e008c2d7408d9476232c2378553011a00de0518036824b16e4076c0eb07dd01ce057839500e628ec075851d08fe28da039c0b3147e156c0e683c106aa08aa030c76103aa245c486404b947e0a7c23240379476232c230402b8056200401581b3041205e41b4836f139a01841b8897b009627ac4a183bd01da00dc10184a0806f27ac51b81f1097628ec03981250d2a15bc4818467006d03b61ca8397093d0186015806103660dbc1b4837312f606942e789eb0772162c076855a834b06cc0d285ce81db03b41f7834b0b722a9c48541a5805601841b7836906e20dcc4bd89eb01ea092455385d9121a16e43b183ef0456156a030c1b30b9e0e5451d836f06e6069451c839514761dfc1b7837106e611bc03088cb04a506962c5806080df07840fd81d8805706cc2e78a3f00de0aa415582ad06de17fc51c88b303660da4053855b01da00ac2538462805708240f2802a80df28fc1b783dd0261019e234844e80c3156c2e280ed0a49015e3b088cb097627d4033402b80ae018451f83dd049200ac0c18189081a0d34037414f86c6098a02bca3f079e0d2c02b840c80e7053c51b406f8326075403783f9034a01ca0d9c1b3100218520b5cc810a0205aa204cc810a0213b2151c2a308110e26151841884fb0a8c13e41138a02044a0d4c501190206a218ec50106390c462808c8106210c2e2808c810615000e2808002850f3204143436799020d9a005cc810016323465142438712090a131c38904c5188e1518da28c433204645461f9902322230dc2a31b49185651c861b03661a0c34085f10c29186e0d98a1b139a27ac4e14615943625ec4ae85eb12a509ee2f5895d14361dfc13d404b93d6012a306c8b308c5092607a83dd069506ce1248615036628ea124ca37147e0dbc1b4897b01ea0f741a58aa7049228ec306836f069a1032306c9f50ec22432023c5b1008d09261b7836906e20dcc4bd84cb0b6e17620d9ca3f06de0da44bd8249036603d41ee89f706961d84306461586e60dbc1b883690996185230cc305015e0b8a30bc5ad122e176230ac36f06d228fc4bd80f507ba0d2c48c85d90b59184e07683ee8c2327d42ba460d92322432256c8cb0959182e1428ca48c1327340348a3c86bf0d7c0b6459f81de167a303c439079918164af85dc8c0703d42cf43159ada0c546b743899d6227dc75942a39b320a8c6cc88051b350a8e51e82a31b35070665a8388837b07040de80d48c0303b40834515946e329c65985148bff28fc1ed829f0261099651f829f04c9177e51f85df078117f627c8e548bf717ac1d843a9875205520a8c1e502a1081610280af08f117e61ee81888bef0c1404d82e685d70c1404d82ea82f714040bd45f58ac235ea183ca3d1166129c18345f18f0e1e3406945e392ba23b22efcaa305c105ee281817a8bbb253c57c894c8bb725ec4a643d58be20f522ecc90915e2242a2eac0f701ea239217fc2ff05e60b9a22cca370e3211622e8ca3f065215122e7c1e5028912460b68cc319ad076e0f281da812b042c04a416d892205b20aac49102a905f6248817c875b12441d640078922001a2e6c4db1152227a2e5c77f147117260ea81608b8f16941ea80b90c81171605784dd08fd170e1eb81028897079422545c19166114c29841f18976232c0f845bf947e274c40083bc8b7b03d40f28063030516ee51f8a1d10260eaa2d1c4d90dd61b8a2d0c08500fe11bc2bc4497998e0e241cf84968b3f0f9c0c1459588de1c4c056447f8e3211fa1ffc46d07fd164e38c85b70d4d02266c18d8501120a42293c9cd0a4d163625b8552836b119c2b741af836a06bc524458b802e00440e645898ce619d4069458782f21c3c0fe449199ca07e4671409d892202742c28c60813b027463c458598d631b45478c588b07138c2274489853e12222c0c1e5015e04b41db457f85a62734163432d865a14722beca35007e07d40ac44eb8f12088e4bd895d12a506ae51f81ab08c906ce1118a3e820b13ac27780d28127126c082406790c62bec4324029913609c4172402581aa06cc0338029005a0094049457b814e07ac0e94579822e18d221fca1b0e22136421f45779436046c38884d90dc50f1e51a86430b320f1a2bac5b712f6240a2b9c069030515c60f380a703a515be38c814686570cac196855a8953232c25443918312299c0c5436b87220dac65c8cbb1966329c5488ca48a3f273c472442383ce07720cec2d3139a15120cac19d084505b60b681948923027463d44238a3e108a0cbc51f1c8500160cb8491000a35aa2b1c1971acd15860cb8d648ab702c42ad41f983f21bfc51a44fd939a13f200ac0150ac108d64bd82348a37079c0eb44c189b2146a257c1e7014e04e4225426984d20a742574437947a0f9c21b4097812e1302247c48f146d120e3c3848288b717ac22d449d903210b2219c66f093a10ca221c11f088509ae13585628a2f1e3428b43a7874e) (ReplayFast.packedGroup 6 0x28ec2a280b3016210e4127855b0a9a037c07685f106ae126c0c7854b08c515163bf8a3b0f0e1e3449f827103ca074c0938461002a153406e80d30b620d644d9848b0b21092e0258aa504950d661ac83510781137e55281308963000c18944699b2215e2205cdc10815118615482ab0ab611a20efc1cd03bd092e14f824a875f0f7c034818685470fa4151411586ca28d451c84b112f622cc26f8115075e1e343c381170936088c14f85ef03ca0f7c227814b08c228da26fc97b09be07943a5895d0a8a17bc2f3844f0096118c17e454592f60eba26fca3b0efe0452258c97b0bd60eba231c8b304e217c4127849b06e20acc1ab8462895319dc2c885a707a9100623787190951059e6ab816687f73164623816709bd0e1e4fa87611205059e0b3840109620e1c6b783fa89bf0e5c0d483a889af0c641ee8544882732440d483a90c160552049c4df012510462098c6a875b049c20c437183ca03b4208424f8552093a0c7c08100ea063a092c6ef0249019e3368370800f1e0426b8066800b001c002412f875a04ba121c007025d060612181808713186c1c445898c3636ea2bcc61b1b71027604e862082fb33740be451d98ee187a256c4ad147d088e1118a3c86e70dcc51a434b8ffe0d2a18dc3f30b91005600880148413082451e4269863609a207cc0f701f1127e04a849f0a3915d651b867909721c3c11e456f8b6a149a03cc05f00f1154e07b85008a770a7c17b84808a4f28dc25d853a88970f74098430b8242112a0aac30b02a9149642e852486bf330c1af452590be2432287cdc11b9100de38980368a0325743a588e489ff07940ec44fb83ca076224ac2f7035a12021b4c8c506d10b262d982c888670f7424a436592f6185a1a9c1e5147e0f742198353147e02c40598365081a064c09881d9024e0732276c5f103e2034a1a9c47903a6064c093812b039a177a143c28706a512b62c485be851b28643c488c50519028e51d80a3095913864fa875f0ae913761a084b704b512b651d8761095912ce51b89f509761c642db84d28963363c31143b78a9a0eda24fc0f711d5047e08f860081c7038c044448392ba176a234c54d03a507860f081dc88cb286c4bd85eb075d118e16980e088c308dc1298116889f0cc41978410887f336c0be443381ea17e2216cc750c3d1066075851c8827194463644118ab6074a200cd8d0c450ffe189828687f306440c543cf813210421e5c95d022a2b6c4a64185830a29ec0c343c7850e326a1dcc28706b907ce08b81f284c7098c3114223939a088a1cec74b0bc50e5e6358c6d0ca105b666b816c86230c440aa43778e1e12921b9c6430b320f2a12bc74b12ba095a1b8c58f0b520f521b7c09903ce0eda1b4c8a30f12227a1b1c0d3069b12dc2194037947600dc23788cb0b190cb62cb85f085470f4c20642578b3623ba106c3fb054507c639f852a834b11c4019418f846e104a0aec0ef07dd049633d843e81cf28d4229896504ad02ae51a85d712be0f1a015c8cf118a0df2011c373004628d405586ef03f207640bc897b0056175c0ad40938cf2024a055c023146a175c4af83c6811f245c05c8308811b316404740478cf607940e940238046011c1b981e503a5011e0238a1b1002149c04681f1008d02360238a1b069a1a0434185f11471011e02380230119011e01180470b9d018625588a505c9011e05580e7034a28fc03080ab024a17ac073870f08fe0ab404982ad00460dc41b9804706de0dcc06f815d031d011e0e680d7147225743bf8483008d06963b0861082bb028c1b1404782ba011c069418f81be03b406985b908da0832049c4b90125039e51b897b004628fc05581250bd616541b7897b01ce232c3b08a39031e0d52092c1250156015c51b412586de0f040558a3f03c61d840ea897b121a245a055c37306de0dc41b48a3b099625ec30b40618046173c36d8060811f0c74196408d89b2173a030c0230b9e1b444bd8a3f00c20dcc1b781a50046173c0478a3b015628dc2c0808c81570ab433c8ae1015601f406b846d0af204940e640ab8cee19e4051834b0aa9023e1b9836f06e20da4265897b0c2d01860118a3f0b9e0dbc1b8897b07820184047836f06d20dc41b9897b0996185a047ca3b0156023c2f581e3146e19dc05181c308da160c51c4061834a008c2e7836f12f60ddc030897b03c628dc33b867901460d8c57085eb0aaa11b40564377947625ec1b9836f06e20da42658616815728ec04787610ffa07540b082e30156233c05183ff03850d8e3a1842c86971d0c2164209894e18320d2c373073a28ec011844b00ae28da030ca3f078201820c7c37106e62504498837708e205760198a3908ae01ce459874b0785008e26e81a5004601cc0f280b3069a25044a184b30a1a0d344a08a1b06de0dcc1dc81cd0412037c07580ed08b210040c780d3048a0622039c023147e0aa426e836f06e20dcc4bd855b00e603b42dc85d9122d00de01b8a3a80570e7427d8a3b00ae28da011c02b069627341fc893106c608240bc81a500460e5c1e7897b093e05721fcc1a5069a0d2a1e7c9430bda179c28789c2872f27ac1a5402386c607941a584fb146e27b41b4836f06e20dcc258839d1476079427d8a3700450d8e1a581a514360d321aac95d0efe254a1a6c8010a4d0d2e1b7814d06b225ec30b432d850e)))) (q (q (ReplayFast.packedGroup 6 0x27ac20640378ebe241a003c34d147a17fc0e78a1b021628ec51c877f000e00dc36886d70cf6090451b80010ab604cc11a8a34800f17cc0034037821602bc27a8037039213d41a68a3d1472047c08581cf020e156c0008a1b1476046c1e54037947600dc38985eb130611bc2e3411f848a047c036812487971dfc4ae897912a5047e40d845e820f047c083412587ce180c2808182820f28d4109812501ee041a08fc6130796047c20f43cb823e10ea085c5eb01660f2c1a68a3d039e042c2ad81ad045e09a412889eb122e14e220fc5b9083d042e30989eb0b72107c08f810b0e2625ec250441f946e19ec29343cb947228d43778a1b09ea144434186810be2147a1a6c45d069a02cc1e581cf083e25ec30b441f812a107a1a6c5a70796117451b83dd09b228dc33286eb0166073c1a685270b72184c2ad81cd0002121409845a787960f7422e82bd146e02cc0e784d90b4e16e430981cd026219ec29745a7946e12ec38884030d7113664fb89ef081911760e484f5014e11741e54107820e28da22eca350dde28e426c85c100da0f740c180f704250f2e51f8a1b09ad0b0622483e08267184c09985b908de0b02196c3cb1471099e25b8a370e2227d433c80b48343034c0d0832c83ab099c0ea840287371d2c4e6891711d90a6e22e86f9094e2b1c14d4229946a114c1144303840e0e6c18145a19002133c51e42d184e21e243bf82d1147507be0f781028b3727dc4f782788b2f150c295456f80d215ba2cac9cf02dd0b064c18634823b08cc08e82c082970b4c4e6814b053e28f22c7c97b02b516364bc8946883f073420f457793d6163456f83aa881700bc2058de089bf09b42bb4445947e137c17043c5946a11141e244d989b211722bbc29f0a6d0d5e51c835707f9102651f823105b502360bd808c82d710240b58a348897112c51f42bd87ba0af2263c4db118a096a0a0c1110281045608a8a38890b19ec2bb43f186520fc2203c44b147d095e4f08256878319c424240cb816e032a1ddc4c7147d04261988108865b17a4196424b849628fa151c2a3147d07c63ff81f084f328fc13c83c082df28fc1dd8aff02dd0a0e1418a3e845728dc1158406809b09bc02640939006024a1a6c80306990efe1df8dd48b1b05fc51f458b85a6273c304852882cf059c51c41d583aa26b41e0450b8a1628fa063c9f5018d0ffe2cc813a811b02341ff44e392be138a277c4bd0471121650d84c0849316942c8824884b328d44b2845304b10fc61f9854a877f375c0b1848485bf119c27782de862f0c5c13683f0874f09b430c435795660efa0dcc7fd06ad021e0dc8087074d0bae17b82ea8b07292415b838c826704cc077810685fb257417e43ff98b228d462283b507fd15ce0f383df0ae515be1ef804e8a571d042954565814e14ea298c3991b59134e51b871109a5098651c874b1472257413041f983f207ac298451592f6177224bcc990a2a32d424b40c1930e03022aec1110c091516138878905011506229896f0c1d14de17b809a8a6b28fc1ee8319026114be51b8711091d055665381548a3f286c11a410182020ed451a4173947e19ec0b9450b8cf60eaa280c0f7042513fe51f8a1910260b6a278c67102e10a364548813051913b651f89eb0b750d961b28a34899b079c27843f1870613321d9c13d06dd0a6e45984530a5d0a4614d82908387070c276430386060fc41d944f384fa106a065c0cb045611d2048c87701210a9616982a4852b28e4459829514710936074824d01a9138e48b88eb0b31135e51f88010a810d8e2ae8a3e837f070c1b141bb837e06ec06a44c786520a8a24dc2d30a6906c605b80cb080504d604c849a821304d4084815c81e706c407982a4893704e4105842282fb330c0be448b946e27d42b74465922e118e05d83088053138c01440c58ad2031221ec43d146d11363828406882700b406a430795f60c1a1fccd9107110e7e1d4839f08250f0e2b283c287b728e44ae894c870f0bcc18082e886d30794227436583ea131a1adc789143e252a1acc86915da219a1abca1f09e60da2167c33506660b3a00ac0230029089651d88cb04490d4651d87611196142a196c46d0b050b3e2ad85ce8407080c27f409b81360b3a185c12d0af50afe2b18d7a849f04b42b84249889a122a115cac504cd04a609480ec831f04a41244147889a034c236870f028d060616989cd026105d60c08174818316dc1c340578ab60c2a00ac3651472015c51b801508ca0d4426b874b033a178c28080c081ff24a407f41159166024c1e1844901a5015e08a8015147225ec1e586dd012617c42d883d50b2100a645984490a6d005651a8057146e0d9408a8a3912ba25ec00a820900520a7c4f0874b031e0f6c280859a831f0fcc4ae814b05c20c64122832d0a3d00a61f981e50a96093c227401591660fcc3a5895d12f607941ab81e50efe28ec54b8015016602c421c83ad045500563bf8a3b04e207941f9874b12ba11e40e9812708c200a422880150baa15341ac818f00da0afc1114357849e113c0e98419033a152c2ad82b30002126c08b894c849f17bc4a6418f87f20a6202bc365146a25ec51c8115031e093c02b80b3016210e451a81e5152e08ac0938a3506b603b202bc057147508ae05884610ab60fdc115424f83ca25740e985ef1299063e3a582710efe) (q (ReplayFast.packedGroup 6 0xfac1e64125943604920b0cca7074628da05bc76112f2243405b816086af139c50e808484f322a43c48278805f00bc1df8dde857f0afc1ab43819ac20e021d1c3c707450e0618d8380876b245c477434b8ef60d2a042c813010905ae183816a875b20044e1416b98b22f545e08503063a05aa1abc4e506ad0e8e657828509210e7e03483a286ef17c41e5437586ea28f2063c5d306ed028e46580c6810b22a40e8408181020214051438987d20f4c1f8434b8e821272111c8b3044505ae5ea840f02d50226044855085870fe418a834a814302841fa417b82f60b0c623430798b20c1a1c0c46906ae0c5618a8d7683bb04b40f281dc821304241064041827e01020b5c3c7099205aa1b3c31f06f50b8622b8a3882f705ec216851d0b0a0b82143c3b906bd05b6143849102da0a141b3437585ee10da176cbd50a060c72101c2710f120bb2090c121040508a637c822886db1d2c45183fc86cf32941dc4359946e1c3c1c0417d946e329c1428caf02f9000e001842d0a3a1614258430782aa318428e82c3188e12c2104ca3d0e9627841838208800b0d9c002411382aa044a1abcd930af10d366c985888697364c1c443479b22162218dc5631af90c4e2b0831282db33140b6409d813a3272005c09d001505ae0b58c9a82f705ec1a341a382f6068a001c003068d08b64b7822c830f0e840c343198cda0f9204ac54d0129047608e8a3c81ff1e2407f430984da0f120bfc17f147d0bae18c8a3e839727340e542c5902616820a8c151147d094e407825283e31e1c0f840cb819628da13cc8c50a86227a13bc5690a4108b62ce89170e96278447741f78f0a204429541d18efa13a2002c36b000906a60f583b4800b0eb4002417393060cea0aac0030345054650d8172828f07940e941098352042208ac06907be14a2084c39f02a903fe138877f05d628ea077c987028d039e25d88c510c5038651b83d50b5612ec20140c981320742047c0b901920c22043c93112820dd41bc836d01fe28e43a5826d14760de41ba8277126224e44a18941143628545058a3f01de0b4c4ea818101c20734156834b01be021c11686e7022a039c51b808f01d903fe0a8818104f207941a6408f8b720c6a043c9f714721d2c51d83fd010e20c40698359097228dc0ce808f058903be51c874b126225041ab8a3904da28ec13b8a1b147e0dd43a58379126224e44a1894101fe1b3c0fb834b14721d2c4fb8a3f08f6101c0e680ef07de16e418d8161146e04242aa846d015907de07083dd08f503fe13b8a1b147e282c50a8a390e9609b451d837906ea24c423d840707ba073407080ef07de27dc2dc831b146e07dc217887301fd054651c874b052a01cc51a84570baa054220ac81d147d10261ef83f186520f321f2c5e50b450f8651b87190b6208020b4c8c502d1094e33f825283ef28dc217844d0459040e1f281f705ea040a04ac09501a10f5635c81b7146d04ee51a895f02750f1613882fd1471005651e83c500290f2e1f08a38878b14f415943b5825a074a161cc59076a0b0a1d6c497087d0e763c3852a872712ac240438b83fe07821aec38b07262922046c08d06b90e6e2f5834392f6254a196c5eb143e13aa191c33108850c661ee831908190c4e20a8417062a35ea188c09303850b860bd831285bb287c11a410b943e042a161cc610859092618280c1147501fe51f829f05c101de03b807f010a1a04124427985ba074a079c3e701e5087652489190439099e50d85fa808f04b405780470b0228da0fdc1fb040e292212cc67b03b1075638c84bb03a908d63c482fc82d31c640b44215939a124a0f1c97b1215077e136832c839f3244142831083970b4c30482c2839327341ce41ab81ee23a201bc7fd006e28f205ac577147d023e48b8524806f204c40b846a8013286c51f4007811e28dc0e580370646023c51b84bb0e2206ac27a8007011e28dc25d8711015e08d40e780b50dba00240ef41ab947a166c05a867b049500de2d78037011e28dc25d871113ea16bc20186b90176035c03e80b50d8e1b74269821504ce0c8c00384f5039200241a181ab147a077c0578234835728fc0d583df01d606220efca370b5e100c35986b70a2611920e7c08f13ea28da0e5c4a9146d00de51b891704ce27d401b80d2829728fc1f98278811f28e404782590166047c19183ad021a286c2fd410d83be28fa047ca39000e0c8c0e780b3016209644ae8517023e023c1e2810d143611041cd8001048227ac1d583cb0461023e3898517023e17ac4ae891712f616b431e80b9011e23a44758a3d0e82078c2f58a1b0482072c0a5840883c728fc14f81e2879716442d283d487370e6c1f88a3c878b28fc0f183f3039a038448b82d3093d0d3614a8a348317034c1478596830f061c0c582d30aa501ce0398a38865b09c41964343946a257c22383c4867b17c417e4327947e1a0427643238bd60c8c05980b1065610e451f8a1b076228e2192ca3f0d0613fa191c97b0c2d08d62b388bf0ab104ce3c4895d129100264f8871712ee0022092c595147d001e0038125147e0c94193855a824b02c400380b3064628e450d85fa823f25ec30b411b867a0d0c0c1410b8bd625ec4a340079472001c16e844b000e042c51d826d143617ea085c10b1436001c16e844a8217001c138822504da17ac2c6410793ee) (ReplayFast.packedGroup 6 0x27bc25d82530e3216ac0d88403017613f2069c381072e0582046cbc102ce0ea4281808c812b20641ce409384d20252033ca19046900a60018a3f1472091428b8067103208c408b82c880470d2c01440159c6a36dc02b8dc902ae065c018853100c5000e51c80230006005412289b10a2e019e1ce81170592034a014c11702e5008e08f80030496082451c4015802a089451c4015802a28e4049800303e200a403381be802b28e40498003002a0a6c51a40158266024c00180dd13a620040978a391166129c14d828d028e0e0c18f812d04da0d9c1c6806f0046005408682af0225051e122839f147104ce0498003147227843a5895d08f5037651c8093000604bc099820904ca03741d841338e9627844ae848c804704b41c1802306cd04be2598002821f245c12b410d825a0c0c136829f05e204340a38a49056e0b54099410d85e20b9417a81fb03c22922049c10f012604bc0868a3c828f09b414f82f10502051a086c003078228e4086812d00de09b414f828d05e20b3c0a3c12d060609b414f8113056e0e3452482f5026707b42e1412f9472000c51e8093021e25740978517026609e42f384ea82670a7c51c8003021a04b4037830304da0bc4167813102260f5c2c1412f898204cc10d839a82270f441d1410f8966000a086c2291469024e51c83b11472000c04985e7048a0cf2049ca39076228e40498a3d00060374259800281bb175c51a85e70bde047c102814b065e0cc408783090ab61e1c2a285f1044e09740e98341119e037424c84b703f208e40d284390295024e2fd8a3880db17cc3c6894880c710a420540578a1e0d1a003cdc10689000e0318147023e06ec001816b00da060415582a9000d000e08f814707e606ec031816b00da0bac71a8a3d073228e43a58dab050a25745e081a31922002c04e8d5717aa000c28181b9038237ac097810d0efe35bc6e084a30126329c0be8caf062617d413e8113030a0aa408f814703760c8c02b411398b207cc18e835f0366048c0ab81131ce20ca40ce847a82270e6420d819b06d60c640ba81630225061651c81bb02d628f408f814707e601b4175874b12ba114423d410d8376018c51c816b147a047c0a383f300da0bac3a5895d08f60b4c2e8810d15b6120a086c10f147101b651e8a390e962734086806d12ba0794219847a82d728e408f814707e60a7c20480630496286c2fd414780c605ac0a38a3c812728f404985f10951060651c8a3d0e96257429a844505a611ea0b5c11f0496018c51b867b0a5d058e62c8503194e28dc5e08263072e0d4c62381ce828f28e40a3878d02c5051e51c895d00e611240b1410d947a200411141078c8616642e9854080c706ec51c81e512ba018c083812708c2047c12584450a6a28f4169874b08f5041e03181bb028e02cc0b5811f06d2041c20c810c820f28e451e874b12ba07941b48a37097613ec0bc8181055211841e580eb0b72061427d817907ba041c15e418588f60b4c0838184830314d40c0847a830b0f840c441838be20b020b5c0630496047a031ca3912ba06ec0f282e10376060c09585ef023e28e44ae8517030a0f7c09681e500021d04144854d1346018c0b5418586660f7c1e280b100c60d3c23c819103090cce51b8719046e123a170ca3d0e9620044e6822300da10cc23d4183947206ec0f28183147a20044e6822300da10cc24941838376047c1b48a39028e02c405983c5146e152c1b0837100020a1a0b5c5d50305000e2818bd517823264001816a85030ccc19a855b050106ee51a8a3912de114c2eb8372834b0b840d2418d803606ec0c643118d06206c1d54163946e07c40b18310850309b414042cd876e28da0b1c5550915038e6ab8d6f147637546eb8163059a038a005c09d00150afe1f3826907c906ce15f81b308d10f962de854c86a725ec2eb815b156e0aea15eca3f057a0d4c1f0c3d508050f4e6b785f484bf097c51f43b78cfa0f821cfc1f1073d06d608b81b485db1384143c4590a2e08da0f9cbc107a504265e082ec820311c40f940e38202038c08441b39922007400d81b3072e0a1a003c00703ca0eda1e9cbd50a0602321e5c1e5089e0dc21e2c3df07e60a7c3034385846e12d20cbce3d032e0f141e58384879b089451c43cb856239a21e3c95f0bae253a1e2c2b106d50efe15b835d06f505160f281448773286c16d416d882205b20bdc1a302f50e7e08b83b0824b049405383c8816b28fc4098a1901690c562fe8e710771028e3b080a282270c546da839e8007000c268811287730c6473483b902e90e1607e83848773067c18a439f9b92067c0188e691c7a0d321c2c175033e053a0cbc1971cad0dae27c8426869b13e472b43479b9e37921a2cdcd0839002e005836a81fb3a7407e414f9d3a053a18cce9f01f90c5674f814e84f3136c13c40a180260282139c39f1479088e1118a3c82671c4c18c404184e60102081c3850205049609284350265044e089842c845b25ec2f5894e826728dc33284bb0e2210f43554125862a28d42f08125026628e2092c125147228d41164125824a28f42b28a35062a28ec2f08979068a172c51d4315895e28dc3328458843719bc2f84133943e04ca044c347062a0d3200fc5eb1306251a00ec01f003a022200dc01900360222092ca3f0ce20492041c08304350db61b68a388747))) (q (ReplayFast.packedGroup 6 0x28e41258a3d08b6260c043835480470f6417c81ee80330ca451c8007003200dc011826d1476093c1ab8a38804704c412582d3147a10ac451852304c1006605781dd041e160451b812d0716001c011824f09be026c51e82f300520062011c007015e0774107812d0716093c51c8a3b007e0bdc17982d7147a0064018802300ee03c201fc0af03ba083c096838b049e28e400382ef06020d5c00cc32902620eec1ec83be801f17bc2e98570800f0aa415580070a9a003c51b84cd027a006436680aa8033023451a400f815e0aa41558007026e161c2a68a350222163a003ca3912ba0a7c51e8a390e9622cc0578423041600fc024800706de28dc0bc85710bd6091c155800f0872129451a80ed01d616e42be815f0ca1001e51c8081007e02bc1b78571053e28f41568a3b060a0bec3a5801905a60acc51e80df0a4615d40034019815e022c2b8842303fe01240408a391476116c155803f001e10e40bc8019060a257414f8a3d06de28dc01482a300861364032836f146e02bc21181790416116c238848680cb09fc126806508420382021c97b072a0d6c17f85f705f20e3a00cca39010200fc155800f009210e407480af0846083c0ff829f147a006404b82a3008600fc155800f009210e4057842304160dbc51b81790ae2079c04f815d0b7217ac06380dd02bd027e155803f001e012421c8a3912ba0a7c51e874b015e108c105836f146e05e42b8809f09b20b4c05d8a390ae21b7436b898306a902ee2d580cb08ee08aa04fc08b06de28dc0f385ab018e28d4075803d02b2027c0bb86d702bd027e23a822b07aa02ec15288e2808728ec182804304420a44149829714920f6417c81ef05ce0b444b8836c812f0dbc51b8571053e00a451e4081807e02bc211820b06de15c406f8a370aea02044bd81de810328ec04080ee80930dbc51b89f50b6e245c0f1403f815e0aac01f83f7086228ec4c1845b14760cec51c403f821e0734057829f147a0aac1548097146a28e44b2803f012e28d405784230416116c1b78a3702f2129201fca3b060a012417d809f007e0f0a04bc0af0846082c22d81cd02f2025c25f8a3b08e2260c056410f839a035c057842306de28dc0bc857114721e1c2aa823d06de12ec51b410d947e27bc2854109947e162c0bf41078a660342081ca3d045e0dd2080ca3507060d9207ec1790e1e075a07aca3d05ee09ca05bc9f707e602da06eca35007a05dc0a940b584de25ec06b8101097d022e51c808b147a043a045c08b016a029c07a853b143e17ac2758a38816b02d451c810e816b037407a808b147a029c29d8a390f12116c0d48482811728e405a8a3d0a2e022a05aca3f01ea03740f580a705ee0b1405a8481053a0a842a681d309e2006a07aca3b05b20d42078c8a3102613dc0e840e3814e09ec07185ef0af5038e4c1827b03520cea06ec125012a28d2059c1ad0a6d02c625b818a814328dc0b482cd098502562eb897b0111024e4bd81b4811f023c14540639c92018a046c97b078d022e51f89eb03e212b2044c2bb156e056a031ce350562018a037ca3512be28d432183fe80c7109418a4057801a0282018ca1d05c500be3778106805320044e68a1b0a7d008e3c881bc80370ee451f401592ba0e6a003c3771471000e0038003147e286c0018007147228fc4f5831112ba0e6c2f88076801728fc4f589cd10020a0a003ca39000e28d44b784530bae0dca003ca39000628fc14683cd00520794003812d0016048451c8003028a07640bc8015147a01bc4ae811f0206081c05880b304da04b40f283170656063c26581ad01a20dfc178826b03f606bc29e82b907da0f8c1c882b5043a06aa00aca3f09ae245c4f5897b0392250c18b84a0801700a400381e5025a07640bc8145000628fc51c8a3701ba0bb2003c113040a047c6ab8bc117aa00a46488113024205ec64c8ccf18b204240b68d610346027424b843f0636000c142801b194e0234044802f147a36b46da80570016090c18982c3000e37ac0ab819503ca03c451c80230bde0afc0b98d6f0029008e6ab8bc117aa00a46488113024205ec64c8ccf18b204240b68d610346027424b843f0636000c51f82850036329c0468089005e28f46d68db500ae002c12183130586001c6f58157032a07940788a3903b2074c0bc80b30162024c00a8d6f08de232c01184b7047100566f58dc1002900be01481131472000c51f850d005e047c0f28031057e074c05980b10126245c0e44031939a1d2c40088b30a2e02544ae82b301160ed2017c1c9122d006e5e08bd50a0600a46488113024205ec64c8ccf18b204240b681a3013a125c21f8d571ac20c6c005824306260b0c51c851712f60a140018a3f012a39c44f582b11bd6079420084bb021a1c6411b8593147a36b40db83810722001c07a8e35033600bc6ab8a3907f6006a017cdb500ae055c1b580fd02ea053c0cf8e69069a38f4031802f18b2038c00d8c46805f143c018401b8bae151a00ace3517aa39c46ab81f3011a0ea46da801500ae37241068157003600bc0cb4113946e28e40018a3f012a0a1a00ec01d0319043651c8a3f012a22cc40089cd0a1a094c1c2867d0305037651c832b0a2e28fc51b80dd097628f40898a3713de0794000855b025203ac2dc810d0721044e11b848e821b0f5420140dd8a2e28fc4ae8a37076e) (q (ReplayFast.packedGroup 6 0x2e41454037800617bc003802709ad00ce0f38072805328f414e81028043152400140079472001c51a85d712be114c1b94007800a001c0148003147a008c2628a3908fa2a6451d8003000a038c51f4007805200cc0018a3d00d20bdc02982d303ea01ac003803d004200da019ca390006029c01d816f006605c201dca390bde0ec2003ca3912ba000c51e802905fa03fc17b8203119e01a4003854f05fa1e1c26e833c8067257403686d7054e00ba014ca39147a01d403b8079005228dc0218045067900a651e807500ee01e451c895d005201b401786d7051100a651e800300ea01e451c807b079e076c0bc82fd04e21dfc3c38a3b005228f403a841500f204240014029835a00ec014803308e211cc26a804c80f7049c09581ac80f3000c00480270a0e04ac0d64077947a0a7415084150006153401382da80eb029c0014019864a0c9c2b68019005a042a00cc325064e15b400c8a34809b029402680b480b301f403a8092804301640108a3e805728dc0158a3e80e701ac2cf4047800a011a038c06b084101be09e857080d7022c0014035806a28fa018c031147d019e4008a3e80cb085451f400f801e28fa013c027147d018e4f78a3e80c30b3451f405d810a28fa023c047147d016e12c8a3e80b3182451f405584f628fa029c57f147d01461008a3e809f08fc51f4039807228fa025c819147d012640d8a3e808b19f451f40438cfe28fa01fc005001500de0278412806b273450d83ac80630b34082400f946e08dc38c800e805f090451f402d805a0c2c001402d947200140168327016217a425b832703160a3c2248118805b00bc0028a3f005a231416f824103ee28e2017c005147e204c50e82da805b00b42c08a36805b001451f8813143a0432015c67b13de0d62014c2f7014a00ec0fa80690189009e50d85708047286451f40218afe01540e5401f902628fa00ec1110ba6074a007ca37097608ea002c0051471001e0f38276800b001c51a800f12ba007c0028003014e116c116897b04ce1b7422c8435023e16b412f808e800f00140038003003a1b3405584350129007600280070dba1162003c00f01190016002895d1471001600180a7001e116c28a80070006029c045800f02ca333c6488bd502aa02741838497087e116c51c8d57000a05cc1e940058006022c05381fd005a28d40f3850708c2001c007816502f200c42408a39003e02fc01181871922333c5ea830708b6055404e8497087e00846d58dc11bd610cc71a8399000a355c18984f30336007401582710bb5007617c8571025600740108dab003e0e646678003011632440038bd502aa02740b28307092e10fc002831309e6079c0168a35086638d40cd800f014e141c2308c59188e12c40fe85710a0a146412d84bd0976061c02e8a3701a615340c98123029a055c1978062803b01cc138837d00e2009c02e839902f2061c028801d08d2048c0ab8063087200a2013c0510322009c03d8083042d00b600180a708b601bc00180a7003e00b40f3850708c201840178003014e022c0b281fd02f215c40a481e70a0e11840188481017e030c21982d309c500c622d8a3b130611bc056402f9472114c130402d84e20a52011c01f14721d2c0078003014e022c22d81fd03ce200403389cd02e628ec1c9806b030e008c08d8405032628dc1ea85ab03a9008e51c89cd0e96257423d402194720084001800f014e116c3c4897b07b5008600180a702ca116c0fe81790a7628ec4c1846f0159007e00780030116079c51e829f07be15cc17b80690ade03d407b82c70a7a00b402a80d5003e148401e8021147228d4109857102ca00d40a081110286084407d852d01f2157c081810704e21e2402b401f8006022c0f38a3d0ade0f7c14f82f700d20b1c01680f500aa035406d8023003e003c2b48053005e0b7451c402f800e000c51e808b014e136c2b980f7001e15c40fe817908b6131c23984bd074a153451a813b0c3a157200fc003011628f414f80f50ae60cfc029804505ee0f7c03482c700aa003c0538007091214ec1748271147600bc03f801f061e069c072401f84aa01c40fe8a1b003d00be552805b066e09540e383388047000c04581e7147a15bc1ef829f05ee01a4163802d01ea015406a80d901b60ebc02c80a7000e152c0118a3d00960a3451c40238a760ba451d805b04aa0c340cc83d5016e0712007c0030116029c003800f146a00bc08a80230006029c244824f065a28e2011c29f004609b42188a3b00ba11bc46584ee805f003c51a80030116079c096802f014e008c01b8329006228e201bc97b0c2d00c651e895d005100be51a8101017a10ca014c21509260b4c0ce840d146e27dc25d85ab0362118c201402382f21c4c0fe400f8006003c1278a39005d003e001800f00dd001e00380028033174c50f895f0685001e00c80af08b6001c51c82190905006600c8023052a28e400380af0431008e0118a39003225bc00380af147a03d426f84890a7a0d2451d4023800e09d40118a3704da28ec09a8019001e02bc2c384a4804701e41d94019946a160451b8019004609b40608a3a804728d42c08a37003209241278a39000e0cb41be4019815e28d40ee820f025a0e2c003832900320e1c1c482b700460d741bd8007146a00641d38a3b1472093c13d8007146a00641d38a3b015e) (ReplayFast.packedGroup 5 0x2000c02a8a388007000c00280030002029c0f3854903a604444c38088800b28d4185800a800328ec0048003014e0004003826d147a01cc0098057001a01d451c8027002a0e7400d878d005d000651c8065000600440058001061628d404a4001800200fc51e40018006002c13682f700020c8414e822f04a2001403483e7001e0b2c01b8090800300fc00040138012000c26282a10279000600180090002002c00b8455002609b403581e7000628f41f380f300d2001c2cf8025008206b42624017800601a401940138026000c03480328027000c11982f700d20f9c1ba811d009a06b402280d7005e006a008c003000212bc005400f8052000a006c06f000500260118a39003e002446285cc80131e2451c40018016000451b8719001a004400b85b7009100060018009146e12ec0f38719005601ac03180210032039c0168013146a06c400e840307aa01b40078001019a034402f83a1093601c2010c003146e029c01580a31476016c0098495147a00840018a370056016c05383c8804301640308039038628e200ec5ab146d002600580030012079c51b801d0272082c0648053146e018c01a401d8006026400480210056079c51b806301fa007402789390a8d008651a8047005628dc03180210095005e001803b00dd002651c80090006001c04c81e70062005c0158051146d005e00981d3027e005c51d803d09b6017201ec003000e28f404c8073007900c6001802b03ce28dc02881d68013002400180070132079c009803103a500f60018069035a034423e80cf053100c60118003000e04fc51e837907e9005e0018007147a09b405940138006004c00b806e805700ac0338a3c805700ac03380068057000c03a8a3b00d20bdc053804d003e13141748073147200f402180310056146c03780cf015100c60018a3b00620de42b8402b834228dc06f85b1086200ac25e80a880eb007c00180a7099d01ce0018011002e09d41fa4031946e00c423f406d80fa119c0364005800a07a202ec00500b900660028018806300140184009800a0022011c005004500d6002803480ab001402a4067800a019a032c00500c900ae002802a801f00140074027800a009a031c00500c501b600280a1147d006e002801a80c30014030405b800a0542029c00500b501460028508809f00141b1404d800a1052025c005077901260028050808b00140274039800a00e2017c005005d010e002804a803f001400f403d800a012201dc005043d00de0028556804300142b5400b800a001c005897b000e00dc2b58021147225743a585ad076a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8a40080000000008200a000000004000000084010000824000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8a40080000000008200a000000004000000084010000824000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8a40080000000008200a000000004000000084010000824000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [50, 53, 59, 76, 86, 91, 122, 157, 159, 169, 175, 215, 226, 229, 231, 235] 0x8a40080000000008200a000000004000000084010000824000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j12.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j14.mp hpred)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 113 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
