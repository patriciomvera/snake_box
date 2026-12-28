import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1b21842c857) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x2022043f861) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1d61bc3686b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x11f80e)) (leaf 0x1d62ec5588b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ee35c4b857)) (.fork (leaf 0xe61ac31823) (leaf 0x114621440))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee35c5b897)) (leaf 0x1be2844f81f))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xc214427811) (leaf 0xe2dbe37a)) (leaf 0x1ea2d459835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xc217c2b81f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xe21bc3382f) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xd4da2246)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1ce1bc34867) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xb4d62234)) (leaf 0x1111a5))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0xfe1dc33837) (leaf 0x149862))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x12b8a6)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 79 [80, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 14 4 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 10 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 1 3 (by decide))⟩,(bitC h 17 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b232462889)) (.fork (leaf 0x1b61ec2d853) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x7a0d40e815)) (.fork (leaf 0x1922a444809) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1d239c728a9)) (.fork (leaf 0xe21b43584d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x121892)) (leaf 0x3b05e0b015a2a85202c)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1be3746d85b)) (.fork (leaf 0x1ca1d436865) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ba36c6a8d3)) (leaf 0x1822844f891))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0xfa1d432855) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x129822)) (leaf 0x3d85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xe619c32863) (leaf 0x134838))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xde19c27847)) (.fork (leaf 0x16e27c4b817) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1de3ac738af)) (.fork (leaf 0xf61d439853) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xdc5b1360)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1d6394718a3)) (.fork (leaf 0xe21a433865) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xbdd742e6)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x20238460881)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xf7de825a)) (leaf 0x1822f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(prev h 12 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 3 7 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 20 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ca354628c3)) (.fork (leaf 0xf21642a819) (leaf 0x1308b0))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x15222414809)) (.fork (leaf 0x14624c41803) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1d61bc3582b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x120810)) (leaf 0x1da2f45688d)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1c23646a899)) (.fork (leaf 0xea1b434865) (leaf 0x11762726c))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1da3ac568ab)) (leaf 0x3785f0a013e2584701e))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f23d4798b5)) (.fork (leaf 0xfa1d439865) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xe5dc4250)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1be17c2b84f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xf61cc1d833)) (.fork (leaf 0x16e2644b893) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1da3ac728ad)) (.fork (leaf 0xde19c2782f) (leaf 0x1428d4))) (.fork (.fork (leaf 0xde14427847) (leaf 0xd8daa248)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2023846f8dd)) (.fork (leaf 0x1ce1bc33827) (leaf 0x126645274))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xb8d6a236)) (leaf 0x1ce2dc578a7))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x2023f4768dd)) (.fork (leaf 0x1021e43a839) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xf3de0258)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 15 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 11 5 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 2 4 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 19 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ae35469893)) (.fork (leaf 0xc21742681d) (leaf 0x106e06262))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x7a0d416825)) (.fork (leaf 0x15e27c4888f) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1de3ac7186b)) (.fork (leaf 0xfa1b43284d) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xda1742684b) (leaf 0xd0d9a244)) (leaf 0x1de2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b632c4d85b)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xb0d5a2b2)) (leaf 0x1ca2a4528a3))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0xf21dc33837) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x12a8a4)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1be3646b857)) (.fork (leaf 0xe619431823) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xda1ac32863)) (.fork (leaf 0x1b627c4d893) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1e61ec39863) (leaf 0x145e84286))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xdfdb824c)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e63ac718c3)) (.fork (leaf 0xf21a433829) (leaf 0x13d84a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x11e80c)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x5b036)) (.fork (leaf 0xf61ac2d83b) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xfb5ef3dc)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(inc h 9 3 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 0 2 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 13 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 21 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2023045e8a1)) (.fork (leaf 0x1b21e42c857) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x14620c11803)) (.fork (leaf 0x2022043c861) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1d239c718a7)) (.fork (leaf 0x1d61b43584b) (leaf 0x133e604be))) (.fork (.fork (leaf 0xd212422809) (leaf 0xc758723e)) (leaf 0x1da2c45688d)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1ca1d432863) (leaf 0x115623444))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1de39c578a7)) (leaf 0x1be2fc4f897))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xe214426849) (leaf 0xe45c124e)) (leaf 0x17a2d452895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ba35469855)) (.fork (leaf 0xfe17c2d84f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1622bc1882f)) (.fork (leaf 0x1aa25449815) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xfe1bc3584f) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x124818)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ce1dc33863) (leaf 0x124e42274))) (.fork (.fork (leaf 0x10210418821) (leaf 0xb6d66234)) (leaf 0x1ce2bc548a7))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x112a23)) (.fork (leaf 0x1ee1dc33837) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xf1ddc256)) (leaf 0x17e2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 6 5 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 79 [75, 95, 111] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 14 7 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(inc h 1 7 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 18 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1d636c6584b)) (.fork (leaf 0xba16c2a81d) (leaf 0x105603262))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xbe15c0f817)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1da3ac718cb)) (.fork (leaf 0xfa1b43584d) (leaf 0x140850))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xced96242)) (leaf 0x1622bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1be36c6585b)) (.fork (leaf 0x1ca1d432825) (leaf 0x138840))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1da3ac728e3)) (leaf 0x1c629c51883))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ea1d432835) (leaf 0x14785e))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xea5cd252)) (leaf 0x3d85f0b816e2c853096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xe61ac32863) (leaf 0x110619430))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xea1cc2a853)) (.fork (leaf 0x1b22644a889) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x2023c4778b1)) (.fork (leaf 0x1e61d439853) (leaf 0x144e82286))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x12689c)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1d639c718c3)) (.fork (leaf 0x1d21a433865) (leaf 0x12c651278))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xbfd782ee)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x87)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x12e82c)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 8 6 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 16 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 4 4 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xda1341680d)) (.fork (leaf 0x15224444809) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1de39c63867)) (.fork (leaf 0x1d61ec3584b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xcad8e240)) (leaf 0x3b05e0b015a2904602c)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1f23646a899)) (.fork (leaf 0x1ca1d434865) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ea3cc5a8b3)) (leaf 0x3785f0a013e2684b08e))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ea1d439865) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xae15429813) (leaf 0xe6dc638a)) (leaf 0x16e29c4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ea3746a855)) (.fork (leaf 0x1021842e851) (leaf 0x10de14266))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xba15426845)) (.fork (leaf 0x16e27c4b893) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1121ed)) (.fork (leaf 0x1021c437831) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xdb5af24a)) (leaf 0x1e22c457831)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1e639c728e3)) (.fork (leaf 0x398370680ce18823026) (leaf 0x128649276))) (.fork (.fork (leaf 0xca12422843) (leaf 0xbbd702de)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0xfa1ec3985b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xf5de4258)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 7 5 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 15 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 12 3 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 3 3 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 19 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1b635469853)) (.fork (leaf 0xfa1742a81d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x7e0dc17827)) (.fork (leaf 0x14224447889) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d638c5586b)) (.fork (leaf 0x1da1b42682d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xd2d9e33a)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1398c2))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xb2d5e2ba)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ee3cc738d7)) (.fork (leaf 0xee1cc33857) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xee5d5254)) (leaf 0x1722dc4c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ee3646b857)) (.fork (leaf 0xe619c31843) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x2023e440879)) (leaf 0x1b62ec4d893))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1e61cc31853) (leaf 0x144858))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x12781e)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1da39471865)) (.fork (leaf 0xf21a432849) (leaf 0x13065927a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xc357f2fc)) (leaf 0x1d62ec578ab))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x2102202402803004)) (.fork (leaf 0x1021fc3d83f) (leaf 0x14d86a))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xfcdf225c)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(prev h 9 7 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 0 6 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 17 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 5 4 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 21 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1b21642b849) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x720d412815) (leaf 0x11620c05803)) (.fork (leaf 0x2022043e879) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1da39462865)) (.fork (leaf 0x1d61b435863) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xa212422809) (leaf 0xc658523e)) (leaf 0x1da2c4568a5)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1c23646b8d5)) (.fork (leaf 0xda19431825) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x17a2d4568a5)) (leaf 0x1be27c4b88f))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xe35bf37c)) (leaf 0x1ea2e45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1e636c698c3)) (.fork (leaf 0xbe16c2b84f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1aa2644a893) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xde1ac3384f) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xd5da4246)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xee1bc33863) (leaf 0x13a844))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xb5d64234)) (leaf 0x16e2a4538a3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0xee19c2b837) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xf0dda256)) (leaf 0x17a2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 6 3 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 79 [75, 71, 111] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 14 5 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 10 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(inc h 1 5 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 18 4 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1d636c658c3)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x131832))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xea1541a815)) (.fork (leaf 0x13623445883) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1de3b4758e3)) (.fork (leaf 0xda1ac3284d) (leaf 0x13866927e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xcdd94242)) (leaf 0x1622bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1ca1b432825) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1be36c6b8d3)) (leaf 0x1822844f821))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0xea1942a835) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe615429813) (leaf 0xe95cb252)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xce19431823) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xa213c2684b)) (.fork (leaf 0x1b22644b889) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1de3ac5786f)) (.fork (leaf 0x1e61d439863) (leaf 0x1438d6))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xdcdb2362)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e6394718a3)) (.fork (leaf 0xd219c32849) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xca15424845) (leaf 0x11d88a)) (leaf 0x1d62bc568ab))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x85)) (.fork (leaf 0xfe1ec3983b) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xf8dea25a)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 8 4 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 16 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 12 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 20 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ce324638c3)) (.fork (leaf 0x1b61742d853) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x7a0b40e80d)) (.fork (leaf 0x18628c41803) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ce38c53867)) (.fork (leaf 0x1d61ec35863) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xc9d8c240)) (leaf 0x1da2f45682d)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1ca1b434865) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1722dc5a8b3)) (leaf 0x3785f0a013e2684b01e))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3d4798b5)) (.fork (leaf 0xea1cc32855) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xae15429843) (leaf 0xe65c5388)) (leaf 0x17e2dc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ba35462855)) (.fork (leaf 0x1be17c2781f) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1da3ac5686d)) (.fork (leaf 0xfe1bc2782f) (leaf 0x14167b284))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xd9dac248)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x2023846e8a1)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x13b846))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb9d6c236)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1021e42c839) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0xf4de2258)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 7 3 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 15 4 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 11 7 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 2 6 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(inc h 19 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xba1542681d) (leaf 0x10760740c))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x15a29416825)) (.fork (leaf 0x15e27c4780f) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1d638c658ab)) (.fork (leaf 0x1da1b43284d) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xba14426845) (leaf 0xd1d9c244)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xb1d5c2b6)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0xfe1dc39867) (leaf 0x148860))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xed5d3254)) (leaf 0x1822e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b235c63857)) (.fork (leaf 0xd619c31843) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xee1cc33863)) (leaf 0x1b627c4d88b))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1e61ec39853) (leaf 0x146685286))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xe05b9370)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e63ac71863)) (.fork (leaf 0xe21a432829) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xc2d7e23c)) (leaf 0x1d62bc558a3))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x6a054)) (.fork (leaf 0x1021fc3d86f) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xfbdf03de)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 9 5 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 0 4 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 17 4 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 13 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 5 3 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 21 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xc21642a819) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x12222408809)) (.fork (leaf 0x14622c41803) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1d61ec3786b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xd214424809) (leaf 0xc7d8830e)) (leaf 0x17a2b45282d)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1b235c6a859)) (.fork (leaf 0x1ca19431845) (leaf 0x1368bc))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1622bc568ab)) (leaf 0x1be2fc4f81f))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1f23d4798e5)) (.fork (leaf 0xf21d439865) (leaf 0x14585a))) (.fork (.fork (leaf 0xc214426811) (leaf 0x128820)) (leaf 0x17a2d44a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xfe17c2b84f) (leaf 0x1338b6))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e23b4758ad)) (.fork (leaf 0xde1ac2782f) (leaf 0x13f677282))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xd7da8248)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xee1bc33847) (leaf 0x125643484))) (.fork (.fork (leaf 0x9611421803) (leaf 0xb7d68236)) (leaf 0x1ce2bc538a3))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1021e43a869) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12c828)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 6 6 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 11 3 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 2 2 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ae354698c3)) (.fork (leaf 0xfa1742d81d) (leaf 0x105e04406))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xee15c1b817)) (.fork (leaf 0x13e2444788b) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1da3ac6586b)) (.fork (leaf 0xe21b43284d) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xba13425845) (leaf 0x122814)) (leaf 0x15e29c4782f)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b634c6585b)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11de34270))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1de3ac738e3)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1f23dc798b7)) (.fork (leaf 0xf21dc39837) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xeb5cf252)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xd619431823) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x20238440861)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1e61ec3b873) (leaf 0x145683286))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xdf5b724c)) (leaf 0x1762d459833)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e639c718c3)) (.fork (leaf 0xe21a433829) (leaf 0x12d653278))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xc0d7a2f2)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x4f01e)) (.fork (leaf 0xf61cc3583b) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xfadee25c)) (leaf 0x1822fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 16 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 13 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 4 6 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 21 3 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d232463889)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xbe13c0f80f)) (.fork (leaf 0x15226444809) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ee39c53867)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13766727e))) (.fork (.fork (leaf 0xd613425843) (leaf 0xcbd9031e)) (leaf 0x3b05e0b015a2a84602c)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1b23544c859)) (.fork (leaf 0x1ca1a432845) (leaf 0x1378be))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ee3cc5b8b3)) (leaf 0x1c22844f899))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea3cc6a875)) (.fork (leaf 0xf21d432855) (leaf 0x14685c))) (.fork (.fork (leaf 0xb615429843) (leaf 0xe75c738c)) (leaf 0x3d85f0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x10e615266))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xea1942a845)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1e23bc758af)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x14267d284))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xdbdb035e)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1e63ac728e3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12964b276))) (.fork (.fork (leaf 0xca13422843) (leaf 0xbcd722e2)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x2023fc60881)) (.fork (leaf 0xfa1ec3583b) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x12d8aa)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 7 7 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 15 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(prev h 12 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 3 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e635469893)) (.fork (leaf 0x1ba1742681d) (leaf 0x10960b414))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xee19c1b827)) (.fork (leaf 0x1a626c49883) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xe21bc3584f) (leaf 0x13be704de))) (.fork (.fork (leaf 0xda17426845) (leaf 0x123896)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xee1bc34867) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x11a804)) (leaf 0x1ca2b452825))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0xee1cc2b837) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xeedd63aa)) (leaf 0x1822e45a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1be35c4b857)) (.fork (leaf 0x1c61cc33863) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2023fc4087f)) (leaf 0x14227c4b88f))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1e61cc29833) (leaf 0x148689288))) (.fork (.fork (leaf 0xe214427849) (leaf 0xe25bd24e)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ca38c62865)) (.fork (leaf 0x1d21a432849) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xc4581300)) (leaf 0x1d62bc5582b))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x2402803004003004)) (.fork (leaf 0x2022043f87d) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x12f82e)) (leaf 0x1fe2fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 46 [38, 14, 110] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 17 7 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 79 [80, 75, 71] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 14 3 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 5 6 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xf21642b849) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x2022043f841) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ea3b472865)) (.fork (leaf 0xda1ac3182b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x11f88e)) (leaf 0x17a2c4568a5)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xea1b432863) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1be36c4f89b)) (leaf 0x17e27c4d897))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xe214427811) (leaf 0xe35bf24e)) (leaf 0x17a2e45a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1b635c69893)) (.fork (leaf 0xc217c2781f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x7e0ec1782b)) (.fork (leaf 0x16a2644a893) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xe21bc2782f) (leaf 0x13d673282))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xd55a3246)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1ce1a433827) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xb5563234)) (leaf 0x15e2a4538a3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fe3dc738b7)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xf05d9256)) (leaf 0x1f22e45a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 79 [77, 75, 95] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 14 5 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 10 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 1 4 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 18 3 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b234464889)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0xba1540e815)) (.fork (leaf 0x11e23445883) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1f23a472869)) (.fork (leaf 0xfa1b435865) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xcd593242)) (leaf 0x2f0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ba36c6585b)) (.fork (leaf 0xda19422825) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ea3cc6a8d3)) (leaf 0x14227c48821))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1fa3d4728d5)) (.fork (leaf 0xfa1d432835) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1298a2)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xce19431843) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xee19c2b847)) (.fork (leaf 0x13225c4a889) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1e61ec3a873) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xdcdb224a)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e6394718c3)) (.fork (leaf 0xf21a433865) (leaf 0x13c848))) (.fork (.fork (leaf 0xca13424845) (leaf 0x11d80a)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x5)) (.fork (leaf 0xfe1ec3985b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xf85e925a)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 8 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 12 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 20 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ca354648c5)) (.fork (leaf 0x1b617c2e85b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x19222424809)) (.fork (leaf 0x18624c41803) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ee39c71867)) (.fork (leaf 0xf61ac3184b) (leaf 0x13f84e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x120890)) (leaf 0x17a2b44682d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c23646a859)) (.fork (leaf 0xda1a432825) (leaf 0x11762744c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1de3ac578ab)) (leaf 0x3785f0a013e2684701e))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fa3d4798d5)) (.fork (leaf 0xfa1d439855) (leaf 0x14c691520))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xe65c5250)) (leaf 0x1ee2fc5b8a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xfe17c2781f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1722dc1c837)) (.fork (leaf 0x16e27c4c897) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1de1bc3384f) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xd95ab248)) (leaf 0x1822c457831)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x2023846e8d9)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x126e46274))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xb956b236)) (leaf 0x16e2bc53827))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1021e434839) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xf45e1258)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 15 4 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 11 6 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 2 5 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 19 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b6354698c3)) (.fork (leaf 0xfa1742a84d) (leaf 0x107607262))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xda19416825)) (.fork (leaf 0x15e27c4788b) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1de3ac6586b)) (.fork (leaf 0xda1942682d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xda1342580d) (leaf 0xd159b244)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x390360680ca18822024) (leaf 0x11f637270))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xb155b2b4)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0xf21dc2b837) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xecdd2254)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xe61ac33863) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xea1cc32863)) (leaf 0x17627c4d88b))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ee3d479873)) (.fork (leaf 0xf61cc29833) (leaf 0x145e84506))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe05b924c)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e63ac718a3)) (.fork (leaf 0xe21a432849) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x11e88c)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x6704e)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xfbdf025c)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(inc h 9 4 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 0 3 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 17 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 13 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 21 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1b21642b819) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x18620c21803)) (.fork (leaf 0x12622c41803) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1d239c71867)) (.fork (leaf 0x1d61b43582b) (leaf 0x13466127c))) (.fork (.fork (leaf 0xb214424809) (leaf 0xc758730c)) (leaf 0x1da2c45682d)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1b235c6a899)) (.fork (leaf 0xca18c22825) (leaf 0x13683c))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ee39c5b8a7)) (leaf 0x1be27c4781f))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xe45c1380)) (leaf 0x1ea2f45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xbe16c2781f) (leaf 0x133836))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x720dc1a833)) (.fork (leaf 0x1aa2d44c895) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e23b4758e5)) (.fork (leaf 0xfe1bc3582f) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x124898)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ce19c31827) (leaf 0x125643274))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x11b806)) (leaf 0x16e2bc538a3))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf25dd256)) (leaf 0x1762cc5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 6 5 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 79 [71, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 14 7 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 18 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xba16c2681d) (leaf 0x105e04262))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x13e25c0f817)) (.fork (leaf 0x15a2444688b) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1da3ac7186b)) (.fork (leaf 0xda1ac2682d) (leaf 0x1408d0))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xcf597242)) (leaf 0x1de2c45782f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b634c6589b)) (.fork (leaf 0x1ca19422825) (leaf 0x1388c0))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ea3cc728e3)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1f23dc798d7)) (.fork (leaf 0xf21dc39867) (leaf 0x1478de))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xeadce252)) (leaf 0x1822e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1be3646b8c7)) (.fork (leaf 0xd619431843) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xee1cc2b853)) (.fork (leaf 0x1b22844c889) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x2023c4768b1)) (.fork (leaf 0x1e61d439833) (leaf 0x144e82502))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xdedb624c)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1d639c718a3)) (.fork (leaf 0xe21a433849) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xc05792f0)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x4e01c)) (.fork (leaf 0xf61cc3585b) (leaf 0x14c868))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x12e8ac)) (leaf 0x1822fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 8 7 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 16 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 13 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 4 5 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ae31c61847)) (.fork (leaf 0x1b617c2d84b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x19224444809) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1d61ec3582b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xb613425843) (leaf 0xcb58f240)) (leaf 0x3b05e0ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1f23646a859)) (.fork (leaf 0xd219422825) (leaf 0x13783e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x17e2ec5b8b3)) (leaf 0x1822844f899))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0xea1cc2a835) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xe75c7250)) (leaf 0x1ee2dc53837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ea3544a855)) (.fork (leaf 0x1021842c851) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xda19426845)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1021c428831) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xdbdb024a)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1ce394718a3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xbc5712e0)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x2023fc70881)) (.fork (leaf 0xfa1ec3983b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x12d82a)) (leaf 0x17a2ec5a83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 7 6 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 15 6 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(inc h 12 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 3 4 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e6354698c3)) (.fork (leaf 0xfa1742681d) (leaf 0x10960b264))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xde19c17827)) (.fork (leaf 0x16625449883) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1d632c5586b)) (.fork (leaf 0xe21bc35867) (leaf 0x13be70280))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x123816)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xde1a433863) (leaf 0x12163b272))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xb355f2bc)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0xee1cc33837) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xee5d53a8)) (leaf 0x1f22e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ee37c6b857)) (.fork (leaf 0xe619c31823) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023f44087d)) (leaf 0x1b62ec4d88b))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1e61cc31833) (leaf 0x1448d8))) (.fork (.fork (leaf 0xc214427849) (leaf 0x12789e)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ea39471865)) (.fork (leaf 0x1d21e434865) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xc3d802fe)) (leaf 0x1d62bc5588b))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x610a212422843084)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xfcdf23e2)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 0 7 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 17 6 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(prev h 5 5 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 21 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2023045e8b1)) (.fork (leaf 0xf21642b819) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x12620c09803)) (.fork (leaf 0x2022043c871) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1d61ec3686b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xb212422809) (leaf 0xc6d8623e)) (leaf 0x1da2f4588ad)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xea19431845) (leaf 0x11562326a))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x17e2dc578a7)) (leaf 0x13e25c4781f))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x14968b514))) (.fork (.fork (leaf 0xc214426849) (leaf 0xe3dc037e)) (leaf 0x1ea2e45a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e636c69893)) (.fork (leaf 0xbe16c2b81f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1622b41882d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xde1ac3382f) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xd65a5348)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1c237c6d89f)) (.fork (leaf 0xde19c31827) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xb6565234)) (leaf 0x16e2bc548a7))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ee1dc33857) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xf15db256)) (leaf 0x17e2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 6 4 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 79 [75, 71, 15] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 14 6 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 10 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(inc h 1 6 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 18 5 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1d636c6588b)) (.fork (leaf 0xba16c2a84d) (leaf 0x1318b2))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x7e0dc0f817)) (.fork (leaf 0x19626c45883) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1de3b47586b)) (.fork (leaf 0xda1ac3282d) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xce595242)) (leaf 0x17e2c45782f)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1be36c6985b)) (.fork (leaf 0x1ca1d432845) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ee3cc6b8d3)) (leaf 0x1c22844f821))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ea1d432855) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xe9dcc252)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1c619c32863) (leaf 0x110619268))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0xb215c2a853)) (.fork (leaf 0x1422644a889) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fe3bc738af)) (.fork (leaf 0xea1cc29833) (leaf 0x144681286))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xdd5b324a)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e63ac738e3)) (.fork (leaf 0xd219c32829) (leaf 0x12be50278))) (.fork (.fork (leaf 0xca15426845) (leaf 0xbf57723a)) (leaf 0x15e2b45582b))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x7)) (.fork (leaf 0xfe1ec3583b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xf95eb25a)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 8 5 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 16 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 12 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 4 3 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 20 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1b61742d84b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xba1340e80d)) (.fork (leaf 0x13224444809) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x1d61ac3182b) (leaf 0x13666527e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xca58d240)) (leaf 0x1da2b44682d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1b235464859)) (.fork (leaf 0xea1a432845) (leaf 0x11862926c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x17a2ec5a8b3)) (leaf 0x2f85009f1342584701e))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ea3cc728d5)) (.fork (leaf 0xea1cc32835) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xe6dc6250)) (leaf 0x1ee2fc5b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ea3746a895)) (.fork (leaf 0x1021842e859) (leaf 0x10d613424))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x20230440841)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1021c437869) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x12581a)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1d639c728e3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xba56d236)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023fc7b8df)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xf55e3258)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 7 4 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 15 5 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 2 7 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 19 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b635469893)) (.fork (leaf 0x1ba1742a84d) (leaf 0x1328b4))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xea1941a825)) (.fork (leaf 0x12223c46889) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1d638c6586b)) (.fork (leaf 0xfa1b42682d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xd259d338)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x139842))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xb255d2b8)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0xfe1dc39857) (leaf 0x1488e0))) (.fork (.fork (leaf 0xea15429815) (leaf 0xeddd4254)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ee3646b897)) (.fork (leaf 0xd619c31823) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x2023c440871)) (leaf 0x1b62ec4f89b))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1e61ec39833) (leaf 0x146685508))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xe0dba24c)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1d2394718c5)) (.fork (leaf 0x1d21c434865) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xc357f23c)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x79072)) (.fork (leaf 0x1021fc3d85f) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xfc5f13e0)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 9 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 0 5 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 17 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 13 7 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 5 4 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 21 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1aa324628c3)) (.fork (leaf 0x1b21642a849) (leaf 0x130830))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1322240c809)) (.fork (leaf 0x18622c41803) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1d61bc3584b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xd216424809) (leaf 0xc8589310)) (leaf 0x1da2b45282d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1ca19431825) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x17a2ec568ab)) (leaf 0x3785f09f1342584701e))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1f23d4798d5)) (.fork (leaf 0xf21d439835) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1288a0)) (leaf 0x1ea2d44a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ba3646a895)) (.fork (leaf 0xbe15c2781f) (leaf 0x10c611266))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x7e0ec1b833)) (.fork (leaf 0x13e2644b893) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xfe1bc3384f) (leaf 0x142854))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xd85a9248)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ce1dc37867) (leaf 0x125e44274))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xb8569236)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1021e43a859) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x12c8a8)) (leaf 0x1762ac4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 6 7 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 11 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 2 3 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ba1742d81d) (leaf 0x106605262))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x14227c1081f)) (.fork (leaf 0x15e2444788b) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1de3ac718cb)) (.fork (leaf 0xe21b43282d) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x122894)) (leaf 0x1de2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b634c4d85b)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11e635270))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ee3cc738e3)) (leaf 0x16a2a4528a3))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1f23dc738b7)) (.fork (leaf 0xf21dc33857) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x12a824)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1be3646b897)) (.fork (leaf 0xe619431843) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xd219c32863)) (.fork (leaf 0x17627c4d893) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ee3d4798e3)) (.fork (leaf 0xf61cc31853) (leaf 0x145683504))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xdf5b736c)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e639c718a3)) (.fork (leaf 0xf21a433849) (leaf 0x12de54278))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xc157b2f4)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x5602c)) (.fork (leaf 0xf61cc2d83b) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xfb5ef25c)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 13 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 4 7 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 21 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a232462889)) (.fork (leaf 0x1b616c2984b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xde13c1780f)) (.fork (leaf 0x19226444809) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1d239c728c9)) (.fork (leaf 0xe21b435865) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x121812)) (leaf 0x3b0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1ca1a432825) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ea3946a8c5)) (leaf 0x14227c4c821))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0xf21d432835) (leaf 0x1468dc))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xe7dc838e)) (leaf 0x3d85f0b816e2984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xd619c32863) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xbe15c27847)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1e61dc3a873) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xdc5b124a)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1d6394718c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xca15422843) (leaf 0xbd5732e4)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x2023c470881)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xf75e725a)) (leaf 0x17a2ec5683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 15 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(inc h 12 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 3 6 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 20 3 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1b635c698c3)) (.fork (leaf 0xc217c2b84f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x620bc1682b)) (.fork (leaf 0x1a62cc49883) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xe21bc3384f) (leaf 0x141852))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xd45a1246)) (leaf 0x3b85f0b015e2a85308e)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1c23746d8d5)) (.fork (leaf 0xde1a433827) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xb4561234)) (leaf 0x3483905a0ac15029442024))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee3cc6b877)) (.fork (leaf 0xfe1dc33857) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x12b826)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ee35c63857)) (.fork (leaf 0xe61ac31843) (leaf 0x11462126a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x17e2bc4f88f)) (leaf 0x14227c4781f))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1e638c59873)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x148689510))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xe2dbe24e)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ca38c52865)) (.fork (leaf 0x1d21a432829) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xa212423809) (leaf 0xc4d82302)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x640a813024043084)) (.fork (leaf 0x2022043f879) (leaf 0x168eca592))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xfe5f525e)) (leaf 0x17e2dc5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 10 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 1 2 (by decide))⟩,(low h 82 [84, 86, 90, 66, 114, 18] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 79 [80, 71, 15] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 14 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 5 7 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 22 3 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x115e527827c87f735e41fd8d7a88ab03a44f640e393da289c07144538dca250a228cd4d1ac107ee6da81fb1b6d10f671d843c888727cc2a6836687b30f64722443d87b2390a1e4c3c913e910ce22889f2872f1b7c3668396881f26cc4d48a02881b26cc3fc89d887fb1bbc4a243c9879229741e543ed8e861cea1f1c7430e8e280a1eec1ff07b90f866f584e91bd90f7628f84e10a7615721edce2f0b4e38c21ecce3f040e39021eac77f0efa07821e9c77b0ef207821e3c8e7128d0f063728948877b1ccc5468734876f26ac4da8a02876b12cc52e84b48767136453184da876321140f043af93e60dac530836686d70dac4f943a98eee27da1d2c2070bad0ad615a828287470c6418981cc811b023432689f4873f12bc25b80c109ca079a1cbc1f50ede1acc355438f93ee1dbc1c6c99b13050e263668732870f07d435986eb0d550dbe0ed828286b70fe41fa81e6869f1b7c1a74357918a23245014351910e0d421aac8c1117e280a1a8c88b03d50d3e36688ef0d550cf639e8a890e6d0cee07680ef03cd0cce11e8a3d047106ce4fa885f0366218a198c3a1073a0732197c37106ee079a196ce611ce10a261448cc2863b0a24660430f851232fa186c2891979082e1058bd88617082c5eb430984162f52183c20b17a50c161058bd0844b08945e54303844a2f22180c225178d0bfe1128bc485fb08945e1425384a62eb216bc25317550b4e1298ba885a3094c5d342cf84a62e9214ac29516a50b3614a8b5085930a545a742c7852a2d320cbc197166909961328b24858b0994591426784ce2c5a118c26716290846583821104622be2161c21115e90b064f6809f089e038215fc6770fa10aee1d581cc85731b2439d42b793e61514155c2f906c50aa63a086b90e410a9e00387e10f7a202a055c0ab03990a8e0f98647106e190214dc0e313d90a2665b80011971098e4f689f300920dac02d80e284bf23c447981e0831f063c39140538682014c1a44253974207d45d14225977e2f040a1420d975e28d45d8416b97b62f740b586e713dd082e5e681f9179d002e5ab800b04b60a545c4820b168a2d4c5b1800b17162da45b9420b96f62de459d8a2b1679002e14d82a3052a2d5412d8b4705122ce41328b2b04c60834112825304be082c0058e6f1cda2aea005c00b1591082e1058ad684bf097c570425384a62bba112c22515fd08361068b0e84c7098c58e42a396ae2d9a14dcb6916ed08461088ae303da2b92108c21115cd0a565a481f71695096e0cb8289166d065e14a829b04b608c41088b0916162c0c57b8af915e62b9c0cb8ae48537099c58c429584ca2c9a144c28904ce098c58d428984ca2ca2133cb1100062c4a132cb1f03e62c82131c20d04b62c32106c225041a2bf2112c253044a2bb2129c25f04a62b7a12fc25f04c639b47358ab884c7002c563425f84162b5212dc20d04622bea106c225041a2baa112c253044a2b72129c25304b639ac7348ab684b7002c562425384162b4a118c20d04222ba2106c225041a2b6a112c225046239a47338ab48463002c561422584162b42108c20d15b208441128e651cc62ac2112c00b157d08461058acc841b08341088e671cca2aca108c00b15810836567820b93ce2b2a005c9e3157900260048a7d001508260048a7b0015081e0048a79001507fe0048a77001507ee0048a6d0015001e0048a57001500160028a13000d07e60028a11000d07de0028a0f000d000e0028a0d000d00060008a0b000507d60008a09000507ce0008a07000507b60008a05000507ae4f489e513fd079e4f389e313f907864f289e913f507364f189e713f1072600589e10011071600589df0011070e00589db001107064eb800a837b274400541b591a2002a0d9c821000d06be36a8006835719ac00341a98cd2001a0d3c667000d069633280068347198c00341a18c6e001a0cbc62300050636003861f00090626003861d0009061e00386190009061600186150001060e0018613000105de001861100010586001860f0001057e001860d0001056e001860b0001055e00486090015055600486070015054e00486050015054600485ff0015053e2e68008829b156c004414b8ab200220a4c5570011051e1878004828b0c34002412f8616001208cc30700090456182800482270bfc002411185fa0012087c2d300010436168800082170b240044109858e002207bc2c30011037e160800881b30afc00440d782ae001206ac1550009030e0a980048183054400240bd829e001205bc14d000902d60a580048167052400240b1828e0012057c145000902b608a80008157044c00040a982220002053c10f000102960868000814304240004079816e0012039c0b5000901c6059800480df02c4002406d815e0012035c0ad000901a6055800480cf02a40024065814e0012031c0a500090186038800080bf01bc000405d80d6001202dc06900090166033800480a70194002404d80c60012023c0610009010e02f800480830174002403780b60012015c059000900a60158000804f00a40004025804e0002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x162c65142d18ade32c2163c30d058e162c65042c78ade32ba162c2c50612099c5db8300858b05ac5f142c385860c1c17f82d117690b0e0b58be084630b1c2af8565058a08c416185708aeb00fc4f544819b3e36742408d9d086e367a240c8c313e905fe0bf8181018613020b8c89b090104ee2d485a50ae9045e0fa81710276045a316c28d025608722c3cd791af614a42c3462b83e61914320462983e61924320454b8e82152a313c1f300fa01d22acc0010ab118960fa84650242045a311c1f3013201d2275c243024a13ac2684621937a26fc267447992c2259423c84dc8c3f07cc04e8074899b07cc26644f189e227da16ac00105ba118c16a461d83e601fc1cc80748c3707d40b7813d022d002600489d888b3002422c440d80121032154c2a913dd1866147836e869f07d41a746178e9e073c5c78b8d0d3e163c07e89ea8abb07cc04d839903ca157230ac6790ed20a8a309c06500e60fa2308c3ef14520fa2307c8b5150622ea306c27d14860a02305c115028a12ca071c0e301bd0e5e4778396817307dc05c43c5878a27d22f9c0011019082610485f28197032c4f5460990ca27d2303c86113e9181600082d48c07218c4fa460183ea045a1e1c3c313e90f361e689f487970f2c4fa45ff83f21b722fec1f300e9031606289ea819f033c4f540c7818e27aa064c0c913d5033606689ea8bf707b40164311800a0c420acc1f902b1066e0cd89ee832b06544f74191832227ba0ccc19913dd17e60fa86aa8597001c165436586ca27ca2fbc71f13dd17d610489d486db0db44f9436386c627ca2f7c98713ed17b600489d88bd726044fb45e5931227da2f1c98513ed17864c189f681c303844f645db83e619022ecc68f13d90b4e34889ec859300242fd426785a60b245cb8b99171e2e345b489eb01ea2de45bf8b6d16ae099a164c2c916d22db45ab82668baf076c15782848327064c4f74325864a0cac0e645d593ee26ec3bb851e8ba717140a083848ba3303c3a48c108b9f0d6c1e745cd88da07322dfc0090bce17ea072c0e513d90ae63a082b88b7b224444c8a028b77016c0f345718ae22c121edc3db1c6916e61ed8e3285930b245c245658aca2cc22afc55f167d16de4ad89448b6b00ec02e83428b5b0c544f945ab813e0af4119459b9c1e154c7084599843628dc10f45978a9e14fc500433986720cbc19a8129095a035c10e43799a520de4695459598c21ecc63145939af222346bd4591868204541a1458f8eae075c0f5858d800a079a2c5cc9d0566326a2c4cc6f18e231846318c5514a631322c3c8931405161646183170681160e1a48a17068916064f983150896144a2bfc355117115f617385a5095d15ee17184e5096515e64f580cf142e032a2bbc5c5046515d64c2882f13e915ce120823a8a0f1b44399436986d227ca1c2c5510a0d096e0f6862884a71bec37a81e0844b20dc41981e081d327b414d8a2901d108361fb83f31401082e69483851a55065e45b8aa11165002e1068573041608941328bbd04a6002c5ab819716be2da45b8400b96d2096c5b98b8700162e7a2b9c16b17cd08365fd8bf90ae62fa41068bea8ae709945dc830306160b5e0b58be484cb0b5c2b982c9170e099412d8b748ae72e741648b8316f22dec5cd8b8f145e2e32164c26516d22dc2133c21116b50996108819716c1084616485730aea09941338571042115d62b28b328ae7157c5a045718ae227b45818635160115c65808057160515be6548007195515b6671800519c915ae678882919e515a66d484331b55159e70285351c0d0f6e1ed89f6859b39441048e52852b39640048e5a84b7065c5b282950abe096c5a24197859a159c2b281968acf157c5a14565965a27ac0458b2e85f7335c17d8cd48ac727dc1e98561876226022afcb3b01462cf22aec08100e9156e4fb8987131221141e9455985e60c9416a455793ee20d4278454b8d921ce21c4c00106360e221c8c953127d0e2616e82d483570e240f041a593da06940d58690835f1ccc0d7873687170e441c581e68a8f1fec36587328a8317142518537893e14be04b81e6894704e425145299af235ec1fd889b13e9147e4fb89811546261a15dc3a70575086603c806f0431146649f8a93128d144e4f9832f03ce01241d7450f93ee26e447389808a0f0be4269450393de05a4295819489f7237c47081e089ef1c744f744f593e6113c279c04f06c513be0ee81df0399014e1a48053096e12bc0a284ee89e3265c46c898889df03040f344ed8a4214a450044eb944a0872268c243024a087a267c13f046513360ef80748997139427381e6899327cc219836c898727d44318a9f10c9130619783428953217c4fa44a3848608ea24fc233047202cc24dc24503cd12664aa82e70681125e3ef89eb086a125604480c689230d441f3848f912e22740f54481912e224c44e81eb0ea2280a23fc2191442087223ec4e7024e12ca23dc4e7024e12d223cc2f913e511ce17884e509ba28ec26b405780ae27ca238c2f1080a0f9a058c0b103cd0ec642383b0805f00bc4f543db9c5e38c41ed899d13e911be39d8a7f0e7111a62d283c488cf23ac47481e086cf0d9c4f94459919a1162230cc151855039e630824918c5037e07389ec81b3036406f821488bb219c4fa445b8b3e087222cc80513b107fe70c81ff1c35)) (q (ReplayFast.packedGroup 6 0xbe41f247b993de0a4c0b481928f6f1fd437c87d08f6b20ec41e81e08f67101c08c81e68d1b27bc01e829d0d191ec64f5842b0f5f00cc06347ab80661aa2203c3ff080e28023d4c37700720d1a3d3c31b063e07323d2c9f5011216941e147a393ee1ddc4de85ea8c1b0a3c30642358b8a050411a47a18fea1cf23cfc2af05011e763b3876902d61744230479991ba17923cac29302d20a0a3c8c3430f1b0dcc1ba8a008f1727cc12282430a261e2619782ef06d91e1e044808b095103364f580c9144203323c2c083048a087a3c1c12b0f0512564f5803d086a12520d3c5a5034d1e0e01e853303391d6e1bc8d328c5f10cc1b1400b8ed218bc3c18bfd0ef21d6c0054783858a002a3bcc1c717d11db66e086ab1b851da65d7812d1761166e2cd89f28ecf08c44f5475b84ce099239fc6710cb2176a39ac6e513dd1cc6032806301951cbe0b3871a8e5b05a4395c5450a391ca62e88bea8e4f0be4392c54509a500c64f780310a4e04ac0c9471982ce1c62017c045005e17ea391c4370852183a390c9bb11ce262a38fc1e104a6096e33a863304b5184617883f50c2103d65c780f517191c7621484248d9f19c433a81e088cf078423386cf070d1c6e0278719806217ea388c9f7137a178a36bc9bd0b8e0fba0d1c2df05ea1812048c0910dad040e0d1810286ff0dfc0f3408f811e1b5a36ac2ad0da91c3e3a081ea8dd7203c2f941a781121baa0d1c1a703460b4a108cb6904210b3607f82ca84630b3401f82308e0b34cc309cd071a39011e06580c70c26011c0f347038196011c06343c993ea02141fc83c8838f303c0e38c108e0335e42058d7a8dff17242f144db89ae298426d44f789ee17da379cc0f0eae3042378c5c70bc51bb661b8c3e8dd704ac10b448f9af2123c6bd46e9924a17820d4c45d035212a2373c2f709a51b8e194832303991b7e0f781f103991b760f181e503991b6e607874f18211b3666282e9198d0a2e27186cc834b0a5c1458a0082070694301408d811a031a07ecb8f171a03f408181e68db335c46c246d780ee17f236ac17504f505260a48a008da725344a98a0289ef2a1427b45ed92c617b2366c4e114011b2636f86e303c11b1661f8c548d87196c2ed45ab8b8a05042d546c193da0abc07046bf8a5600f41a046bd846e28e411c46bb8fae1ade37087d0833727bc0ca8a330335041e0bc817b05750416083810514011ac64f7852b02561ac40b681928d6327bc295812b05ba05940c94135848604d434c416582ca0732357c2ad05091ab6232846303991aae47a89f6899b0eac26646a98686296c1a346a18fae1bbc3e8469d853e280234dc5cb0bd51a6611d8a2d0479169e2d385e08b9b11ac2e6449593d60a7424a4697825614cc173857d14de12b234ac2db0c091a4e17b86048d2327ac14e807d018d1a3e16f86048d1b27bc299812b0d17064451f81928d1302241e2468785ce14cc1a044cd813a01f4266411f93de0a7408f81928d0727dc4cb88dd0bc11a0641388b2886f230c21b89f48b5f138c2d784dc8cff171409f84d28cfb35546b7466d9aaa35a2335cd2f1a8919a66818d188603340c68f42c7858e0c02333cc6718f519966338c808b1f0c14628456f987631422b6cc3b18ad0bf617e8c2a80ff01fc603456b97de301a2b3c07f180115965f78c008abf0f6c2b78c7c87b70cb42b68c68865b0c142b58c52860b0c142b38c3c860b0bf42b28c2c85fb05ac1828c1682d701fc17e8c0280ff0b3c0b58bf0805b003c00681ed009e0e8c016407583e601fc0f8807485871d3c0e7858e842308445bf82c30abe2e52167c211059e0cb45c041ff83fe0f6a2b8c57107b5198e6f38df68cc337a46fa465d9bce37d232bcdcb1bb519566e58dd88ca73664187464f9aea362a326cd771b11192e6ba8d888c9335346b146459a4a34ea321cd271a79190617d8d0e8513321c144463f99120a2231ecc5f18e518ee62e8c728c73317c63a46379866311a005c00b184518be0058c20842318bc1088b5c8c5f2d645b742959c920a52185ce4705290c0e7248e4c85af391c726426584ca302a162c2651811002e132800b1819099e1628bf284cb18bc16b830b0606099c1328bba8c5f0b145fb45b9858a2fd214ace4b05290f6671e83d887b738ac1ed458b9c4e16e20ffce0303fd15c670081fe863b37fc18e45699bfa0c72187cda7061d0c366d2830c83f7368c0fd85691b5d07ee0fd8dba85f7334c17d430999a20c22183cccf060d0c0666583008513326414442ff992e0bfa168cc9505a10b1e64882c68adf31942b6cc4f0ad730e42b3cc290acb304c182cbff05fb05ac5f642cf97260b0a0b5c55f02d60c1417e8bb317220b3a0b5c16b17bd157e5be832d96b22daa118caf304610b365788230852b0cb414a82cd1cad0a5614a8e5e865b0cb42af82cd1ca9157e14a8e5c83ff07fc70b85671c1907fe0ff8e20863b0c7470a85671c150c760ff8e1e861f0c3c2b48db2861f07ec6df430d861a15a46d8430d83f636f217dc30d061e0bec670430f8ada33ba186c56b19f90c26184830d05f6337a186c56d19d90c262b58cfa860f0c1c18482fb19b90c262b68cea860f15ac67c430186020c1c17d8cda860f15b467443018ad633da144c2890602162c65343018ade32d217fc31d05fe162c65242ff8ade32ca168c30f05a2) (q (ReplayFast.packedGroup 6 0x22d441a89f48ebb303c3ae8c1086ff039c635420b9a5234ac105837e92271f543ee8a02922310dc35f490f8ed61faa43ec87d1109243604180d092170abc11c80b304651c963928545016b02d426e490984860872283c6330a0d21de15782328e831d042fb4093812621da120c247048228023f0c12d0fc21d0c0c749078126115247dc82711f50e1e0a1838685471dc4151490393e60db450e83688f5b1dbc3b881e08bff1ae43d687410bfd24064f9855100aa0d8a47fc9eb051e23f64f580ed1109212e21d884a8e431d9439048fb8cea2172280c4fb0a02251247cc9f711aa17aa47bc699048614da47ac9f711ba2342366cc8d0542322a132c6cd04ca20e4602426584ca307241ccc0f182229245fe439b9a8234fc1cd883913e91a8e4f982ed07de04bc1b5469f8d3e1a8c0f548ef81120a7410b88eb94960852474c9eb051e200a443c16d0e35220e0f3849b010e02e643e8883110e02e2472c947152224f21c2c3850aa20be4471ca6f09a923865f5856b13de306460d81c717fa159246fc91d1bb9115e149827f88ae09fa46dc9f51186180a46cc2530e651abe0ed86ae91af07ec31acd811b06164c6b2866c84fb0a3c13e43bd92c20ef2036c21d00da030c19740578c6a015c4f648d5873620d44fa47b5851e09f20c1c7b50305141e3fd850691a70874512821e91a320d431e485d9082232c45943cb93ea0f2c51283cc8fb7209441383d28f3325841e0463d932e195a31cc63d0c7231846318c59189a294a339c827127d0056008801505760bcc22283e48caf27dc2f08a9d0bc91956337867304bd0c3e1878656860f0c3c32a42d185a20c1a162c2c518391b361328c1e8caf1f6c32b43098fb6375a17dc3090d9a0bec6884783861234323a8c3091a150c366cb830c831f15d40c7455387f627d424787550ea2161a27dc55313e50a8615089ea8307060c27d46c382c2056c4138100873b0c940e685cd10b90c8e41586470d85068e191839d03451a264fa85a50d1100264b180088d1f1e644fb4559853a1e0a235c96113e60be42a984d285ef118c17b868e88cf061423342df88d60e5416f85588c3f07c41d5861e9193118c1d382f7071115ae2dc856a918b1dc43b788b7904e20940f048ab9372179244fc5310a5a280223bc99b0bc511d623a84770399226e3b585e09133265c4fb45fb9b2a0c322e4c5c90bc90e3e4fb88f3071d0a4602885fa850f0a441438a00912b27dc413825f0bd5223e44789f6912323744cb85e4911f20bc4cd87650e21223647389f686670abc19945f5934a17d2445c44b08491d864f682af08960392233c17702be1d84233448189021952444c16b0c6e11840e38bfc88ab27b40728a1d08a9221e0318067043522164f580830af11f7e6c081fb8fbe36440fd488380de01e410d487d80d601c410d4877803e005c157849e8e1f1d1438747738eea1dcc0f04875803e007407e89ea89f713ec40885f290e3139c09c84da90df27b415780e490d7058c0b381cc82032584129893c81f70a2c07d8101099521a609781e680db085c036821c90cf315463542cf93d62da41674865806e0322004c8050011126e121849a90871d04363873a907f20fc42181e090c705ec00683210066215a430c0330681217e4f9836914be0d9a42ec2f3072a1a3a42dc2af048e16cc04f823890af17ec0e644cf8b8a133a3decc610f7a318a429c9ef05260652427c4090749075629284c083a307440ea8a00909710c450045b58b2216d40f348498fb6375241dc13f09b520ce33d867903c10fa61f58a5f07d10b9617281e688870154221478b8866232c3c589ec905b0124071408b811627aa411c4c911712086001840503cd207e01e819289830c5c260481d8092037a40dc039019920660918216902f04640978582902b0b9c029480f8476289c11b480d853a085a3fec4350ff91a064598681104a0f52405c03903cd202633d83b08d8719c4361480793da03b404a80e49007031c03580c883af0e4c222871c839f303c60881cf03ae079a400c44f0fff027c1f247fd85ce14941a047f9832602dc0ca40bd842e02f410d46d182861b4426b47f781e203cc50047f3828e079a3f5c7f50d75187604e861c8fd3139417184ac8f4b01c403582148ed327bc0958767806a059c0c942cf84220b3c07a8b788acf27d42b383c28ca727d404487a50b4a159e53383c4882710dc219841311750bf60fc81ea84631da45fe89eb04622da42b384610e520bf2240c4810ca507ee24081fa8b731da42dc42c78d9a0b1a183c6cd060d0f6e3b4876707b63202184c6cd061119063668640858b1da416242678ed2099a03fc7670ed201fa132c76904c9163e3b487670b1d0cb63b4876706591f963b387690acd157e3b487670abd1db63b3876907b631ea31bc7690ece0bf20b5c7690ece05aa167c7690ece0b3a108c7690ece0842182c7690ece0c1462b459b801618da2b8c59b0ae107fe2cd81fe863b166c18e45698b3615a232bc76d0cad19563b68654861b1204186430f8902366c18747df8eda371a3edc76d1b911f4e15786188f9f142c29a89408f9719c442388b28333073415d82f707c901360c9804d03311f260b7817303991f164f5842b0e051f0e0f384cb05c612c23e0c17902f607323dfc0e718dd1ef63e087bf03d51eee21988cb13e6) (ReplayFast.packedGroup 6 0x17144f982f9002a131402783290ed2038a2cbc2af06dd14be29a8940897f039c63540e981d227b2204c447145d10062008409140112ee4f7803d139511f607f80fa87df0ca4397434d8a6a269a17ec4610f3a185c607423f93de14cc1f741d193d600f421581d1029108de64182fe83a31a443d3419388160bf20a4c03d140d03de0ed89f30a9e27ac4f7803d032614cc1a68431087614fc14682410b8a059c07b89f313d627bc01e84fb13ee064c37e8533069a10c421d863d11ba29544148825104e160c50c8a1306e21504152869d0b2d03de095819101ee171426384bb046e1ab207bc47d134e053c2bd8149097e074407b852f047d08de04e823694af30644f3419393de27ac01e828d14ae04ac0c9434d869a0d0252bc53313dd29564a08aa912791a4e3d3869292f7058c31244c5857625ea25dc6ab0976195c2d484ac897b131425e89a68c7b27dc46e863c94a7025420583e694a30b0c60847638c8e1d8a526c1cb0f19292669989f0948327dc4cd87710bc1214e01e8852947f020c10a4a3b857a0b0251cc083065d28d62028b8f171a03f444b865183f21a7a1a6c34d067d18ae328862a946715942304a3180ce01e41f447638ec61cfa188c371062128be04d83e4880f101c6f64a2d88c23102515c1db0c5928a6230856e944f35e46bd870105f927564ea89f685fb227417e41ab84a606aa512cd1d1ada288e699886993e235623adc75b13e11da61b5886907cd1d3e6078c11039e07dc3a7476793de0a343b443ef8ece27ba1f5c3ef07d60bb42974a1d98fe0b4250dc461188231523f9c3ef00d21fca50cc03b06ee0d12485c09f1215285e4fb88e713761f6c28f4a158a6a2512509c9f70f5a0e32508c5a31401283e4c785e48d3b076c2cf82470c59157e034832e89ff0d2450c834689fb157c163440789fa13fc0f3429985321a7214fc29f080d1c864cd8720805b00cc0164a0d813e0382505c28f0bad282619d8454873719a41cd4a0788560d0244dc9f71336226a502c2c70cce0956630825518c527fe09a8536935326a42f249fd824618024fdc98f0bc527e61ea87b68bf31b2c2fc4861885621824d7c7ef0fa103a63fb80e890432ff4410412f822604ba382cd1513e633fc1bc870490431db441048898e02079c202cd79080a35ea410c4610e521e723adcd1513e6342468e875a8b9735e46bd87011042123a097c12f07cd13c62e584f08eaf090434c474f8e9e1d5c0f547e5827205622c5c12b0fc910f62c5843c8fcb16a44cb84ae8f3b26bc5ab888884632d5c4d782308cd726bc5ab879c87370e6c33543db96ae26bc1ed464987361922228c39b08a101fe5ab807e8b1f2d5c4d7858e865b2d5c4d7832c8edb2d5c3f2455f96ae26bc2af46c196ae26bc3b6463796ae26bc31b416b96ae05aa108cb57042111864d78460860b26bc5ab83048b3726bc2cd400b935e002c6198c4887b31b041ec443d8d8210f24f8c39b1a9127a64d78c3093cf26bc61749e58736352a4f1c5a90bc100d601a802c93c304c43004149896605240a7c4af029e12ca4efc5a913b2159a062c03d0189277617485829233276448c49db92a21bbc49f481f8a6a254440f89ee93b3265c04489f493af27dc41a86829227231c48946658cca0b42090c9ef007a04824eac8e70ba9274e29a893e93a327dc4cc889a939f299419f49cd8866232c1f3412193de04844e5c53303252726091891e8d431fc43af86a090d301cc02d8868938f0cbc35449c5889a0b224dfc9c1137d030e061821e938714cc19f49c193ee20d423b49bf93ee20d42f185a90256085a360ce370b8e38e22c4cc5b0b1118864f6844b055e1b0402781cd0dbe1882221c44313e526c64fb85a90b4e2abc2f149af984a07a461347bf989a31643df49a7896e28dc25949a5893616624d1c05903cd15262a4853d048126860418598933f21246f145758aea0d024cec43510c1262e019849882db10d44c5416582da0592043c4eb010d265633382c683ab079c01c81d480eb02741cc807493230b9c1a4498b80720d2a043c49b03ce021c10f425198c2094463149878256261a3cac2af0f29261e14e878492eb10d44ba4985971e2e3435386a5140517b646685ec907f078441f85f2822f048c08b4983893608f2167cb57059d26066208c5506fd25fe112860e90ef027c43b497d8ea234824bdc1cd013a0f9212cc32f04b21e324bbc9f305da11341b646af82ea1aba4bac9f505ce194a4b7c2e30af628dc25b42fd880a225c17e47ff8b8a1ffa172c2e506b625bc0f3497385f21714400496f89960c421c5cd29071634aa4b6c09f12c925ae1688c6b18fd25a61ca81cc815302a4119496587ca299c1f3436f851a0dba4abc9570bd518461ad861107d602540f346cd83b60a0a1e6c3c500de0f32312c13f0c490b4636682d0858f1b3416342ff8d9a0bfa31fc6cd0c7d0a26366828892b727d4045899b0951256620e842107c9255e54c85e492ab133c0f742fd85fa079a4a7c6f90fea1cda4a5c9ed10df027c43749438282137a034c3ef00d20f92496c5c70bdd24ae2138393084907d61d881f507390e364fb8835071924a64fb88410bd5249e4f7803d0f71248e09484e7096924862c98d648ddb31bc2c485950dd9000e380848f0006132a48fc5a5042d24662d48999042d245621b842b086a)))) (q (q (ReplayFast.packedGroup 6 0x20843b444d9865e136232ecaa313ed13664f9836b143e0db218eca8313ed07fe26e8a3d09b107ee380864b090219746c285fb1092378c6f881ff05ae10f418e8def1bbe37440fd8d811ada3564502875a88fb27d41738688878b0b6c1e240fb864e27ca07cc0fb08fa03e42654ad3824a0852568c33b049e1fda556caad12812b3e0f4876b09a12b364a8803d13dd2b2e4f9855100aa2b044804ac98f6207324edc8dd13b52b1e4cb8abe932314944c842d585ea0b5235ac9f3088a0ada1a7c6b5069d13ae0ed828d09d52b1652b85d111c11da65fe89ef17d2174451940b5816a134a220c3770ed103ce3bd873e81cb27b4079844101c92a4e4f98a9306e2160a3e2c7c503cd1c9617c8724873f079c171839e958727ac01c80ef01910f361828a1c8163360c0fd405d80ba02c21bdc37b0481037e4f680ed01bd026e04d85fc80a70f34029421d84b20872560ca6506c92ab6556893e818b230c062497f916e25fa148c7c905211bb661f87bf18b61bb2062c9eb052603121e7c2e7079d0fc62e283f08fff0aec3ff4a7d89961f960f3849b0fc90d7e22282f900d101ae52f806b14f90c1616785b9180a295c620830506be118255fc9f7106a178255ec951127d2aee5b482c685a30cb416846c1989a1b0255cc07d10192ade4f68b7b01ea1db2217c42f13d52ad64fb83b10bc12ace04085fc839f073c2e889ee93471ddc2f5419b83361fe44d1450f93ee2104287492993ee26e4494403193de0a7401849e5851e076c3cf44bf96d227ac4f68b7b01ea2792230c2cf0b72301452b856508c212fc61b832d01ce1992396c52b0e592ac600b801900361602505c7c11415044618b81108f8b132c17784dc8bab04a427384b08223117c08840cf80fa033a088c9eb022214942c1837706e215342e985d509361f142658097055a08d22eac9f711ce1752554c59f07492a4609a89c5152115de0a08576954b2a5405c480d8256203214dc08b0c11044e4f6829b02260cea336c12308fd110e1cd866c8227044c221436786ce044e0898362951309645444a398b06096423f8599025228e2350c6770d412a8e1ea85e08e631cc4442807307cd27161b889c4954311443254a359af228d46bd45218a420e061ba858284b30dc41bb825884bb126c1c0824084b3097412c49c585da0db24a1cb8f0d4a2e32276c78d09da0d22088c31708be044235ec9f70ed60e3229bc5c31389044608889ea853327dc3b5811793362a0a088c9f70a9a250c0f48777151a0444028811705c60b740e6849b013a171435e41118a9a27dc4a18a8d0eee1dac0f4811110be0dd41b982ad093604d40f385370106170c2d982990b31250e4fb88350ba62a0c2d4899b05c60a3c0ed854d152a2a3405cc49b0172079a3e2c5c50f89045e0ee81168f8b0be44a1413d827a0aea100c49b04021f12448c04b06cd11de4fb876b08ed1ece44889f684c301f410f424b84961e3212ec26104ba079a08ac9ed00aa0af43d94111822204541b440b9810602e254fc05710bd219e61f886714392a6e2b585d114ad241e4f680ed120d2a5e09b84e709b52a561218a889527044408a89028f6727b422789ca87d71ecc1f54a91951a14da547c8c70afd2a360258a8b86ee217a544c12908fd2a1e2228424950b090423f4a838bc62abc2f042ff98d60bfa349c69303992a06355893c94d71d445354a7d807a10ac0644a7b9a6e192253cc9950b2a2792429c85313dd29de41a89f6945f27bc293812b0f71047e01e8163023d251e4a389410df6097a512cd0714490c0e4f68b7905f90a56181829481bf025406f42d18cca28bc1684a759b020c321aec2ad06b9298e3fa8a6294e71e0c690474d8ff2079a185c67711fa27b216bc2d706151a7e5c7869f17191d2e3a5874d140529b6108856494d73484534cd3713cd297e01e842b018d04165c78105171915ce152857291af19f446b44bf986e30fc2b684be94a335cc6c241d3981e074c60849e5986e0cb44ca80e691b3232c33b88b884b3096412b878c90c7294460746418d9623620c1c6310e6d05860b0818503050bee008800f10c50a2614482fa8c7f18fc32043d985121902181c3d906050b5e1ec82d68c93279432449e993ca357a4f3c9e51ab90b1616289e884cb09944f442ff990a0bfa487cc1b13cd1c7e45b871e91a319dc487483787f217141c98445012e0be41f8476391a227da333c8370ec517b640285ec8a0314d4280418f825a063a0d1c46303450bde1ca82f6806b059c01a42c78cce0b1a506c1fb0cfa3602416c9ed01de20b24c0c07d042d188e03e86228c0b2e3c5c68a0d01f90bae17586048d831b041634407880e37aa366c7ef0ebe1f421edcc6b0cc90d7e52f898085a30f6c168435d851a1b32070c35d06be0382533c4610ad9130e46184350985199e2c780e70ccd298e319873291c323844f349f19a6a27c2530c6ab113504864f7829302c604824d7c6f9135d297e5178c6a94bb0cbc1a548698266136a382c70510d1157e17c855e8eab01e41f342fd88c20bf46084651971e2e3432880fc82e31d540b84a598bc2266c4fb4a3b947627b2517c59518990bf65f582fd13dd185e30b82c6941b001434f49cb941a27b23b4c03b13850c261848de28c2f28a4333439b99fe27cc68a83790735038e4f78293097500564f6809f088e) (ReplayFast.packedGroup 6 0x1aca01ac319059e238416785b904ca002c18c8b37001a31dc148803517fa27b45bc8c05158a311431c863f0dda16243df8c3718820bf43af86770fae26ba17ecbeb0aca2da417e48e187b216e4132800b001a18e462288e105222c6259ccc430c712cde2dc8265001600345f48a83188a18e431f858905221da46204af388be2c524c4c5a91311252647386c28d8322dc4a4432d865a1b0253ccb8f0d4e2e32097c2e3025e0d12538ca7114be1732360ca790d81297e173899c8b6f25342db40d781ae11fa51dc9ed00aa28ea39cc73b0e72015c57948e9855e027c11c45c193d600f452f88b9018d10be4f588cb108223cc47886cf0b82097c45b871f11f622f401f842f11d117063b8832312e90b262e082c8966b007c00b828f0936020c0ed859896671eb4191490793da0abc4834b31961a0a0a597c94d13ee0edc2f285ed131e1b4a596c93715d11d364f782e10a561d324f8c9f704be0e3248fc089123d222e46a89f68d6707843598af68cd327c468a86688a0710ac445447d93ea10d423e446993de0a34281408193ea02042344b2b84ca0b3c2dc47af93d6022421a828f0f5d134614e84d0955f27dc35e8aaf1381135e09c84e709ad2ca636f862503992c9e2f881d6964b13ec02b82aa912735e44498d7a964734544f983790c892c8638084050a252c7e371804282ff05fc0c840eb81de012407545f984b6097c49f85f9116d0df61be837a855727cc22282aa84c3096413046278dba189a58ec4cd10d52c6e0e681f300fa097c4f1880c856b057415a49fb935a27ea486c0ed1219096e37d882704b52c665fe85d10f1d2c5e37682368ac312842538a0688cf26ec3b288e708ce1582344c6890add0eee1dd83b9042d142641485350a1214623f9c7f309b908c65bd89ed13d603d41184b1585de13940ff4b13908223544b946438c8634546904b11859e159250ec0ed012a03aa50ac9610df228521bfc37f143928ce0e78bfd14651e3e6028a568f031e043c785da87db1fb41f64b0f8b4a2a5235bc7ef0d6d0c86190899c95af27d422e88c315ad13664f9801f004213624e9c0210036274a2ddc0c90b2216ea586c2a505622802554c43513bd05560aa8241155107660ec874913dd2c2e0ed828f050121be4f6844710dd066e064880303351e4e39b87930e711cae18b872a961331646374b0780861fca582c7ed100a280a2ffc6c70bfd2c0e6078c110ea61d6450149df932e277a580c4451389136622284d895bb209c55a44fd986e039c27e48b9886a27d421b883511710ff64a883fc93a70d6c17083108d2b0bcc34a43c5959a14d41e249b9937227da1e2c9cf15b90cc619883c48a0b1aac28289d2912327cc197855111221e221a3c371068d2b7629a8acd0681082e4f98d1504161912494c9f70efa24a2287c9f70efe143a332c58f01ce1992484cadd13ed1ef61b88377110501364f7812b00991636094890889b327cc18a84d8897727bc09584ba84a309442c687bc95ff1be457ec96112792bee2d4831c943f02244e449918da625741fe472b8a4a1caa2cec2e70692264450f44118a6a14944a243c3886a00f434342eb93ea167420883c285b30b6417548ab93ee239c45549e181ee137208ec11d13c12be617784c895ef1b242fc456793ea16a4173856695eb106421b860e868f0b841a3453b8a7613840ff497592ea27d2579c7f505660b02578c9ef0a66066c1718371067d1a2e4f7828d0d1520ee356883a95df16a42d289f5106a0c72576c6310e8a0cf2148c03305212bae68a8cff12f92ba6412882714252b9e37288e712c22512572c93f0f96097a2ddc8030b761aa2571c2970411114e299853508a627ba570c16708ad2b7646e8adc89ef27bc372870f09ed04de09b81e695bf0abc4e54add933217ba56dc25f13ed06fe0df812703392b6633b811513e5260e04f8982920327cc22782f9120128264f682af14112b5e303808b018d2b5615987fb04751e263c481e6954f258415c4a9983d217aa4dcc9b911562a642f54aa3851e1b74141461d8c3a0e7238ec3930e392a6e0f4876b034d2a463e68282898b076c54a43a593ca29143e941478b8a131208cc119028e12b2123c247074913e634d83b113ed0e9627c83a4834f0a740d34a478b522ad235ac2f90cfd03ee07d86b48a83007c00b81db0a811a2616786888f3b076c14787848cd719ac3ce89ee87eb0be41fa45d59246296c2ea469f8eee26ba349c4fb0a8a23920c6c8db05d20d020c4c18d031203d434f89ec827704ec4fb4575862e15d2162c2c5181e09941338beb17d2291c60844ed952227ca168c31709d90816168846084030814100463785761a4a182c63706090a460088290879b18dc1e649c5938a27ca290c3170a412a3654689f294bf297c4f545ef93ee17bc55385e0931326244fb42d586260b52079c84701e5188e0ef8622910f0cac4434a8395362382455c8ab13ed28f600d8017039d257e010801d039d0fd62e283e6835b050c0d68738879727d417083f507951036466895f0819287e29a8aac940b0bc426b410f862a27ca055c6e5128100a608780290155010e1b6804306c500ee01d8a0493a323744e8468b8d1627ba1e2c3c513e902a605680a89347268c4fb463587c611ba186c635061928161bb86a8904327cc2af82f906d91d6e27d89448d13)) (q (ReplayFast.packedGroup 6 0x10bc4158525062e23ec46586bd071e2cb45208a130b8222ec2d5887f117e230441f86eb05d2001c48885750dfa27bc27b827d07da2cba003c3170a4a160c1b985210a3a17c42f385dd14ee27dc47d8007165a209449b828f03b628e42d4859f0cba2cc2003c5f1119627dc47d8a770bba179c30787cb15ea230445f89110b0a097c2ba89ef0dca01dc37283c5165e001c3a18a01029e063c3f082a103b6167c51c40778782258c4ae807713de001c3a18a01051617dc096859f097101de1db8a0f06a901ce039890713d501ce4fb807700de01cc1ff854508be171403d883505f216bc29d89eb166a2cb42d58297019501de03d8d650a36353c04b85c508be09542a282f90b5e1bdc35a853b1bba0fd44e6843f089a113c5bc89eb034a27ac59a899b106a33fc01a8bfd0e9a08c45b48d8d10ea0f84711838f165a104c45987cb0cea19dc367825f100631dc0008657007a00cc62685b913de2fa40e6827d046e1744182807707821aec163858f1a0e15e44a8845106021c3407c8dcd0e2a17746b881fa852f0a5c0d28b0d089a16fa28dc9eb05be151422f86b5062e149452f8075039901ee4fa845f05be151435a807b039a0c942928a5f13d501ee04b89f500f60e640f885fc8a17113c289427d921e13ec4b089f30b8a0be428d82b1054a255c13e85150bba0a2c26e427d83b6146c4f5850b0a2e09f2285c9f30e5627cc4b085c505f213ec26e890f12ae0abc4fb883513da24cc30789eb11860a94158850b0516168c571495793e60dcc21f836c8a37255c28d8b0b13d5255e30c89ea921f0c5c4f945ab918610ac30740cf93d60a3c067447b8b3e2842167c45f134d08d604f85ab149608d2109c2cf14ae243c41c8b10841f083c10980c6873f11ec1cf48ed865e238601c86a891732cd41478ae3098a28e419782e30d52202601c8aa48fcf26540e78a288fa3295c3bc82108f1327cc18a8b008f07169447746f78a8a07fa279c583094e12ac10b405580aa1cca1c1c6f714c50dee17c844f09e5097612e8383093509761bd825c8b7b16f438745b98b721efa279c9f3064a13cc0e64769962228a222dca010482116a3afc2e3062112c625a8a5b09611d7662680e70ea3315417f42118422295c487883914d91d361188c05121e2c645f58a6c8b3715ac51685d117d50a262cd828880ff08c403f47159a72279a389cd3913d1192669c86488c871e0c321470d8f06348a35dc7510c851ade3a88d22858b0b14621466b858a3112005c2c5001509961328c428b730994622456d8cd615b22b7c66b0add15ae3358c40859f0b3c2b542fd859e16e2108c2110ad505563d682fc82a305440aa46658be2041c5434305860a1992350c78913e51a564358b28840b0c14102468d8dc21f9c3ea87d08d170c9c5934659906a1c8231fc9fb13ed140e18a85028c772b1c4fb45679336159a31cc42b11710ff646e83fc848f167c123462995be27b230dc1e915210a4618c829088a7149422945f993a227da2e0c95713ed15ee17689d28acb1aac54c4251980a094452b454d99fe00d2144c6390511016640180590e9a2972275c35910ad0a2658b8288892f1aac46e857a86073134073863a846308442dc4113989a039c5844035822600d41338265060600d41338265092e00d41338265001613ac089823113de1a8411889f3006a099c1328b7b04222a0c30d8c450c7e16246208a3b0ed113ae61b8c430c7218fc37682cf1505125e62685f901ce18fc6378c59188a0b3c541430396f20844541861b188a18fc37685890f7e30dc6208b79042227b43508b69060615943468bfc84ab05041c2425184aa28f43ae8250856b1f5c3af86b7072e20243bb89bb106623b42f5423182260a3c01a803d0fde27dc3af826704ca125447e82cf13ea2a0c35e89d70c36311435588f111e618fc2c488330a6604ac62086bb0d1615ec51941bf85c6160a089c03504ce099463b83d90c360b3c541403593e600d45f48beb0526044c18981bf17d22fac2e089f6837f31dc1ec8b2b0c361b7c0df8c7707b200d436f861b17d20a4c5f582b516320b3c2dc41bf96f208442dc8b1902ba0ab4141411397d60b3c2dc826500161a5411889f70d2a06fc5f4803d17d627cc08889f5092e1534156811317d22b6408889f515361eda089c9ed00aa2cdc275844f022508c658c8c450c7218fc3df86ed0b1230dc620875f17d61f5c4d78677046117e6626800b01ce18ea2e0c6290b8200d432c8c3700161c4c32c8c3701ce31bc5b482cf0b722b1458c88e10bf2310c3864713967218fa386cc4d18b1196616785b91632234408a45c18cb2170401a85f9022919663148c450c361efc31f462984ca0b3c2dc461b8016311431c45f98eee0c5c41486ef062600f433b87f1057e245438a8691127e1b7409583a30d56186a2e0cbfd058a002c62286390c7e1efc3768589186e31043508230837f1a544fb8beb0dde2fa40ae82cf0b7209940058293007a06fc34a8b3713ed06fe61b80e703b6310c31c863f0dda31bc5628c59189a1ddc3f78b69092a23844fa8677057e20d438a87130e1a17e429981bf130e196431488910866170259bc9f317d6234408a48e193da2dec07a807e8d2b0b3c2dc826500162fa41498beb18ee0f6431c8c451632076c0ae82ad05050e561ca86948d670cec06842fd84be) (q (ReplayFast.packedGroup 6 0x17c447245d393ee26f40b942e585e20b920b9c17313ed15de284833e801326d4004417593da2dec07a856a82e721042e0414193ee050447385d313e505064ba89f7106a266c0ba89ef071a2ba432b85c103d223942e384fb12c2290c2bb8141013a05ca30bc8dd1212231455e461193ee210447389b88c131b3c42e45dd887a0a522dcc4ab0bb90a8e33882a281d7113c04f80ea8b5f0334442880a8ad316bc109424f9bf215a2125c24f0495094662685b904a22c221a5c37308620d2a2fac8fb04bd177625285828bb723043f185f48baf20a4472405392a214d4029439f8a660e7a2dfc6ab0f4516be3bc878e8b4335b40d28a2280ff08443bc807e85af198c16b459587c2163a2c2cdd10b090b5e2338df105ae15a421e458f909219822c2c8491bc915f66b98d868ae335c4327456d9ae2361a233ce230ae110f6711843c836b22cc0da88b482a7022c2ed40af89ce12c405784da82a3054c0a8437d88ce27da12ec37d04b906160bb818515ed136622f872a86071774181432b89b227ca039c32b00e515ae291856c872b0c4c1ca4291801a0a42291c2130ad5024604881cc870715441c1407f80fe295a28dc4510c990c8617383208873146c4fa43038a46168421c8ae28017002c181455396d22ada15ecb690ed908d615e8234822b04544fb424b84960cba0a3c2f9028d15263c686a88a7b10cc22281968a77111418a892a87f314a4449874b0aa50c6e18d853c87d3025c1fc83e8822b27cc29d89ef022a1dac3eb86770f6d14ee29d89eb07fe27ca29ec03d0a660b7450344d985da136229dc53b11ce27d435e453b93ea27cc2e986ab0d79146e1d6868282e705cc3e486ad0dcd13de37c86cc89c7222c2f044c585ee073225cc3ad0cad12561c984470c210f264fa842907260f240c7424998c60924630446d8042007c1c5445b802e00641c5444b99fe00c2220c615116d10be4f98433158218ba20dc803065d105e3b6829687ff00f421a82e7078629944e143f194ce0a2a1f6c6691ab10f7660287d0852f313414b43cf862a0ddc09843b78732165417f4399945a1d721c4ca490e250e0e54b87c48063341c0184297945a0a5a1bdca2d14cd0da661f875084ab171412a40318e1a00c21b0c37914d50c964f982f9089e2b2a18fca1904d21102180c5a5079d09be27d854504dd0b3e26582ce859b3134073861685970de453442c181ce219a14bcc550517039c4b54287909e1822142c9ed088e272a13ec5931aca35b213bc9f30a8a0dea138c8290866106c459426f8df224f2134c829086e105c45a42419a0e1ada02ac05700a9088e0458578844334241804203873225a20fdc56f145221d443141f78506291414041a586f227ca0c7c1e7065e04c2088c4e7022105e61098b1917d504c621588e0822304e426a40cf85ce0c7c4ce40cb85f21714227896c8173073435681230af901365fe874c80631c5468a8d1c805f27b4225882c8047353c42c8d50800300c452282690a4a00040268031148a0c5c000802f06ee006c00c80170a4a008c4fa8a77000e0a6413b827104d217742f381110dc227ac0d2803903aa160c3fa843105ba033c2e681cd13fa048c0a183bd00ae217c27d853d0e72090422d8749059900064f58007006227dc01189f514ee0a6418b852504ee09c41348a45029e2cd425d80b90936079c4d2811115de01f43e387770d32050c09883bd00ae0b0417d8633039a00041ea4023806209dc1388023037e032c01189ed013e00c413b8a4508da047418b852513d6053c50440cb81960e72011c023006209dc5228179031e00c44fb826904ee008c0bc89eb143e1dac33b87ea831f18944f741798c3a27aa011c9eb06560bec01187fc8063001c0c7803103d207bc52781f1064a27dc55789f5073a06fc468817913dd06fe4f6804f058105e61e189ea8063063c4fb876b000e07dc0c78031037e05e400389f703f6234415a89ed0bae080c2e288e883f712544f741f793ea2aba0dfc9f70ed6001c55789f501960e72018c031031e27dc0df89ea806305ec01889ea837f00440068a0b11a227b20d2c9ed089e20b20c7c9eb051e27dc0ed8007062e14940c78525062e27dc4f58b35051e076c00381a513d60a3c357800713ee19dc292831703b61dfc3be8777037e05e40bd826f03ee27ac14781db05c60b743e0807d134a1c0c45b891483ef160c1bb83710936269434c807d0286073400083d512c20e0a0dfc525062e0a3c0ed8285054a0ac40df8525062e167c2d1878d0b06121c39541bf917222dc48a41a595de1314197858305c60b7455281d500e600e4218843b019e17340e687c113fa0284142822308fd063e4f6844f013e0abc416845501e202e42cf85a315de1ddc0a7849f134a170c05f80bb0f21053e1b881be81732cd414781db098a02e419781be819f27ac14781db00fa033c2cc80370a92217a065c09d07322aca03dc37105c60d1203bc1db09360a3c23f895b0441010609c84de800f0c5c17c845f0dee001c26585c50a8a2bcc26b832f13d60754218843b00860da4226804106c200dc1ee86f70482138c1458b0d050e0b2a039c17b005d01be11b897c800f001c22f85f10e56001c22280970a8a117c35a82f9020e05ec1f8806f0c3e0e240e6400780f607dc2e2845f0e4e050c12a854500e627ac4fb8907166a) (ReplayFast.packedGroup 6 0xa5c30983890b0a354442a887f0be50e565bd857d0c8634545398d150dca185c6e685d10c2237746c68bfd19fe184c1c487790902163c2fd86f70b360fc2191cd150c8a0e544f786e50c2e37345fe8be904ce17443c7866b0c2237744208d8d079a23c447985f50d9e0c8c32d8cff1aa22c442c4823712fa29a42c286130e220a5a1e6c9ef0dca185c6e68bfd17d2099c2e8878f0c2237746c685d3071a33fc0ae8d51046e25f453485850c262c4414b439596f61f9c355839506ba35443c083cd099d0e5663b811513e60de44fb854d072a0e421e6c0f50ba22da41e68cff0c251e06133878f0cd629b42c4823714e62da41e644cf94d216121cac395037e1b7c1578075072a027c26781cc8b372aec1cd439193de1b9430b8dcd17fa2fa413385d10f1e19ac3088ddd108236344f68b7914da162411b878113de17445fe8be904ce1e3c3358b7914da162411b89ed0012232c47d86e50c2e37343088ddd1b1a1d943b78771189a15f445b85f50c862da41c88ae502e6253467f89ab1a2a26144be8613058e0e243bc839b0902166c37b84f88f03345459187e711e223cc2fa86cf0646196c67f8d5112fa29a42c286130afa1c463c087108fcf27bc2e88bfd17d2099c3c7866b14da162411b86e50c2e37343088ddd0ba60e3467f857d1aa225f4309844b0b091f964f98611000d06562b380851029039604f80e48173157405c4059832a0c5c02c80c88fc70e5c1d8831c8e8b0ba40d446979056236213dc03d0a66053c171869683071d140c1423384f6029411947e18a6a053a075c2af01d51f7e064880315e115f6626857d05151f463728d791af6000c44e889708f21b44387846e8e83132c3af81e68a2b35946a789f50db215b428a8a268d7327bc35c87408f9717143df44e989d227b22d0cd4f0062184c6a785a10ad91f1e536824a8b0b1de451185848f7f21c43e247a787c23774018851b0902163c2fd8a5114461714438838a8b0b1bdc2c241fb82f22ff43b681fa8e531b542c7452396f601345fe8ab703f7148c3948a1a83132ff45368689031207ea3b9c2c713ca2de23abc54505f2240a35bc6e512c20ae22ffc3a513d913a606f86b7100d000e27485ff000515f60268bfd13de2fa42e88a6d1435141e2fd827d94a209f42be411793ee20d408b41658b9a059408e4225813e27cc227822487eb025c1fa437d86fa1b944b085068e9b27dc0ad877115691b364b086e513ee0e5c4cc89510f321b043b88adc8d0f076c3ab4459936611622eec9f70f5a2ad2112c225138a127a112c9f300922a2a0f0c773044a0782221c5690cd50ca61ee866a803b04a400e801909960ca2125c37b051509266b283fb04960de432540b19a2a359467f80e7189a25ac5128d650fbe02c412484428b2b0b9c29989cf0d0d06fe15781be8497344c3668cff0c2508ee125823a8b0b120427cc5fb0b1d12be2c2859507c21772054c44f013e0abc412874d072e1eb445b8a4709f207cc4b282f30dbe073443b80a1015212ba3a6c8e713ed04064738845108e22b408043ed8e9a27da110c22107d91c4e3898a228cd319a449085708b1f267c2c785dc8f47239c4fb45dd88ce093c2ee42b98a9629fc15c446b828611aa3c8c9f30a7e0dd41b6477987f619a2025c551009510be1bd86ae869330dc1a4404b809610ba36ac7390bf50ca600c801d065119264b086d48593153c15882c88ad30bf42b4817887bb013411883dc849f37c412744679bf2119a2b8c6490ae1114622885708c9729ec32546cd8c92192a326ca7b0c9919a6324864c8b1328b42c4459b8cd2356a1f8ca491ab50d262cd83f083ab0d240ea450f8d9a27da0abc50f13ed05460ab815083df07bc4bd4009919e00222edc9530bb5166e03f859a8ed3012434983648ebb294c289475193ee26344d585e48c0f1f0426c435d93ee266c3b2835c831b0634303474b9216079a3a1c2af037e1d2a2dec7430e8e16f23a6c83d14811d2e223809f055e25543ff407f80fe05e2396c3170e591ce66b283fb0db11c564fb87150bd51cae35684788e2b2aac2f145238a463152389c2970c251c3617c855109a91bde1fd8a50826b0ab40ed81348c03048c0f18600810327d417380808dd7005c00c8890865300843a487e480a327cc2a8805106520aaa167c525059d1b9e3ed88948dc330dc5f4856b12d6039a28acd6d08b6288a009c147002614520a3c4451192051a1a4c525062e0b8c1b883488dab13ec471846a84af135453784d2841b095c106459789f611e427a86ac884f1bf437c8596848f100c1234081884e0202366c98f13511ade15980548d072ff4341469784d20cfa287c8e70a1e2bfc49488b68c9f169434b4249986e1c0420282490fcd18ae4f785330c9d0896112862a8d5f0bfc073468393de2fa42e887688cc323240e6457383b615ca327c1e303ca23243b381cc8c5f23741d0451591921a521f8c28b07e21ca42b543a192a21b944a2405393ea109c210842300a502064fa83a1010105e617e817885cb0b940f3435d93ee26f428a415d8cd61efa0a0cb330be9045608a814102ba0d7228ac82f0bc5112609087a6828304544f781410d5611244ba8ae903b614544b088e48a2b145436a444993e60952164c4490bd20b220a0c141022a0ab430c416d86ee05b2312c8dd15790b5e6fc82d68c3b))))) (q (q (q (ReplayFast.packedGroup 6 0x191406488e705f223746e68ddd0d56045463b8059012e0ffc6a78533007a33fc4cd8d651b1a2ff41288829116e053c2e28647031a135c07e81f516f201340a08b690ed909464ba85db022a1b944f989f7030e0be441a838f11e21b3c4cd8197036a233412887650cce1fec31f86f102aa0f8c31981bd0e6d094608a8d8d13ee31dc0648d6513e60de402c8975106a33fc0c386ab0a9a025c1ff8d4f1a2a19144738ddd11ba373417c8b6902f205045fe844305fa16ac14982510b8a135c11b897d14d2114424080850bf61b646bc8d7b080a222444b86510eda2b0c5bc424d97d6093441488b7029e17143238667031a135c0fa8b790491093641a838f11e2345446e8dcd0d9e239c67f899b1aca36345fe860f032e06d446088cd02f2110c58881730eca199c3fd863f13821bc412f8253160618cc2c4823712fa29a42288481010a17ec36c83f9037a1e4a124c04d14da05ce6b2815d046e25f4534845102e6120411cc5fb010907d617c844f0eb906f639e8195828619220c3c9f313ee25d441a81150a9a31dc0648059012e0ffc6a7803d052633fc4cd83791aca36345fe8ae90a32179432b8d150b56171c322817902ba08dc4be8a6908a2061c4fb883515d2266c2f285c70b5614cc01e829311ca13ec4b082f903de04442dd86910745061e5f58b1102c2373424081730bf602144b0893d0dfa1f7a0b9cd650db215b438084051ada073c3894161878a123424e84ab08f2207c37e8a54812f20d467f83791aca36345fe89ef17d21744133878f02c22ff45f4826713de17443c7883519fe0e3c1bc8d651b1a0fec04b88e711e223746ee8dcd07c234543228173116e199c0ae80cb046e2de44be857d0c96184c24083890e5105ce41a838f1a2a1b3c1fd8bfd17d2099c4f785d10f1e19ac2ed86e519fe35946c68197036a23345888589046e25f432584810b1e17ec39c83890c260a5c3b286670ff618fc4e0815507c618cc3cd873c812f2ff45f4826713de17443c786e5106a33fc4cd8d8d15d2195c68a8abd02ba19146e68237162225f414b82490c2612041c486d5012d05866a781610d56239c46e8ddd1b9a0be468a8645162205020b0cd4f17fa099c2e8878f0dca20d467f899b1aca363457488e50bca195c68a8abd09f625842e3815d0c8a37346ee823716220f8417c897d052e044453483950c2611442e58481030e025c28a85fa82830f845fe866b0ba2266c2c4823712fa29a422884810b1e17ec36c856d1ada288c30982970eca1bc43e8411d812e209441387ad1bba0f8417c858f1b9a26641d08add125a0e1c32440978dca239455e89611b9a02166ee83e10b1d01664f989f7022a0c5c2928059106a2cb4307814f0b56230445f8085052600f40b486bf05d2066c0b98007165a05843cc871704b5021659688350c1e22fc46089ef02e61b9441a899b0bca001c4b084590a1e0f8c48e846e80b314944f989f5086a01644fa82e7086a14944f989f70282021441289370f5a14941908435062e27dc03a800714e207d436687e313620652042c1150dca27cc4fa82df06060b9c21a8525062e27dc03a80070f820df447383970b3a1484190857514e20dcc1ce86df04b604741d881d50b82021417580970b8e2c3411c8233049a179c168405993de249c149803d02d2049c02c417391ce001a0b0c6e5165a20d41c7899b0bca17742f98007122e246c22c850f0c6905062ba825a819327dc0a088dd1b9a1aac63b832313ea0d7408a80c913e6241c27c85931a9e33fc5fe8b7b009a057411b854d0d7627b407a8611189a36345b4852306fe1e9c68a8612828331dc4fb832313ea0d7408a80c913da0abc4f9890709f20de430883e1076e00f414988411336353c6ee854d02e617140ed8ae90a3226ac4da82830dfa24f468a8b2309f60504308890515ae21b445d843715860f1424687be8283373467f80d397fa2dec026815d046e164c6c6897d14d2146c240858f0bf621ec52888bb14462da446088bf0c262adc581829681930c8c4fa89f711f603244788140819327dc19183b7052600f40b08dcd022a13e467f854d18ee27d41ae8bfd16d205e40ae82370d76002447d89f306f218441f08841071e164c6a78ddd02e60fb40ed8ae90a3226ac4bf85ab037a22fc0648b030b0a253438586d3079a2c1435282a716f2034c19943cd97fa05e40ae8237001225341e68985082d16160ae823706f2164c5f58b11052e0f320b0c8fb108227d44cd890911ba1a3c3d68ae902c220444398ad689f327cc1db8533007a0a4c4fb832313ea21044cd8611165a13e422f8317108216ac2e288710b7513e64f689070f2a0e440f486fe876f27dc2a6811517fa2fa413389ef0ba21e3c19189f506ba05745888c4d14360edc63b82970c861b942c98d4f0c2237746c683e113e60de427c861113e6001a27cc6171b9a0e521e6cd8d072b33fc68a80310c26146c511848114a213e21c8c45f0a8a21c43df882d08260752191c9f307fe18441f089f306f237744fb8c770a9a363408a8bfd13de2fa42e886e50fca185c6e6839101ea0c8c08a89f70a9a31dc4f9837907c21f941c880f513de2ff45f482670ba21e3c3b28c4d02ba08dc1ca8bfd04ce17443c7876502ba08dc3b78771116e1b9430b8dcd0c2237744208d8d0bea183c3048d15164605cc67f8b1112fa) (ReplayFast.packedGroup 6 0xfe117822b0c9100564fb8115002a016436381f913de1b94001876513e60c5401f8535029e063c22283c9071a249406484e8812f053c0c7405993ee04544f780150dca000c02c89610d6e2a9c2a582b300ae0a1202cc097022a27bc5f4826716322ff40ae8c4d002a07e437285d1000633fc215854d020e27cc0cb8379062a353c41a81c11b9a016401f8535029e063c07e890701c231dc11b86bb0a820abc5bc8d150afa25f430982cb1446146c5288307028229d433e839b16d20b1a083c00713e500fe0018315085627bc0fc86e50d720aa401f82a108361aa204bc00313ea065c4f94015800627cc0cb89f5002a1e8c4f789610dca10ac18a8a870d7a2ba40ed893d020e1ed200ac17313e627bc001842b062a14ec54389f5074e0eac30389f7106a266c32b88f10d561d942f186f1071e223c0018445022a1b943cb879b10e2005406486e913da0154314401585f2000c22286e5002a199c04b88b7128e07b427d867f057500564f680150c521ad427d8054832f043c0eb41738b8a04544f78be904ce2c645fe815d13e60be4372800319fe10ac1bc83150a7600d44fb89f51a9e176c0b98d65032e08e44688c77046e1aec127894d1a2a25f453484510466224c294848f00b22c141268110849f33fc01a811513de2fa41338b1917fa05744f9800313ee05cc11c88d118ee08dc35d86e50a76065c6b28d4f062a10ac2e282f9034a016468a8aa10465093627d818284730be43a189ec846727bc372853b13ea07046e689f71a9e0de467f8be904ce2c645fe815d0ba2234463b823712fa29a436c8307028229d46b68a230c262c4414b41c193ee23745748624832f000c4f9831508562a1c1d583a70c0d05ce00189f30a7627d44fb8d4f06f2171417c811513de1b942c981970c2e0704119811513de1b944f985c5000614ec4fb81970c2e07044fa85931a9e0de4355887116d205ca119cae90d2604445b481728383000c18a842b150e0f7c4fb83ab074e0eb429d89f513da18840df82af08ee0aec36f823282e733fc01a89ef17d2099c58c8bfd02ba174458883990d7634544be8a690a36313450d8dcd13ee23443028c770516184c5118a51060e050453a81730cf9069643881110d561d6a0cbc9f300060c542158a8707560e9c303418794f226444c241738ee60e6a0b8c52d070105564388315079e1efc0c784fb0a5e053a0a0cddd1b9a0f844cf82d681c303844fb4117887a0f8412740e18ed61fac32a889a8197022c2bc40a9864e199202fc1a51445000e4fb800300be27cc05482b50cb227bc1ff89f48153000c4fb805f015227d43b58116815327cc070800313ee017c47380cb15fe20a450a86c313e6258446883fd05ce27b44ce80a90c2103861ff89ee819727cc000800280bf0384299800313ee050441a8a61007a27cc06589f70282266c001876b106a1bc44f982f901c20ffc08a88d1024214cc53086770f6e1f6401e829310e2017c2d5863908661fd437c838f113611dc49788b70382185432380a30d0a236c4e68737035e05c4248405f818e16ec41483a3032e017c03087ba828303844f983ff13e9039617182f113c103864fb89ef000603843eb84f70cf619e43b589f112e903864fb800313de23444f682af13e6241c5898141071e226c23b8a610b8a23c4438815505f2113c04f80e507ce20b44a587bf03ce03c42a780e1102e100c44f4155906621ec0cb8881088105064fb800313de045446889ed13e6241c58985f902820f846e6837917fa2fa45bd8a6d04ce17443c7866b0b120e6462680f51bba15346c689f51aa234545918cff12fa133c3098b69060905064f68b13028227d459685c5072105062a2831708be1494173816d0f95032649288f311e21b943fd8667012e1c7c31987090e6d025e333815480b31c044768888800727dc02c89ed13e6000c14980970192239c4b083ff13ea045c57481e9127a0abc0a040c980b227cc00180c90d5614cc01e80ca82831bf414140cb93da113c41682af013e252c48385c510e21efc19d80e100f503264fb811518ee032402c89ed16f627cc001809712ea20d44cd803d0526113c1bc804d0a9a36345fe86570bc22ba42e08d1503d214642e38645013e252c065890b0676353c2388ad7120a373467f855302e5025e00189f300b227b44fb800711ce0ffc4fa8096800727dc4f7814112ea000c473896115d22392001c9ef12ea176c4fb88351336050463b811517fa01645bd8be914da013419485d10b1208dc4f9837913da03246b2854d1b1a0be40c386ab11ba37340658d4f04721d944e086f1136e34545918cff000508e608a89f718ee032402c89ed16f627cc0a089750196353c6c6854d009a0de44f78bfd17d229b419485d10b1208dc0c388dd1b9a15f43218d1519fe05ca001c6e512fa29a42288481010a17ec36c800307f211e4368873b0f2d07d624086d90471061e41a899b0dca2ff45748abd0cae34545918cff1b9a05cc0658d4e823b021408e88dd1b99050602c89ed13e6113c4fb83170a4a25d441a800711ce1c8408b814f0b8207a42e3882d120e1d2a04bc38d03d21e5202cc0c913ee31dc2a68d8d022a2ff44f9837900b225d44cd8835071e33fc04b803d0a660ffc6a781870d56239c46e8dcd05f23454322824d13e60de44fb854d12ea20d41c781871a2a)) (q (ReplayFast.packedGroup 6 0x27cc17c89b7135a2a742e3860f0d9e1cfc45f88c11166097c02583a302421fec36483e30c661e4c235873c808f05fc4f5828f11e223cc4bc89bd13e60be42e380470d9e09c41348730808f02ac0f3817f11e623c4367897904d227ac1478702804b27ac4bc817f012220a439185c7137a02ac001828f011203844f982f9008e031c0128202812327ac001828f011203844bc817f11e602ac17b87af039a080c0f98091116e079c391870282ff27ac4f980ab13da0cec227894a821b27b42278003051e020c03480df012a043402783e70dba01e42cc40a593e627b42278263100e079a013c0a5004e0aea08ac937137627ac2e380ab12ea04544f983170d5626ec2e3872702861c942a282f913d614f415b836d00ae06dc197893112721ccc15987fb100d045635588f311e227cc18b872513e61b3c4f688ff0a1502ae4bc86ab137627cc2e3801b0042007c08a80ab0a8a1f12055c6ab13d62374272897512de11e4072853501550456414817f0d5626ec4f982f913d6171c1b8818d088a1e2421583af09f6015c49a84e505c623243d584db0da21ccc15987ef0ff627b45518115014a18da0c6c46d1a2a26ec4f58cff006a191400189f306e220a40bf89bd080a007c010801b05f235946c6818d0a8a14fc2a788dd11e622dc6e684e505ca0b8c0a7828f0622353c2998531080605044be809916f62de407987f7044506364f9801f0042006c35589bb0b8e1f120bfc6ab1376171c2394173906a25d20aec97d0281054610883688293083410a41178612198c2338117052904de4fa843505c20f2c4ef84e2824f0d7c09b870c802b37344be8d65002904761c98438822b079403e83ab0135041e22388c90856000c147890d012a00cc0cc86dd1031040600186dd1635038e3d787030dba21f40f340918dba0242070c1e31391035e17f80e681831b744c04099986e08c4132804d0dda2ff44f78be90ba229b421740158c260e242b88481002a0212047c7ef00d502364f78343065e04943fc817f043d01ae4128641116d019606080d680c702cc26d40598f8a132c27d8501074212da02ac82111220dac27d875b00ae1c1c4a7405393de0a7401e86b0802b17ec004c7391aca1682001c053000600544fb800911ce25842f889f3062a01645748a810c3a114c37e805513dd016600189f3085600544fb800911ce25844fa83ff13de0e5c30e88b70e9a02242b340558292122c071405380060054210800300a60f3c4f94053800610ac00a89f70012239c4b085e90bbe17c44f98315088a184408085c10b8e014c57486bd03b60f1c30e893d0a6a27bc37e8149052600f4429828306861fe40a682a507d5014e001801513ee002447385f1129225844fa82e700aa0e5c573861d00a620942d485dc80ab01d44f784490785004e2e284d70fe5002e5fe800b07b219141244009800627dc215897513360024149803d011a27cc18a88350026223c3b282f9088a1bc41ff8533031a0154001800913e627dc2158975106a004c31e803d079e266c32b86ab041e0e7a02ac40b07ce019403180d08027004c4f980090526000c215803d002a01540f88803007a10ac18a86a90a660a4c2f485df00b201ac09385b1149a0642035c32f02721fe4136823a8027000c4f98315001200f421580150bd2177c0478975000627cc004829301c20be42e280130d56135c035408f93da241c1f782af063614cc354814f00b21b7c34a8375027202643b08ad10479004e2e2800313e6111417c8009007a10ac18a86a906ea14cc00a89f712ea266c149808d07fe06342f485df14b217940f488790026059c38c828306b20a94088840107ea016202fc293163a12ea02ac53300060c6c01e8293085611244358591033500264ba800913e6000c4fb805f0eca27044f783cf088a0be437285c50f361e5c02a80090b8a00544f78975000627dc02f876513e61b942f88421106a199c1c6835f071e22dc355815480ab27b44838629100206fc265805507561caa02fc003001217144f98239088a0be418a89ef0dca25d400a89f70be2108441a895906be0e3c05182a3116e0554355869302222082004c975000610ac1ae89f3062a17144648107000625d44f988c9002a0d742e2831513ee20bc1c789ef0dca17c400482af013e255402f86df039a0aec485887703e6023c45b818f02aa131c3c4410793da21bc48381bf055e027c36f895512160734197861f01761aa202fc2af088a0c54215802d009e1eac1398a1d06e2242c0c74009800600542f889ef022a1b944ba835d13e60f3c0838d4f19fe27dc2a68bfd17d2099c2e8878f02ba20bc0708c77046e1aec2c98b790afa00c428d80090b8a111417c8315189a17a42ef8b691a2a1e44309805f14a2047453a867d07360b1c5c6894314f2041407c820702a21b4c20181a501f9041e18a842b106e041c19782e482832a8453481f4823b27dc187811c820f0be403a85c510e206944c586ac80d701ac02cc42b007a0c544e3401593e6000c4fb80591052075c4fa883513360054149842b007a023445184a905d214cc0a440c98a7e13841d94059802a00f4001842b13ee27cc14980590df2032446a859513ea226c23b82990d56171c396880302a90166001801508ae2b840b182bb00b103264f98003062a10ac5434059800627cc18a842b150d) (q (ReplayFast.packedGroup 6 0x278c0338c37009637346c68d1513e626f46b289b7135a33fc1bc8975006a22fc42686451af60bf40a0826512fa01a455c89ef17d2084c376823718ee1fc437782bf127e1f54369406993d60c4c18c882905f20e8c35680510d2619fa024c025137627ac0018a9d004e278c033828f00963734414800f1b1a26f44f982f91a2a35942e389ed16f604342278cff06f20c645328313064a00d432285090172353c03489f3089e0be468a89eb00fa2ae405e89ef01321a4c4be836502820124444406987461ab40288123015e1da43e14067862e27ca025c9f303ca078c1d14027804a1d8c4ba89ea801f009c4f98445004a0be44f58a9d00060a3c18a804b023a1b5c03389f508520fcc1fb871d0112177c2f48791140216940368027004a2a744f589bd13e6003c4f687fb062a012c2e382f9088a04741f280a300ce27d403485e10852277c044828f09f60db419b80c680db18bc4f7803d01a203fc0848ad306b501a618a8971115e229c45681970bb22c9452a4067804e00943b1404b8d1627d441a89970bc1009e2e389bb137a012c4f989eb079e0be4222806909960254001897507ca028c36b8027001e00944db89ad153a20d42f089e3132627cc16a806d13da1fec21589f3062a2a1c2f485df088a0a3c4ba83cf09960b5417c879113da1b9405086e5085627cc18a89ed088a0be427d8649164a1a840a180b302521cf423f83e30dba231c019806705a5028647281830822228c45888a90326053c2ec818f00ae04a4050800302520a3c04485a502920c02050c36b095a0964174829b042902564f9832b024d01b64f7862b15720142033c6a70199012e0138dcd001e2de44f689f3137a111401289bb05f234546b289eb136e26b454e85c707260eac1d384b913ea353c2d4899b132630dc0258bfd009a1fec67f83cf06f20c5421580350c8a0144372806713d60a3c17c886b0256156401e8533014a01ec354839f0996017403680ad09d61352033cbe9013225f403383f9144e18c40de818280cf29a42288a6d0ba20f846ee86d9060e163c53a8d6d1446184c1258c770cee2da434681870409014614789ef10d612ea025c9f300a204f41c240278be226f42e389f3088a26ec2a2845f0e4a0c9c17c84dd160e0e4c4fa80250972266c2d480fb0e4e009c02187c513d61474249828f0149003e4f989bd014202542e382f9088a003c1f280dd0556153c351836b00d227ac0128a9d0096019c28080cf0006063c4fa802d0a0604a441a828f0bbe278c139821c809727cc4de80a1012a171c17c8445001e0f9406e82ab0a9e0dac02589eb004a2a74001855f0a06177c12c80a7051e046c0f188d308fe27d42d488350bc1029e16a81cc801f171c4de89bb13e60be40258025153a029c055800f097204742d486ad015d02ae4dd89eb13e626f41d385c705f2012c0e680a104ee019c27a84fb014e0e4c4fa8025022a12e449e85010b52266c05784c7025227cc4f5802d0856139c050890100ce0be427a854f09f61114027836b012a1d9c055808b02fe1fec4f989eb15c603cc12c88b702b21b2c3a4873a81570a3c05e821504e62b8c12c40a7937a0e9c05085c713e60be4025802513d6029c00789bd072627d42e389f305f2012c01289eb097216a44cb86ad02460f3c3e18083020d029e0e684f500ce14040a7842b00660cec06640a5808e28fa050c31513e502564f98315015627ac4f9844505f2025402780df065e0daa04ac9bd0b8e27cc17c804b0d5a26f405589f30b8e028429f854f033216a44f982f9009627ac2228003156212544fa89971192073409187c3100e011c04a808307ce036414f8214814302ac4dd89eb13e626f4222802505f2171c1b18903008613742698495028a2c1c4fa80a503ce0aec06d80a1014e0f9c07484b8833326f405589eb13e6111401282f9153a171c25c86d700d2065c28088170b01065e37d86f5156903a62d4899b043102ae2e389bd137627cc17c804b01561514392832709ea11d2055c5c7137a27cc17c804b01d2045405540e9832e26ec2e389bd13e60be40258445004a27ac54e838d106a278c09481990252139c4f989eb0726107c20a84210266066c4f9844505f2013c27a806706d614fc2a7893d0a02228c2568ae3005a096414782e908fe0854135808b050e03a20cdc2bb0d5a21a20ccc0b508ca1ab4371804f09ea0dac2a7850302fe00b20cbc97513d505fe2ef827304b211fa05ac0b5124614cc39a8500826727cc17c8596822b27cc18a89eb05f213d427d862f07de27ba055c9bb09ce27cc4f585c70d5a136c23c81330c5e073418d89ee80cf1b9437e871b13dd012e1d58408804b1aac4dd89f305f2171c26b89eb000602ac01281e71669011e0338754804b011c0128d4f13ea05fc05589bb13d603f40018c37022a23746e688f111e626f44f982f91aca005c51e845b0096005c02389eb0156063c4f9404b9b1a1b3c67f8b69065e00e401a82fd0d52082c13289150c7224d449784330096144c1d78bfd02f22de402b87fb0dda1db40d7837b0d5e172c5758140831b005c4f9832f007210ac43283ae81232fa45fe845b147a30dc4f5844f088a2de46c68b6919fe081404c80350c860052023c9eb015627cc023808303ce0f3c05589eb008e020c0f3807d011620a401289f502fe23c447989790d56) (ReplayFast.packedGroup 6 0x26e2e889ef007a23744af8a3d086a01dc44181cf07720fa204cc9f306f234540518d650c96313467f89f7186e22fc460840f0ad22c446ee86c512d6184c1c486d90bf60c3c08b80b1034e353a04ac093114627cc4fb8079106a01e4049882913ee23740ed8997000617444f7803d085602542e889ef1822303c00f837100ee0b0c3a284fe812b261c0e7409393e627dc04880930856237428c8acd0ba227bc29c81db00060a34607895f147a0c542c885b501062692049c09113ee237428c80790ba227bc14688350f66171c04988c302c227ca049c079012223d44fb88350f66171c4eb85d113de237428c853903b6265c001828d1822303c30788b513da109c3e68093127a1f4c0e782c313e613ec0b1817d15260e8c31183bb120a06a2048c5d113de05a414684ba80f327ac03c408f92ce116203cc9f5000617444f781db034d01de1a382e106e215da037c53512dd018e29a806280db003c1e985e280d7071c2e889ee80d3197c337877502a6031a033c003157221aa032c03d0d2221aa031c315029d01662168ae280ab000c14789ef024212ec55c816706360732025c37b01ad011e03281290961010e4fb800f134500de0738c4d186e08c4132811302a1009605b80c2804719e433d825f13d61ddc00788f90a3e11f200bc00313d5003e0ed8025153a011c02589f5157e16a400789bb13d6000c147802313e6171c01b801708c616a44f58003051e0b7437c804313e60be44f5887d065e160c292850100b2013c1b6404393de14cc2c5403793d602f4273812900fa11fc3568062802f009454e804b13ea2afc2d4863b001e26ec4f58003051e27cc2e38017017a02bc03e86ac802f011c4f989eb051e008c17c8055002e006c1bb804f0dd6010c1b5851309f6015c01b89ed0df2151c065801b002e008c01289f305f2010c289826f13da03cc45b4055804a2a7402589f5157e16a431d800f13d60154041807d099607343568123096101560238a9d004a012c4fa89f3157e16a400789eb00060a3c01182f9043601b40f9805500ce27cc17c807907a20cbc0f38891138a0dac27d826f00ae023a033c87d0e8101560238a9d004a012c4fa863b13e62afc2d489eb000620344f786ef051e003c036821b137a008c17c85c71462026c313832f0996079c4f6875f05c61fc415f83d7059e0152027c03906ee10cc22789ed0d5219dc31c404b801e27ac001828f004600944f98a9d0112012c2d3843505ee1b7405e80e105ce080c04a404b814227aa007c7af002200340078047137627ac0118d8d004a26f44f982f91a2a26dc4d68a9d0b8e27d46a788f5106a2afc67f80a30b52264c1bc829100a21b945b4804b13e60044001800d00a21b9414782f9089e13d4027802d11fa0dac2a7850104f209d419c832f04122a22025c9ed16f219dc346806700ae012c3a38a8f07c5019e4f580110006003402885d117fa373461b8d6505f61c645f4809912fa00540a08a350409012e3d08195129d011e4dd89eb000630dc011800f1b1a00944de89f305f234546b28a9d18ee012c023800d0022019c3d7804680cf27d46a788f5106a37342f089e319fe028c1bc829100a22ff437282c500d22dec5bc87fb089e13d4397804f06d613ec5f483770306099c5138b1900ce0502034c9eb000630dc5fe82c51b9a353c4fa8d65009a1bb411b897d002a05040138d7b080a2fa442688510e3204ac022807680cf1bb4037404793d602844f58003008e23d44fa8089051e009454e85e10b4e04dc554843505b61b7405e80e2808f27ac0128a9d0142278c4dd89eb00060a3c4f985c7008e04a4057846301821ab2023c9eb014234544f980a3008e27ac001806703e6079403e8ab913de01a44f58003051e085c01189f300d61214245858310fa0cba035c9bb13d6000c1478217025a00944f98a9d0b8e061445b887d0d2616ac38187c480d325d44f54067808e012c63b89bb13d6000c1478023004a27cc4de85c70d5a019c0078c370046363401289f3137a26ec4f585c70116022404180f313ea353c0348551151a0e0a034c9f3065e0be468a89eb0ff601a45bc844f0a26240c1d784e5029e13ec02b80e50a6a01ac1e0406997fa0b1467f838b1b9a35944f5804d0dda08dc4be8015028210140e780fd057a092a033c06d05ee27d416e806701ee1b942808583096e0ddc034406793d6000c03389f305f2345426e84e501fa01a401c837700860d142998090814733fc1bc80350c89028641a8974812b1ea42e7406993d6000c2658b3480cf27cc12a40478096003c63b89bb13d6000c61b80231b1a00944de89f305f2359454e85c713da2dec4808231009a09943768289046e2c8c0338dcd00d227d46a7883513c6011c041807d0d5a02d404a404793d6000c61b8b7b046209944f68901009a0a2459189f3089e0a3c17c8d150142079405e8046814327ac4f68003186e2dec1188265120201341448b2313e6113c17c8d150d5a02d402381da812b0e2c4f9844f1a2a33fc590815c808f27ac0018c370462099402686ed046e0a3c2cc880d008e27bc5f4838b004e33fc00a406d8dba20640e6406980060a3c044855d01c21312033c9eb11ea25d2025c9bb13e6001a024c22b06dd009e1088bfd0ba21f1a011c9eb02e6009454e85e1001e20a4024860f004626ec4f58003004e)))) (q (q (ReplayFast.packedGroup 6 0x38454a87bd07461ea4172404593d625d44f9803b13de025c12a403b93e627ac1ff89f501b601c44f58141053a00f437c89f3008a07a406980dd116e02d407b88b5018602bc29981ef03160e8c16e86a9007602f41a98359154a121c0a8404593ea050409589eb01b627cc057829d02c2076c02281e7154a2bec4f185c50d5621c2022c1ef0a66036c14e803d063e0b74022800d03e601f4080815f116e03dc063404583de1a5402280bc80e301c406d888b08fa27aa038c0b7028227ac14e80790106091403885a900ee261a05bc9f3000d01e64f980b70a8a27ac0a0829d0a5600f44f983170326049406a829d007a1be44468961012e27d4044864f00f210d424c81070212038c360419393d627cc17c89f3062e065205bc52b13d600f44f9831708d21ee405b82f90a8a0cbc0c940d585f2171409c872509aa145c06a819c8327064c1a1419589820cbc0c9c4c902190636461842b0d2d05a64f78169097505560aa89ea828b05144f540af86e209ea03dc1c3039202ba00fc01f003601ec4fb40c3818627aa0c5c8c3067e29941a040b1828202c2046c141011901a64188068817b00f405e40b9817227aa0a8c15113d501be4a8806e80cb01944f54055800601520c4c1890d05061e41981e0830b003c2b14047808e27aa04ac09513d504de0078136830718bc4fb418195de27da0bfc00f0ab501662ef805881c3000c070417d800628aa0b9c0030c59058e0018b3482c3000c3ce415d80061a720a9c003186e0bf4132404b986e012a0a8c0a703fd009e5f4802682932ff43b68348828b00640c64003800627aa0a0c00313d5025e04b89f680f301e44fb40b5816a27da09ec83513ed008e01189f6809f013c4fb406d80da27da09bc6e713ed003e00789f6824f20d44fb4101820227da08fc62513ed023e04789f6823b17d44fb411b93b627da08ac94913ed043631c89f682130d3c4fb4107959e27da081c69f13ed03fe41a89f681f727644fb40f9923227da07bc91513ed03ce3ed89f681df1a044fb40e987a627da072c8f113ed038e42389f681bf1dec4fb40dd8efe27da06dc83513ed036646e89f681af23cc4fb40d38efa27da00bc2fd0226099400b8c368083151417c84cb0081033e13e8092815b27cc031875b0f11025e4f580cf13aa025c4f98835015a03ac4f640ad920e27b447381db0dde034c4b085d70159034e001828f03ce2a944c485c7121502b64f9814f12c2104204bc835019e1bbc04b88290169025e4f58003019e2cd447386ef0a1e27cc0ed80b5104e209432e85a9152a19dc47389eb13f2285404b80ac81a3209c412865c819f00044f940cb9446345430940c58b6a0642061c28f00fa031a060c11f13dd02c64f983791a2a33fc073896b0c26288c61b82cd01620e6c2c98a0c80f3022403c40bd874621ac42b40b9885616ba05ac8e715f902ce4f586fd0dca12ea057c1c5151d02b63ea86ef0cee10342db89130afd02ae00189ea812302444f640a780062cd426540a587aa27da050c6790ce217fa04dc1dd0cd9026627280f90b5d0256077881a812719f4186409181de2072043c0030ac22a9203cc29d024a2b3c2d388ee80ef07a418e407182560852035c07d1349015614784a709560b7436e89810399004e4f982f9088a1ad458f801280530bfc1ed8014801727ac02a81cf12be0e2c014806b0ba227bc03b812b1b9a27dc048800300f20a340e98beb1822303c0ec88350f061a746a78cff00e200f425d853305c61bf404380f7086210ec215884b161a363424b89f31a2a053c29b882904f22bd449e8c7716f62584005407b8d56239c2658a0480e327dc0078079106a304460785d113de015416181cf00ee04ac51e803d0a66021c461807b00fa125c038407b93de14cc095828d047e132c35683b5096a12cc2d4874480e3000c0ed85e50b52203202ac5d113de04ac001879c805317444f78077000601e41468055118600f425d802900f6021c03880c4810f17444f7853312be303c0e785b505c6270c53289f2805314cc01e812b12be303c041807d039e16d417180290c16270a03dc59903b501564fb8079105e01542e889ef0de61b6c1a8808708ba0ba4299812103a201ac03b85d113de0a3425d86fd0a6600f467f89f700f220bc048805503b6000c37986db06a2021c301808b0b3222ac1f0845d05d237746a7812b1b9a257c4f98d1506f2028c03d8071110901ee0e7832f00f6125c19f827b1052195c49e85ef0bca16ac4b187cd135631dc069405593ee01e441785d113de04ac001828d1822303c3a987590b52263c4c9803d0a6601541ab89f3117620a403d81cf0f4a221202ac9ef02560a3411f805506361b72043c5d113de000c0d381da80ef27dc00186f30db601e42e889ef051a304460787530eb2257c51e88dd03b6024c41488350f6627cc01e809506a21d444da8355013210d403b8883010e0efc0c58340813327dc4cb85d113de117417488130e9e0dc42998582812b024c04880951a2a27dc67f8839000630dc162807911ea044c412883511ba265c413865d18ee08dc4be80e70f66171c4f989d71b1a20a40ed86f30db6123c2e889ef051a2fac6088c0f0ea61d644af8099013602842e889ef0006076c4c340a1839e0b0c19782ed03520ba407b85831046240c42f84c90302186c02b82b30205) (q (ReplayFast.packedGroup 6 0x2ff4536804b19fe184c51188d7073627ac4ca8b690311017603d8612807701740ed803a80bb0a3c4f5403b807627ca028c677000100ee02e8141111a2bfc41489eb00f2025c4f7803d0a6603fc02f805d00f227ac04b89ef00a210ac33b803a80bf27b408a88250002055c052865d06161a6c2d4809f089e1634097809103cd014603c805d012e27ac4f7803d0a6605044468aff1052261c1a0808d05ba01f4028405d80be02cc446808712c227ac05a8945030620a429a8acd00f227ac06089ef02c61d9c095815d00aa04f40c889f30682160c0b8834b143213c40a7843b00ba2c3447b405f81662234043896113d6017c05a8411105227cc4f6809f10b60abc001814f01d6115424f8aa5134a03c405d85c30b4602fc2a4405f81662234043896113d6017c05a8411105202b202fc9eb19fe00d46e680b3000630dc63b888d010e258403c8bfd058a044c11b86bb011e0acc40287ed14fe02d44a2841100be20a44a985b713e634542c38379029e25f404d8d4f14d2193406d850f130a0d5405b8003186e2ff41628113046e33fc68a897d14d227cc0058c4d00f227ac1e780eb1b1a2de42408b690eda05240fd82cd0162032c1cd80cf095d02de141807913d62a944d2849b0b52022c34c81b30c0616f40d640ad855a04d40b189f3029e0cbc0f38039151a1aa42a18555037210c421d8686811f27ac0478961016631dc6e6805f057201e4576848f016a20a4446841119fe00d40018087186e2ff41628113046e1aec0b189f31a2a02b40938379079e25f404d818f080e2a946a785a914d222ac2f2864d1aca171c36c890b060e2de41ee807b0c26288c6b68a750b1e237c00e846e811f25840598c771b9a017c15c807915da123c44685b7128a254c05a8829082233fc4f580350006021c61b8bfd058a044c11b86bb001631346c680db011e143c4f98d15130a0de40a7897d017a000c0438c3717fa0b14089823719fe34544be89f31b1a002c626896100f227ac0d3870b1a9e1cec53481430c9a120405b8b7907ba1b1403d8613144609f42fd84af01622da43b640bd97d2099c58c86c500f6184c1c486690902026c6a78a2304fa17ec2578b11016102de15780eb1305017e67f89eb006a000c0438c3717fa0b1408982370d76002c626807913de2fac02f81a704ce36346a7878f0d8a01ec4f98d15048200c41bc86130cd2288c240827d0bf612bc58880b080bf27bc18d805e81370224173816d1349021e4f5828f0166026c06f8087026e02d2057c1bb03620a0a054c32f04b2268204dc079001e223428f4087824e01e2040c4511242146a03dcc4d058101e64f589f5086a0b9c3294069904a01a409b407793e6126c12e8af880df10cc465882c809f039406b804e80d305dc0ad8184809f20cc000404b87b6002c51440458fc22502014c5350a0a2ab417781fe803f048c258400592822954540834c800327ac147804f0052007c00289eb000227cc0a083cf0936011406d804b000201a40ee81df03fa23245644069946e27cc000800513d6050400f83cf09360c542cc878500fa079c26581390b8a136c356848709062182025caa50096020c0f384cb02721754355856504de171c17c84d4809f013c0a0800113e627ac00f83cf051e076c552404f800a27ac4138825014a00044568829003e27cc4f185c50d5621c40b1818e809727ac55281df0936026c4648ac8808b27d404080890b4a068c04d8ac88053007c01489eb000203640a0842b008a013c4f9800113d6007c022804a809f27bc377811b12a219cc41288ad0cba16a444c80fb009e03e4100821a809f27d40ee87b1066213ba025c03d062a0f3c1e1808713ea07a44eb4045851e27aa00fc02913d6000437c810f0b8a27cc0a784cd0856296c1b880ad0f561aac00f813f0c6d00a600089f313d610ac2f880a909b100164f5800112ea025c4f7831b00bd00064f9800113d600144ba4015861e045a002c03b13de1bbc06d800501b2047c44c80d0800b27cc1bc803b13de025c4f58d15014633fc0018c3717d2099c132804516321bb42e88bfd1b1a00145b48b110096005403780db1a2a00ec4f78003186e011467f89f313d6028c1bc80050052363404b8069001e178c2d480430d5617543778163065e171408187dd0c7e1a3417c807b0bda280c1f1895d08de253c03b86d100ae20a4265804f075d01be4f68b7b01ea1182034cbe904ce09944f78b190dda313407386c505fe005434183da805327bc04b8be904ce099458c86ed1b1a0ea462680e70d8a1a0c01440059b9a27cc1bc89eb1a2a028c67f803b13de025c06d8003186e2fa41338265008a2c6437685d117fa3634588837b009625f400283a901de31344658b6901ce28a44f68b7b07b603d430984fd071219a41cd848107e201e2002ccff1a2a00ec4f78003008a17445f48267163230dc13286ed17fa2c44025897d06f6164c4f9809713d636341478071001e04ec4f7809701b616fc2ea804301ca035c3f789eb0dde076c0b1800513d600e407589ed031a01a408e4005814e2a943e1806f000a2c5409684fb1282210c41381870e1e07ac39b81a10bed01e6283808480ef06d4369894080e337344f9837913d634540518cff186e31340738a2907b6184c1c48669090202142fd8a511446353c04485a505ce10d40ed816300ea) (ReplayFast.packedGroup 6 0x154401d8829104e209400e8dcd0a7e058c1bc80a319fe000c0ed80230856014c1e780a7001a27cc09f84650b8a136a006c02b001a004401987ab003e01441b9825d146e04e40ac847b02160332011cc77000630dc5fe82c5022608dc4be803b1bba36340bc8022805f27ac2e281630006076c2158053079e133446480a7003e167c01687ab1076051a016c1db00a20dcc58684a2805727ac26686608047017402f401d93d60a3c05984fb005a03640c1850102421d9c02a80970b05005e4f58001000e0a3c286851104fd00264f58003011220a40ed828f13e610d42d2891f161e0b9c3de87a90b062694249857a800f00044f98007001200ec00b89eb000e27cc004800303b62a542d480950cad005e4f58003074a04d44f689f3008600240ed8a950b3e168c2d482431052013c04a85e50b8e24ec499801d08de050c2b98ad50f1a2a7c19e40158032008a004c5c505f20442003c9eb001200546a789f50002058c6e68d1513e620a400180e7186e002c63b838b005e27ac4f98163065e27ac00081db051e07dc4f5882910be058c4f980070056005c0f3400793d6058c4f9801513ea01c400389eb105227cc0b18073002e079a003c9eb000228bc15682b31052217c02b89f3074a27b4003804106da111441180a10cea258441281aa805f33fc051832f00d627ac4f981631a2a028c67f838b000630dc63b801b01d60f3c54680fd16f236345fe804d00760b143768ddd046e0f844be8b69005e017a035c88903ce101c1768977029e01ac3c489030a6214b42998d8d16f204145f48b69046208442b5816b0dc2099437682ff14e6112c3828613011a00dc02f84810bf637742578a17016101ae2d982468087179c1588536808327ac00089f305e6001c0ed828f03ee0acc02081f3104e209449981aa80830acc4f980070b9a07343e0860102860ef200ac9eb0006076c1478b0f0b4a058c4f98829086a0b9c3de87a905c900264f5800303b6002458789eb001202244f98829002900264f5800903b60a3c0018041003200844d24041801227cc414801593d6076c147800302c6010419784f2801327ac4fa88f5189a1ecc06c85c51a9e27cc68a80a319fe20a40008003186e002c63b808b010601f40358bfd058a044c11b80430102024401d8ddd05f204441978903010e2de421580bf09862da40268d8d171a21e43b686c5016200242fd8014812327ac4fa88990002000c0ed828f0a4a026c54a85a30b3e129c2908583012207da04dc9eb0a4a020c04589f500e20cbc4ee84a880d727ac4f9800303b60ab4546813509da01ac197844d087e0b8c0a785b902e214c42508a8480d7076c15689fe805b003c016403993d6000c0ed828f0d52021c01c806a812f27ac1b9837106ea0ddc00181db051e058c552832f0b52168c2cf85e5161a171c251408793d6076c147800302c61eac35486ad00722c5455287bf0b521722042c9eb0006076c1478599134a1e2c01c8377021a1aa2023cdcd0109007e4f5801f13d604a4023847f0d5a09643d5401f865e1eac0e686ad003d017e03c8389010e288c240803700bd01864f58003051e0c6c215803d00a60c540e682610d5100964f5800313de0494147831b024208fc01e8533039a1b740c8807d0049017e2fd858e80b30e9c16c405393d6168c298805880a327ac001828f0151013e4f5828f02d101064f5828f000612942508216805b03a438a400193e6000400389eb13e6017c001800100a60184028804f13da221c020832f0059018618b8000808300042a2845f00be149c001804101b6026c09c84e705ea137c2e385571312248a016c9eb00021494016858280bf27bc020809713e60004003404192ea27aa016c02d066a000418b804080a727ac041898700be07a40c0402d93d627cc01d802d05ce0b8c16e809f00a627ac01d83a505ce025c4fa405393de014c01e829d0d660184311409f93d600ec1d289f501b60a6404d89ef13d627d401d80970749026e4f584ef09a201f40b281cc805b27ac0bd802c812b239c4fb409186e62c32047c55313d501fe4f98d15008501c646181d4808733fc1b0400992fa30dc12582cb001101063ab89f2806f09f437b89f4804f009c4f7402f8292184a011c45f0b8a010200bc525029d000603c804f0002036c33b89eb13da008c3e6808f00fa17ac2e38017116200ec04889f3005e09bc37c84cb0f7e24f423286e30265005e03c804f015600045b480db008619dc4f589ed0136008c3e6808f0256288455f85a90bd6171c01d809113e614cc17c809f089e00dc03c859301ce005c61b8c4d16f627ac4f680f500fe1b1417f8d8d046a2ff43448ab707b633fc12087e9039e01c201bc3e7105a046424d817c8047026c6e6809100f227ac5f48141186e33fc01a80a5071600ec0008051004627b45bd8b69189a03d401b81750ade039c35d83db048202546c689f31a2a0cbc30980870712120404285fb04fa288c2278d4f105a0b9204ac9ef13d6000402889ed009e02943778091085622c404a893f03ce018c4f940a5828227ac03c8001009e036c3e689e303b62a5204dc07900021f344eb409180a227b44f580ed051e2212047c079009e036c44d807913d6013c06d89e300bd0236018851a810f0e24334405f82560a74475880c8097363403c8d1501ce01346268c370d8a))) (q (ReplayFast.packedGroup 5 0xa3c3e982830f6a27b415884210846232c4f985c50f760be4116822904ae14fc0174005800a003e006800713d610ac00a811f0b5a005a002c5ad13d6003c000800d001227d406d800703b60a3c0028413083a18343cf89ed16f219c433a8b6915b614644f98535029e0042002c9eb001e000400c842116160ac40024019801e27ac21584250bd200164f58001001a0054029842b114a058c00489f501b6001c00f85a9146e00144f5828f0032006c098805b017100162658023000a13ec00e89eb02c6076c14782ad015e18641b3819f14f900760bc89eb17fa2da400680150856058c00489f501b6001c0ed84cb000a13ec4f986a1003a00841218139002219c433a8b7915b605fc2e4880e804727ac00181db051e0ba417187871349007e4f581630006076c1478a950132007c4f5800303b62a541478a5b05c620242dd401f800a13ec0a286a0802f27ac0b1828f13de00940958533007a0312007c007001227d406d88bd086e27cc4f58001001a00545b48cff006a014c0b18dcd03b6054c00489f501b6353c0038003186e002c63b83cf062a003c5fe817900761bb411b82c909961aec0118b7913ca1f4c210897305aa188c2c98065003e2fa42d48b11049600c40468705006e0c1c023809307360b3400b8656804727ac18a83cf02c60034003800f099600440a7804509f600a200ec9eb19fe00d40008c77000630dc0a986ed046e1aec006803b1b9a00246a789f5001627b404789e50fa6092c210803105aa02040328be9097e088401b8307008e0e6c04940178d5617140aa401593d60a3c059401193d633fc01a800118ee000c61b81db02a6013437682370d760b2418a83cf00a6058c0048d4f13ea0a3c0c78aa5025204e42d4859f14fa01fc0408011007a072c2a4401193d6003401d8bfd1b9a00244fa80db1a9e00040018c37001631dc5f4802714da1c1401b8307008e024c1cd82cd065a195c08286ab0191003e4f58001055a18640b781db0c1a10841488315079e058c00680070aa2051c16a84cb0f9201f40428029029d00364f58001074a00244fa80db000e27b42d5816313e600540ea400993d60a3c04480e100ea00241d189f280130bdc3d781cc800f001c06d8078800f27ac0b1801713e6209441380091a9e27d400388290006076c2a8854f07c22ff401d801d001a01a4079813700da1aac0f985a90baa003c2158053079e063c0538059003d003e4f58dcd1bba00040018c37058a27cc1bc8d15014633fc0058c771b1a15a4376823712fa017c309824b011e27ac00781db051e1cfc0458b11137e2fa2006c9eb000200246a7801713e63454003854f07c2) (q (ReplayFast.packedGroup 4 0x146c689f5000e036c00888f51b9a017c309824b0c1e16ac5888be90a6600f403282dd031500464f589f513e634540518d4f18ee000c61b8bfd058a1bb411b807f010233fc4be828f016600ec1f08d8d00f600443e989eb055e27d44f98d150146353c1bc8cff07c237740ed861300be373444c80d9023e29542e489ef09f60be411280eb02a20c4c2448066802327ac68a8cff18ee000c61b8bfd058a044c11b897d00fe27cc1bc80a3007637746c68b79009a01ec3828613006e017c2fd8dcd061e045c08f8beb0095003e006803b04aa27ca002c9eb03b60a3c00886fd001a00ec0078163000a228400489f501b6001c00189f30032006c4f58019000a003401d800103b60a3c00a8281084227cc00b8163002601bc2e287be803327ac0048005001a00ec008800103b60a3c00a8281083217a42ef8423003227bc4f986fd13ea036c00386ab14de141434989eb13e6058c219800303b60a3c1e7814f00ee1a8401c8aa5025204e40ac814d0b52167c32b85c90059006e27d87cf1282018c1e78155154a12f42d48022803327cc0ed812b03de059c030401793d6076c03e809d0bf900564f580110dfa003401d800f02c600142198007055e0ac44f688cb13e6043c2e282f902aa1e44540803f005d00464f5800d0076003c002800103b6) (ReplayFast.packedGroup 3 0x27ac006800f00760f840008c77000630dc5fe82c50ad21bb411b8ddd1a2a27cc0028d8d001227d406d8d4f000e076c0058cff01460de44be801111ea373402f86130b8a0be4125801513d6003c5fe8569000231dc0058003186e345467f89f306f20b14376823712fa028c006803b1bba00246a783e1000a36344fa800701b6004447a8dcd00be184c12587d30026023a00ac9ed16f2004c0138619009205742ac8b690562089c12b814b0eda05cc2d18104802727ac0078bfd0ad2000463b800b000630dc68a8cff13e60de416286ed046e25f4051800d007637740048d4f07c2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000800080050000000800010000000000400a00080200008a0000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000800080050000000800010000000000400a00080200008a0000004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000800080050000000800010000000000400a00080200008a0000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 53, 55, 59, 77, 87, 101, 103, 114, 156, 175, 204, 206, 219, 235, 250] 0x4000800080050000000800010000000000400a00080200008a0000004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j14.mp hpred)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j10.mp hpred)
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
    exact (j13.mp hpred)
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
    exact (j9.mp hpred)
