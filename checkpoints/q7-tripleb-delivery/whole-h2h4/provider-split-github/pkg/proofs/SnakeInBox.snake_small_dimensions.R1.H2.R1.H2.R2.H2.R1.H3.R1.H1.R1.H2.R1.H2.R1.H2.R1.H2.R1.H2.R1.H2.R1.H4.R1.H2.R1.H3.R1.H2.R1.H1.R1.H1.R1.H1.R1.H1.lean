import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1f22e45a839)) (.fork (leaf 0x1ca1b432863) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1b22844c889) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1b635469893)) (.fork (leaf 0x1ee1dc39867) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xa21342580d) (leaf 0xde19c27847)) (.fork (leaf 0x1762bc558a3) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ca324628c3)) (.fork (leaf 0xfa1b43584d) (leaf 0xf15db256))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x5)) (.fork (leaf 0x14227c4e899) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x13a844))) (.fork (.fork (leaf 0x104159) (leaf 0xba56d236)) (leaf 0x1e22c456891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x2023c4778d1)) (.fork (leaf 0x1422744a81d) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021fc3785f) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x17e2dc578a7)) (leaf 0x15e2ac5382f)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1de344678cb)) (.fork (leaf 0x1021c437831) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ca38c62865)) (.fork (leaf 0x1a62cc49883) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xca58d240)) (leaf 0x1722dc53897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 7 4 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f62ec5583b)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1b627c4d88b) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1da2b45282d) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b232462889)) (.fork (leaf 0xfe1bc35867) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x2402803004003004)) (.fork (leaf 0x14e29451883) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1be35c4f85f)) (.fork (leaf 0x12223c46889) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xc357f23c)) (leaf 0x17a2e45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1d21a433829) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1141f7)) (.fork (leaf 0x14227c4d897) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1b23544c859)) (.fork (leaf 0x1922a444809) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xb255d2b8)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf21d439855) (leaf 0x131832))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x7e0dc17827)) (.fork (leaf 0x1722a452889) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1e23a472869)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xd1d9c336)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 5 4 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 9 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17e2ec5583b)) (.fork (leaf 0xea19422825) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1762744d893) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b235462895)) (.fork (leaf 0x1021e434839) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xf61cc2d853)) (.fork (leaf 0x1622b45288d) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ae33c648c7)) (.fork (leaf 0xda1942682d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x5b036)) (.fork (leaf 0x1822844f891) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x15e27c4788b) (leaf 0x13b846))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xbf57723a)) (leaf 0x1762d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xd219c32849) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ba2744681d) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b235c64859)) (.fork (leaf 0x14624c41803) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1de3ac678cb)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x19e31c4784f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xd212423809) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x16e2bc53827) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1aa2744c895) (leaf 0x13666527e))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xce595242)) (leaf 0x1ee2dc598a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 8 5 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1822f45a89d)) (.fork (leaf 0xee1a433827) (leaf 0x12789e))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1422744d81d) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ee35c698c7)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1be35c4f897)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1d636c678cb)) (.fork (leaf 0xde19c2782f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xca13424845) (leaf 0x12222408809)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1d6394718a3)) (.fork (leaf 0x1a228448889) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xc6d8623e)) (leaf 0x3d05e0b816a2c852034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x18e31461883)) (.fork (leaf 0x1d61ac3184b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1be27c4781f) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1f636c6985b)) (.fork (leaf 0x15626c45883) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xb6565234)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1e234467891)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x132834))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x15e2b45588b) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1f63bc768eb)) (.fork (leaf 0x13225c4a889) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xe619431843) (leaf 0xd5da4246)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 6 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1f62f45d83b)) (.fork (leaf 0x1ca1d434865) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f63ac7186b)) (.fork (leaf 0x13e2744d88b) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1021e43b875) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xe21b42682d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x4f01e)) (.fork (leaf 0x14227c4e821) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fa3746a89d)) (.fork (leaf 0x19e2444788b) (leaf 0x125643484))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xbd5732e4)) (leaf 0x16e2d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1822fc5b89f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ba2f45089d) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1b235c6a859)) (.fork (leaf 0x20220430841) (leaf 0x1368bc))) (.fork (.fork (leaf 0x104151) (leaf 0x1f63ac5d8ab)) (leaf 0x15e29c4782f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x19e32c6384f)) (.fork (leaf 0xf61d439853) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x101147) (leaf 0x7e0dc0f817)) (.fork (leaf 0x10f1a5) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ea3b472865)) (.fork (leaf 0x16a2744a893) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x121812)) (leaf 0x1ee2e45b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xee1bc34867) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1be3646b897)) (.fork (leaf 0x1f61ec3985b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x17a2d44e895)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1d236464889)) (.fork (leaf 0xfe1bc3584f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x11620c05803)) (.fork (leaf 0x1c629c51883) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x2023846c8a1)) (.fork (leaf 0x14224446889) (leaf 0x12d653278))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xc4d82302)) (leaf 0x3d05e0b816a2904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x2023045c8b1)) (.fork (leaf 0x1d61bc35863) (leaf 0x12a824))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x13e25c4781f) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x19623445883) (leaf 0x11de34270))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xb4561234)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1e2344678c9)) (.fork (leaf 0x1ea1d439865) (leaf 0x105e04406))) (.fork (.fork (leaf 0xd613425843) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1d22e454889) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1d239464869)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xce19431823) (leaf 0x123896)) (leaf 0x1822e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 5 7 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10aa13) (leaf 0x1f62ec5989b)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfa1ec3983b) (leaf 0x10e615266))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x2023c440871)) (.fork (leaf 0x1622b44682d) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1a232463889)) (.fork (leaf 0xe21bc35867) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x72064)) (.fork (leaf 0x1422744c821) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19e27c4780f) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xc157b2f4)) (leaf 0x1762dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1d21c434867) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1c23646a899)) (.fork (leaf 0x15224444809) (leaf 0x1378be))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1da3ac728e3)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1422741081d)) (.fork (leaf 0x1622a453889) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x122894)) (leaf 0x16e29c4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 4 (by decide)),(up h 93 [89, 77, 125] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17a2d45683d)) (.fork (leaf 0xde19c31827) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1021f42e83d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x17e2ec4f89b)) (leaf 0x1de2fc588af)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1d636c658c3)) (.fork (leaf 0x10116f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xba1340e80d)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d2394718c5)) (.fork (leaf 0x13625c49883) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xc8589310)) (leaf 0x17e2e45b8a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1a632c61883)) (.fork (leaf 0xe21b435865) (leaf 0x12b826))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023f46e8bd)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f636c4d85b)) (.fork (leaf 0x15a2444688b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xb8569236)) (leaf 0x1e22c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ae354698c3)) (.fork (leaf 0xf21dc39837) (leaf 0x10960b414))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x20230440841)) (.fork (leaf 0x1d62b4558a3) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1422644a889) (leaf 0x141852))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x124898)) (leaf 0x1822e45a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 6 7 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f62f45d89b)) (.fork (leaf 0xea1a432845) (leaf 0x12581a))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1de3ac5586b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1b635c69893)) (.fork (leaf 0xfe1dc33837) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xda1742680d) (leaf 0xda1ac2684b)) (.fork (leaf 0x1762bc5588b) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ca354648c5)) (.fork (leaf 0x1da1b43584d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x7)) (.fork (leaf 0x1822844f89d) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1fa3746d89d)) (.fork (leaf 0x11218d) (leaf 0x124e42274))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xbc5712e0)) (leaf 0x1e22c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1822fc5d89f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x128820))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x115623444))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1da3ac568ab)) (leaf 0x17e2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1de3446788f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0xba1540e815)) (.fork (leaf 0x1ca2d452825) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1da3a4728a5)) (.fork (leaf 0x13a2644a893) (leaf 0x133e604be))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xcb58f240)) (leaf 0x1722dc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 93 [94, 77, 125] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 7 6 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xde1a433863) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e23b4758e5)) (.fork (leaf 0x17627c4d81b) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf61cc3583b) (leaf 0x110619430))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b234464889)) (.fork (leaf 0xde1ac3382f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15629c51883) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x2023846e8d1)) (.fork (leaf 0x16224447889) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xc3d802fe)) (leaf 0x1722d452895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x2023045e8b1)) (.fork (leaf 0x1d61bc3686b) (leaf 0xeadce252))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ba36c6585b)) (.fork (leaf 0x13623445883) (leaf 0x138840))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb355f2bc)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfa1d439855) (leaf 0x105603262))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xee19c1b827)) (.fork (leaf 0x1722c454889) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f23a4728a9)) (.fork (leaf 0x16e27c4b893) (leaf 0x1408d0))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xd2d9e33a)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 5 5 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 9 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x1ca1d432825) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1d632c5586b)) (.fork (leaf 0x1762744d88b) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ea3646a895)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10de14266))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xea1cc32863)) (.fork (leaf 0x17a2c45688d) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ae33c63847)) (.fork (leaf 0xfa1b42682d) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x6a054)) (.fork (leaf 0x1822844e899) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x19e2bc4788b) (leaf 0x128649276))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xc05792f0)) (leaf 0x16a2cc51833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1d21a433865) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ea3545a875)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f23646b859)) (.fork (leaf 0x18628c41803) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1b235c6a8d3)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1be33c4784f)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xd212422809) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1101a7) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1aa2d44e895) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x10915f) (leaf 0xcf597242)) (leaf 0x17e2dc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [90, 81, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(inc h 8 7 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17a2d45689d)) (.fork (leaf 0xee1bc33863) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1e23bc678af)) (.fork (leaf 0x13a26c4a81d) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x104a07) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x14227c4e89b)) (.fork (leaf 0x1622bc5388f) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1d633c6588b)) (.fork (leaf 0xfe1bc2782f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xca15426845) (leaf 0x15222414809)) (.fork (leaf 0x16a2b4528a3) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x10d1e3)) (.fork (leaf 0x340580a012223846010) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xc758730c)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1c631461883)) (.fork (leaf 0x1d61ac2582b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x110a1f)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f636c6585b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1398c2))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x11b806)) (leaf 0x1e22c457831)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1a233c48851)) (.fork (leaf 0x10c175) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xf61cc1d833)) (.fork (leaf 0x15e2b45582b) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1722644b889) (leaf 0x13be70280))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xd65a5348)) (leaf 0x1722dc4c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(bitC h 48 1 0 (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 6 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x17e2ec5983b)) (.fork (leaf 0xea1b432825) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1d638c5586b)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1021e43a869) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xba16c2a853)) (.fork (leaf 0x1d62ec558a3) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x19e324638c3)) (.fork (leaf 0xfa1b43284d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x5702e)) (.fork (leaf 0x1c22844f899) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x19e27c4888f) (leaf 0x126645274))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x11d80a)) (leaf 0x16e2d459833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xe21a433865) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1c23646b899)) (.fork (leaf 0x14622c41803) (leaf 0x11762726c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ea3946a8c5)) (leaf 0x17e2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x19e32c4784f)) (.fork (leaf 0xee1cc29833) (leaf 0x1308b0))) (.fork (.fork (leaf 0xa212423809) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1da39462865)) (.fork (leaf 0x1aa2d44a893) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xcd593242)) (leaf 0x1ee2fc5b8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 8 3 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x17a2ec5689d)) (.fork (leaf 0xde1a433827) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x102139) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1422744d895) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b235c63897)) (.fork (leaf 0x1f61ec3585b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1ea3545a895)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b633c658c3)) (.fork (leaf 0xfe1bc3384f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x14620c11803)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1a224446889) (leaf 0x13d84a))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x11f88e)) (leaf 0x3d05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x202304588a1)) (.fork (leaf 0x1d61bc3584b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x10213d) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f637c6d85b)) (.fork (leaf 0x15623c45883) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb5563234)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1c234467891)) (.fork (leaf 0xfa1d432855) (leaf 0x106e06262))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1622b41882d)) (.fork (leaf 0x15e2b4558a3) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xd619431843) (leaf 0xd4da2246)) (leaf 0x1722dc5a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1f62ec5983b)) (.fork (leaf 0x390360680ca18822024) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1b627c4d893) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfe1ec3985b) (leaf 0x134838))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x2023f44087d)) (.fork (leaf 0x1da2b45288d) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1d232463889)) (.fork (leaf 0xe21bc3384f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2102202402803004)) (.fork (leaf 0x1c22844e891) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1be35c6785f)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x11e88c)) (leaf 0x1111b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1d21e434867) (leaf 0x1298a2))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3ec3f87c0f71e43985b076)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1b235464859)) (.fork (leaf 0x15226444809) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xb155b2b4)) (leaf 0x3b85f0b015e2a85308e)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x103e00260))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xda19416825)) (.fork (leaf 0x1d22a453889) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1ae2644b893) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xd159b244)) (leaf 0x3d85f0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 5 1 (by decide))⟩,(bitC h 24 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 123 [124, 121, 127, 115, 91, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 0 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 9 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x17a2d44e83d)) (.fork (leaf 0xee1bc33827) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1de33c5786f)) (.fork (leaf 0x1422744a88d) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1021fc3b86f) (leaf 0x114621440))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1da394568a5)) (leaf 0x1de2c45788f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1a233c658c7)) (.fork (leaf 0x1021c437869) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x103145) (leaf 0xda1341680d)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea39471865)) (.fork (leaf 0x16626c49883) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x120890)) (leaf 0x1ee2fc5c8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xfa1b435865) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c23746d8d5)) (.fork (leaf 0x15a2744888d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xb956b236)) (leaf 0x1822c456891)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1ae35469853)) (.fork (leaf 0xfe1dc39837) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xda19426845)) (.fork (leaf 0x1d62ec568ab) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1b22644a889) (leaf 0x13d673282))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xd85a9248)) (leaf 0x1f22e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17a2ec5583b)) (.fork (leaf 0xea1b434865) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f63bc758ab)) (.fork (leaf 0x1b22e44c889) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1b635c698c3)) (.fork (leaf 0x1ee1dc39837) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xba16c2684b)) (.fork (leaf 0x1d62bc558a3) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1ca354628c3)) (.fork (leaf 0xda1ac2682d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x85)) (.fork (leaf 0x14227c4e891) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x10f18d) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xbbd702de)) (leaf 0x1622b448831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1822fc5d8af)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x2023c4688b1)) (.fork (leaf 0x17a2844e88d) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021fc3783f) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1622bc568ab)) (leaf 0x15e2ac4782f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1a233c6588f)) (.fork (leaf 0x1021c436869) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xde13c1780f)) (.fork (leaf 0x16a2b452825) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1da3a4728c5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xcad8e240)) (leaf 0x1ee2e45b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 7 5 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf61cc3585b) (leaf 0x110619268))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1da2f45682d) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d232462889)) (.fork (leaf 0xde1ac3384f) (leaf 0x12e82c))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x640a813024043084)) (.fork (leaf 0x1c629451883) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1be33c4f85f)) (.fork (leaf 0x14224447889) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xc357f2fc)) (leaf 0x1ea2f45c8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xf21a432849) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x2023e47b8d9)) (.fork (leaf 0x17e2844f81f) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ba36c6985b)) (.fork (leaf 0x11e23445883) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xb2d5e2ba)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfa1d439865) (leaf 0x1318b2))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xde19c17827)) (.fork (leaf 0x1d22a452889) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x140850))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xd259d338)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 5 4 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 9 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1ca1d432845) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1b62744d893) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b235462855)) (.fork (leaf 0x1021e42c839) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x20238440861)) (.fork (leaf 0x1622b45282d) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1da1b43284d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x6604c)) (.fork (leaf 0x1c22844f891) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x19e27c4788b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xbfd782ee)) (leaf 0x1762d459833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17e2ec5789f)) (.fork (leaf 0xd219c32829) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ea3945a875)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23646b899)) (.fork (leaf 0x18624c41803) (leaf 0x11862926c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1f63ac6d8cb)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1de37c6788f)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xa212422809) (leaf 0xbe16c0f81b)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1aa2d44c895) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xced96242)) (leaf 0x1ee2fc5b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 8 6 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1822f45689d)) (.fork (leaf 0xd219c23827) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ba2744d895) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ae34c63897)) (.fork (leaf 0x102a03) (leaf 0x1358ba))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1622bc5588f) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1b633c6588b)) (.fork (leaf 0x1de1bc3382f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1322240c809)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x3c43c8730e41c630851062)) (.fork (leaf 0x1a22c448889) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xc758723e)) (leaf 0x2f05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1a631461883)) (.fork (leaf 0x1d61ac3182b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x10ea1b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b634c4d85b)) (.fork (leaf 0x19626c45883) (leaf 0x139842))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xb6d66234)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1e234467851)) (.fork (leaf 0x102175) (leaf 0x1328b4))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xee1cc1b833)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1de3b47586b)) (.fork (leaf 0x1422644b889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xe619431823) (leaf 0xd5da4346)) (leaf 0x1722dc54839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(low h 113 [114, 115, 121, 97, 81, 49] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 6 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0x1ca1a432845) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d638c6586b)) (.fork (leaf 0x17627c4e89b) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1021e43b869) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1a233c2884f)) (.fork (leaf 0x1d62bc5582b) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x10e1c5)) (.fork (leaf 0x1da1c43684d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x5602c)) (.fork (leaf 0x1822844f899) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ba3544e85d)) (.fork (leaf 0x15e27c4888f) (leaf 0x125e44274))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xbdd742e6)) (leaf 0x16e2d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1822fc5789f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x17a2844e81d) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1c23646b8c9)) (.fork (leaf 0x12622c41803) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1722dc5a8b3)) (leaf 0x1de2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1be33c6588f)) (.fork (leaf 0xea1cc29833) (leaf 0x130830))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x13e25c0f817)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1da394628a5)) (.fork (leaf 0x1aa2744a893) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x121892)) (leaf 0x17e2dc59897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xde1a433847) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xf61ac2d83b) (leaf 0x11161b268))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1ba3544e895)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xde1ac2782f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xca13422843) (leaf 0x12620c09803)) (.fork (leaf 0x1662ac51883) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x202384688a1)) (.fork (leaf 0x16224446889) (leaf 0x12de54278))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x11f80e)) (leaf 0x3d05e0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x2023045c8a1)) (.fork (leaf 0x1d61ec3786b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1fe3ec758db)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1be36c6985b)) (.fork (leaf 0x13623c45883) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb4d62234)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1a233c64851)) (.fork (leaf 0x1ea1d439855) (leaf 0x106605262))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d239454869)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xd45a1246)) (leaf 0x1722dc5a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1762cc4d83b)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12681c))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x17627c4d893) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfa1ec3585b) (leaf 0x10e615428))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x2023e440879)) (.fork (leaf 0x1da2c45682d) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1b232463889)) (.fork (leaf 0xe21bc3582f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x79072)) (.fork (leaf 0x1822844e891) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1be35c6789f)) (.fork (leaf 0x19e2bc4780f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x11e80c)) (leaf 0x3643c85d0b616628849032))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xf21a433849) (leaf 0x129822))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f23646a8c9)) (.fork (leaf 0x19224444809) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xb0d5a2b2)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xd216424809) (leaf 0x14227c1081f)) (.fork (leaf 0x1722a453889) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16e2644b893) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xd0d9a244)) (leaf 0x1ee2dc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 0 2 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 9 3 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xee1bc33847) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1de3ac678af)) (.fork (leaf 0x17a2744d81d) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11462126a))) (.fork (.fork (leaf 0xc214426849) (leaf 0x17a2d4568a5)) (leaf 0x17e2c45782f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1d636c6588b)) (.fork (leaf 0x10a16f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x13a2340e80d)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d239471865)) (.fork (leaf 0x16625c49883) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x120810)) (leaf 0x17e2e45b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c634c61883)) (.fork (leaf 0xe21b43584d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x15a2744688b) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xb8d6a236)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1ae35469893)) (.fork (leaf 0xfe1dc39867) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xba15426845)) (.fork (leaf 0x1762b45588b) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f63b47586b)) (.fork (leaf 0x1722644a889) (leaf 0x1418d2))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xd7da8248)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xea1a432825) (leaf 0x12589a))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1f63ac718cb)) (.fork (leaf 0x13e2744d893) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1b635c69853)) (.fork (leaf 0x1ee1dc33837) (leaf 0x133836))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xbe16c2784b)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ca35462845)) (.fork (leaf 0xe21b43284d) (leaf 0x12c828))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x87)) (.fork (leaf 0x1c22844f89d) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1c23746a89d)) (.fork (leaf 0x13e2444788b) (leaf 0x125643274))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xbcd722e2)) (leaf 0x1762dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1822fc5b8af)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1422744681d) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1b235c6a899)) (.fork (leaf 0x2022043c861) (leaf 0x13683c))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x1de3ac578ab)) (leaf 0x1de2bc5388f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x19e32c6388f)) (.fork (leaf 0xee1d439833) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x13a2540e815)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1d2394628a5)) (.fork (leaf 0x16a2644a893) (leaf 0x13466127c))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xcbd9031e)) (leaf 0x1722dc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 7 7 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xd219c31827) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1b627c4d81b) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xf61cc2d83b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1de33c5788f)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d234464889)) (.fork (leaf 0x1de1bc35867) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16629c51883) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x2023846e8a1)) (.fork (leaf 0x1a224447889) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xc4581300)) (leaf 0x1ea2e45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x2023045e8a1)) (.fork (leaf 0x1d61b435863) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1fa3ec758db)) (.fork (leaf 0x17e27c4b88f) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1f63746d85b)) (.fork (leaf 0x15623445883) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x11a804)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1c2344678c9)) (.fork (leaf 0xea1cc32855) (leaf 0x105e04262))) (.fork (.fork (leaf 0xb613425843) (leaf 0x620bc1682b)) (.fork (leaf 0x1d22c454889) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f23a472869)) (.fork (leaf 0x1ae27c4b893) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xce19431843) (leaf 0x123816)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 5 6 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1762cc5583b)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1b62744d88b) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ea3646a855)) (.fork (leaf 0xfa1ec3985b) (leaf 0x10de14426))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xee1cc33863)) (.fork (leaf 0x1da2c45688d) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x19231c62889)) (.fork (leaf 0x1da1b42682d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x6b056)) (.fork (leaf 0x1c22844e899) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1be36c6789f)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xc0d7a2f2)) (leaf 0x1762dc598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xe21a433849) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b235c4c859)) (.fork (leaf 0x13224444809) (leaf 0x13783e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1be36c6b8d3)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1de33c4784f)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xb214424809) (leaf 0xf616c1d81b)) (.fork (leaf 0x15229c52889) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x16a2744a815) (leaf 0x13766727e))) (.fork (.fork (leaf 0x10aa13) (leaf 0x122814)) (leaf 0x1ee2fc5b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 9 0 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xde19c31847) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1ba2744d88d) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1021f43a83d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1622bc5382f) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1d633c6584b)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x12f82e))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x19222424809)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x10f1e3)) (.fork (leaf 0x13625449883) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xc7d8830e)) (leaf 0x1722dc59897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1c631c61883)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x2023f47d8dd)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b632c4d85b)) (.fork (leaf 0x13a2444688b) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xb7d68236)) (leaf 0x1822c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf21dc39867) (leaf 0x10960b264))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1762b4558a3) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1b22644b889) (leaf 0x13be704de))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x124818)) (leaf 0x1822e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(bitC h 48 1 1 (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 6 6 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17e2ec5589b)) (.fork (leaf 0x1ca1d436865) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f63ac658ab)) (.fork (leaf 0x13e2744d81b) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ba3646a895)) (.fork (leaf 0x1021e43a839) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xea1cc2a853)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ae324638c3)) (.fork (leaf 0xfa1b43282d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x10ca17) (leaf 0x5a034)) (.fork (leaf 0x14227c4c821) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1c237c6b89f)) (.fork (leaf 0x19e2bc4888f) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x11d88a)) (leaf 0x1762d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xf21a433865) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x13a2544681d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1c23646b859)) (.fork (leaf 0x18622c41803) (leaf 0x11762744c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1be35c678c7)) (leaf 0x1de2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1de33c6388f)) (.fork (leaf 0xe618c29833) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xb212423809) (leaf 0x13a26c0e81b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ca31452865)) (.fork (leaf 0x16a2744c895) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xcdd94242)) (leaf 0x17e2dc59837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(filled h 25 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 8 4 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1822f45a8ad)) (.fork (leaf 0xee1a433847) (leaf 0x12781e))) (.fork (.fork (leaf 0x10b139) (leaf 0x1da3945686d)) (.fork (leaf 0x17a2844e89b) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ee3646b897)) (.fork (leaf 0x1f61ec3583b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x17e2dc4f897)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d633c658c3)) (.fork (leaf 0xfe1bc3382f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x18620c21803)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1d6394718c3)) (.fork (leaf 0x16228448889) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xc658523e)) (leaf 0x3d05e0b816a2c84a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1d61bc3582b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x17e27c4781f) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b634c6585b)) (.fork (leaf 0x19623c45883) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb5d64234)) (leaf 0x1822c457831)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1c234467851)) (.fork (leaf 0x1ea1d432855) (leaf 0x107607262))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1622bc1882f)) (.fork (leaf 0x1762bc568ab) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1131e9)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xd619431823) (leaf 0xd55a3246)) (leaf 0x1f22e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(bitC h 27 0 5 (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 6 3 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(bitC h 51 1 3 (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1762ac4d83b)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x17627c4d88b) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x2023fc4087f)) (.fork (leaf 0x15a2944682d) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a232462889)) (.fork (leaf 0xe21bc3382f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xa611421803) (leaf 0x610a212422843084)) (.fork (leaf 0x14227448821) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x11018f) (leaf 0x13c848))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xc2d7e23c)) (leaf 0x1ea2e45a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1d21a433849) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x112a23)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1f23646a899)) (.fork (leaf 0x19226444809) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xb1d5c2b6)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xf21d439865) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x15a29416825)) (.fork (leaf 0x1622a452889) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1e23a4728a9)) (.fork (leaf 0x16e27c4c897) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xd1d9c244)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 5 3 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 9 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1fa2f45689d)) (.fork (leaf 0xee19c23827) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x114a27)) (.fork (leaf 0x1ba2844e895) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1021fc3b85f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1ea3945a8a5)) (leaf 0x1622bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1be344678cb)) (.fork (leaf 0x1021c437851) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xce12423843) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1a626c49883) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xc9d8c240)) (leaf 0x17e2e45b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1aa324628c3)) (.fork (leaf 0xda1ac3284d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c23746d89d)) (.fork (leaf 0x15a2744680d) (leaf 0x12363f272))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xb9d6c236)) (leaf 0x1822c456831)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1b6354698c3)) (.fork (leaf 0xee1cc33837) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xa213425845) (leaf 0xea1942a845)) (.fork (leaf 0x1d62b45588b) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1722844c889) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xd8daa248)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 7 3 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5147854289828a3c2213fc9a1152d03f642c8a90818f03f4063427d8cf22c8c33d42119522084454787eb0fcd09d613a8a8a84f718cc31f8678819b033454542799346165c12c427581be0364392426f94b2295c5534241817a0902136c7610eca2a9a135c8e3164e2382134c953154d051678281451e0d096612c8a88819b0334067872484b319cc59a8674849b224c097424b816204ba0f0c1e1151902fe05f80d70265091e0608132818f031c097424391262362120c111026508961128a94847f2a442f78a96847b0b9416f812c84430bc4110423b894a129c3a84239926a042c49d423782761ad437c86ac8467096457a8252845f076c546422d8a4a08340cd824e8457296c54842239286088a114c3b30736089e1ab83590259089610c891f0447251c099422185d204b2041c0830f55087e28087e2822b044c08a8130843b295426c421b91f223ec0974219952a246c088891e842f13ac3d54215869e0d2c096421385d6062a105c35506a604b2104c331066e04c2103cf271e6d05d60ba8d7e840b05d46be420382ea35ea100c1751af107f60ba8d768297052c64941f9829632420f1c14b191d07560a58c8c83a7052c645415f82be32120e8c15f1905073e0af8c80839b057c63f41cb82be31f20b2c16518cd07260b28c64838f059463141c582ca31820e1c16518bd07060058c5682d305a460041b582d22ffa0d8c16917f906be0b48bfa82af055c5ef416182c22f3a0d6c1611799058e0b18bc082a3058c5df414d976205340a88ba2835705345cf41a7950e16720d2ca830b01068e54082ba833f221c54c418b875a0e6a0c2ca8d0eb62c9c3ac41778ebe1aec396405580aa013c029867310b22a320bacd73000235d20b9c1d7151905c6040807a82df2a2c3968b210e5505b65eb8bd902d7175c547416598b604ec62e415f98f231ec0aec15d0da22a420aec15f1519056e6348adf18d5055664a8c97029f062c0cb8a8b0dea2a320a5cc87027e32220a4cc47188a2b6460d400b980a002c0b38169188205245f88c011826002c0b48157188205246218c271852306c6078bff02d62fba0a4cc31185e2f9c5658be8801705b40b781691806059c5fa816517ca05845ea815d0296053c0aa815b0292002c79a8f3316c9002e0058b72829305245c0415b82b62e2a0aac1551731053e0a78ba88297052c5dc415d82ba2f1a0b7cc17180905b60b4816702ae30ac6168c1b180a304c6008bf302d72f7c5eb8ac717b105360a68b8d026e2e3a0a6c14d172105a65fb813d17f1059e0ab816517c5055e0b3816902ae05440a68bb3176a2eb45d08ba3173a2e440458b8e82d3058c5e1416782c22f420b2c16502c605745e2416582c22f4a0b1cbbb00062ef20b0cbc902722f2a0aec14b02ae2eda0a5c14f02962e9a0a7c155029e2e5a0aac15b02aa2e220adc15b02ba3ccc7988b6282bb002c5b8415b82922dfa0abc14b02a22e920a5c14f02962e520a7c155029e2e1a0aac15502ae3cc47978b6082af002c5b7415582922df20a8c14b029a2e4a0a5c14f02962e120a7c14f02a23cbc7968b5e82a3002c5b6414f82922dea0a6c14b170605340a78f2b1e522d6a0a7c00b16d105360a48b768297052c0a68f2d1e562d720a6c00b16d5052e5bc8149950a2dd2005ca8116cd00260048b1f0015051e0048b1d001505160048b1b0015050e0048b19001505060048b130015001e0048af9001500160028ab7000d04fe0028ab5000d04f60028ab3000d000e0028ab1000d00060008aaf000504ee0008aad000504e60008aab000504de0008aa9000504ce5438a83154504c65428a81154104be5418a87153d04b65408a85153904ae53c800a8253290c00541279356002a092c9a90015048e45480068237229c0034119914a001a08bc8a3000d04464508006821f227c003410d913a001a085c89b000d042644c800681ff225c00340fd90f6000a07cc879000503de439800281eb21c400140eb90da002a074c86900150396432800a81c31ba400340df8dce001a06dc6e5000d0366371800681af1b8400340d58dbe001a069c6dd000d034636d8006819f1b6400340cd8dae001a065c6a9000503263528002818f1a8c00140c58d42000a061c603000d03063008006817f17fc00340bd8bfa001a05dc5fb000d02e62fc8006816f17dc00340b58be6001a059c5f1000d02c62df8002815f16f400140ad8b72000a055c5b7000502a62d98006814f16c400340a58b5e001a051c5ad000d02862d58006813f16a4003409d8b4e001a04dc5a5000d02662d18006812f168400340958ae6000a049c56d000502462b58002811b1594001408b8ac6000a044c0070ac20012043c0070abe001203ec0070aba001203cc0070ab6001203bc0070ab2001203ac0070aae0012039c0030aaa0002038c0030aa60002036c0030aa20002035c0030a9e0002034c0030a9a0002033c0030a960002032c5370011018e284800880c3130c004405f87ba002202ec2d70009016e169800480930a44004403582ca0012014c1330001009e0558004804b029c0024023814a0012010c06d0009007e0028025000d00760028021000d006e002801f000d0066002801d000d005e002801b000d005600080170005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xe146d341cf870636d20e6c1cd039e0dd46cb41cf870a36920e6c3831b6505d60ba81cd079e358a0e6c3871ae1071610281c5079e35820e2c3871add06be10181af079e357a0d7c3871ad906b610081ad079e35720d6c3871ad506ae0d581e302c631c40e741ab82aa32720b6c16d03aa07340e28c6e82db055464d4151835e0d7c0b681ad02a206ac1c444878d8a2a3a242c99d152d0c8e1ca82cd025e164c191447f83120e421aaca8b0ec60d5223ec13706450a7609d829c88f326444ce83a080a30134546805114761d4209ac13b031e056409a427b84f62a2213cc279151105de0bb8a8a88e7195c595865c88e30944575825488cf2a3c3d98b2d0f61118e2e9813d0ffa257c302445b9536136c57a84d4816702cc544423984722a5a22bc755151911562688a9a88a7136c54d44518fca2a42227c7e1152111363d78a8e88971eb454744498f662a3a222c7e3152110fe3ef8a90887b1d5c54644398eb22a3221bc72f15150d9e1b38a94886b000443e443393aa2a620a3c1470a7510c609e8604885f248454a442d927a2a5a215c937152d10a649f8a96884f247454a42a580020a92212c91f1529108e09d813486d30da454a436b86d62a521b7c36f15290db61b68a94884304fc375407b827201ea184c3091525107e09b802a83bb07745464307860e2a4a0ecc1d9151906fe0df8a8a837306e4545406f800601ba0ddc1bb151506f60de8a8a883b04ec356429b800e0a6a188c31115250c3e1878a9286170c2c549441b93ae2a6220cc9d91531105e3958a8a882b1c9454544138e5a2a2a208c7271515103e4ed8a98881b051c53d440b92762a5a204c935152d00260048a7e880f1eac547440593a22a62201c4d31535100633c8a8887f304e42e143f78cfa2a221f9c67315110fc633d8a8887df19d454443ed8cee2a220e3c0090a8906c609d87950d5a1b3c548403d807a2a4a0b1c1c70362313c0a48c45188e31443448c31186a307c0b18c04836306c41f681b1180a058c6108c09035e0d7c0b681ad02a20e240d58b9b15762e721f6cc1b183e30140b143eb9c6e0ac471c41b7836e2a2a1f4c8290baa19621f3cccb0ece33321c4c389175d0dfe1bf8efa87cb0dfc77c41b1836230ea0b6c16d17b50d7e1af8bea87c707b43ba8a8c87c30bac1778a3b142d0f7e54785d307b50f763a98a8c87b72a3c3f687ae8673378c19c8de487b334743f88d1e87af2a3c3f586bb0f650f5671b89491c71016e549830900b60c2a1e9c77303fe04cc1e8c00502610f3e6ac82871aad0f2e3ee8a90861b0c34549405980b2166454443c594560cea1dfc52704b5077e0ef8a8c876f0e7c5818398874725144a08aa6872f12ac0bf8476872b1be437f812e850f0a1c548885f15110e461308250871f0984128838d841e0834096438b87920f2c54481c18bd619ca0b3c37712922a520b2c70d0e1e04ba0afc1370ae9056e3848703025d055e54787b3167e1eba0a5c6b90f55002e0ad838b0296057c0b08c7702ca002c6028157181e07040a48c22801707040a48167184e30fc0058c5887170554650415b996a32cc1c58ca302b632921c5c16118e607440fc81c982aa327a0b0c1c9071606c461f816102ce30a21c5cc55036230e46178c3118a6311c56d8c44836305846128c0502c705346054161829a055c608414d83620e2c1c6816102c60e240a6438d82da2f721c5c35f17d90e261c48a89175616645d64389975601645d643879aca001c6b343859b3e00146d04383952636b41778dae84ff09fc5448e6b079e39b213fce6b04fe39b21c0ca9307022a647668a2f1d9d0e065458ecd092e3b3a1bfcef705ea3bd20dacf17028e3c620b4cf1f00123c820b3c157182a05a41af816717e1055e0da837f02da055a1bfc35f17dd0dd654b8d91112a364a1b8c6c10f550d960a981e503bd0d8654681e9008e08ba1afcbe7047e2fa20edcc45188e1a7c34c813283af37746f88df31bc637946eb8b0b1b9d00d654681d7006a076a1aec133027a04c21aac57d0e5d03fe54c810d01fe27421a7c2f509b50d0e46c88e30b1a0cac09988e9154d0cae473832a867f28c45138a1c8677287c5a88a18866f0bd4198c7b1151d0cbe36087b0865723b4099432794562872192c2d706350c8e304857b0ae90c863038609025d0c7e1a18a92863722c445b839a86333ac422c8eb281ab2a3c054813301aa036c3d64317951a1d5406780a902650c5654c89d7169a2762189c91915290c163d48a8e819f2a3415d80cf0ea90c0e1a2833d02610c0654688590d9e0aea17fca19168e288217ac2d515310ba626b8a9a85bb214c33942db935e26c409742d98e522a2a16bc3b315250b565298a8e85a72a2433b82c905a31a0c09942cf87920e7208ac52b073900de08a8131006e039a166c8af116a04ba02cc59b00b22a32165ca95123e2d3449042c9951219dc05a8672858f246c54a42c193a62a6215dc75115190ae614082b582f608ca159c77f0f0a2a9a158c95712a204ca016c02d15250abe49c8a96855b334467342ab964a19f2151c92315290a8649f8b3312790a7e54681e115c608ba14ec6b70d5902ce05980b90cf10a6677081431dc50a5e05980b90cfd0a561ce8b0d07310a4e7038e1c852339dc0a08e7885133c04144428f93362a5a146cb0f09b10a2e3f38a90828b)) (q (ReplayFast.packedGroup 6 0x63c2ce812e8b432a342c7851f147614122cfcd81056e360a2cec1390259166e5158a988adf163404d856f151116661408195049d161654d8549152515a604f809707dd15261d9839b05da0b9c1c645358a6a155c1d98a928a6b2a6c54983b3073e0e6c24282ed05ce0e342b48a8d14762a3c54b84550456160429a85490b0a04ca2c0c581152d161654685388b032244214811911c515d62a182230815150e54b8b330bc6150a2a6c3af07350f8635c812e81072a6c54983b3073e0e6c2ab848505da0b9c1c683e100ea01e42ba848507c22a5c54d82ed05ce0e3422a822b080611c41338261151e2a2c16a8a9914561b0404184070812224c2b9814f072a093c05582810a9915d654685510a3e28ec2c783168ae71044050841281072a6c1c6840305aa2a4411f847104c22a2c54782670bd62a24140824f031e04b403d80830d822a622b8c39514310f861758a9b05da0b9c1c68569151a147c51d83e114362d6454c456995360e342018455152e11c41338261151e14d416a823f0a9215a45458a8f152e08ac2a186bb06621fac5484569952a05c4096818f0ad115be16c8281029e093a2b6ce990ad73aa475c4569849e2a4414085eb1511059e0b381308acf3b5c2598ed88acb12bc148814507ca072414481f88ac7027405383ee8ac3098415c451d952214e4599851c8abf1fb4099455d8fda10c22adc2831549156617c82f30719155e1cf8b070735155667d8d108aa715445a7858f1476237a2a8c58f147623722a7c5cd07f11536544858d07e5152e091842c8a93178c5484535952e115411585348a8f2a5c54485eb081608e412384008a6b2a4429a87ed088915163f685e308891506544899b0a81150e54b8223026622442144541951217ac2cb83f28a7f17241fc453d875e0e7a29dc24f15d2095229cca910d9a1fac228453781c2034c2284535952208e422287eb026514ce54486810bc2100228ec51d152114862f383f88a3f1bcc3858391151514763668210823704cc08d810f080902ee20380bb0661146e47988ef154d145e34085cf0cb11456413850310490ade0cf82b71529144e5188a2514411446549848300760c22287c6bf13d61012286ca370011142e2ef86810cfd1426440888d0869141e5468a350eca115a282c8d911ba042418b45038df61bdc09743ff87fe2a6a280c7071476285a08bc419022e0b0227fc6bf089513f641386fd104913e615482a489eb00bc0be841e89e70ff41fd812c89e307940f4813085ab0b5454c43c58dfa0f12277c0310332107a276c61b07f113ae17d82fd025913a6449843489cf3a4c75344b79d263a8a100ce871cc60802255ce3d1c9d12a67088e26894f37a46ff449d835a374a24dcdbf1ba50e1e6df8dd887070e1c1c144939a4634da248cd231a79123e67b8d0c891b33dc68941d383a6339a0aac1551985122e6548cc2879f055465e4385995232f21bac375095639421bac375095238fa1bac375094e38a21bac375093a384a1bac1fd093638020fec1cd079e37aa0e6c1ad070a37520d6c375035a07340fe8d8886eb0dd46e041ad87a606b42498d4e87a70e242488d3887130e042478d2487030d742468d0e86bb0d742458cf886bb074c1c48ce883a7072c0e98cd2839705540e58cbe82e304e4009820b02e105560e18155195500ae007800d026e013c11e802a868b0d1447588f5067a0d721bfc76d03f60f4a1a4ca750b3d081e29a8348829b053425b416d829a30d40b683811899070e0a681c3040e30da14cc29906fd12be257837e89c73abc75f44df9d5a3afa26eceaf1d79136e7568ebc89b33a3474f44d79d1a3a7226ace5b0409134e71a8e4a89a338cc72544cf9c6a3922266ce331c91132e7038e1e8993377c6fa44c79bc237d2262cddf1bed130e6f08df68983078c6e541759a8605d225fcd4502e912f668d8d30897733bc681400b8016337a25cc00b19b912de61a81c2829b12dc0a68c0c896f302461041699e1e05a20fccf0d02d107467878f1283933c34789416182c2331a0d5c1611989002e0b0800b1991058e0d58cac82c312dc0e481f903a2058c0b08c74896f06ac65844b5835632ba0b4cf1102d10516781814486ff3bc41bf43e59dda0f9214ccecb053112be764829886bf3b1c1af42919d8a0d7a102ce690409080e733820284ff3994148827f1ce10a461488e7c895738ec254ce25094f383c24ecdfd0937379c1e7cdd1070b0dd46de41e39b1e078a0eacd8d03a9073e6c581ce8707361c0e6437583fa0e0c1c28d8506ea36521c2c3851b450e0e1c18db082eb35540ba41c59aa607120d7cd51035d0e1e6a681ac83fb124c0fe83871a960f3c6ad4387870e35a2249cd3509233484247cd0b091b33d4245cce50713333c0e9ccbb0397055465341c3989605b20aac38102aa074c0e58c6d1892070a0aac15519310e066198207981230720a8cb9d02a106d65cd815082d3081c0b481b51e3905a60b48f24840f081c1c081b51e350e060b48f2285330a6476f83811da90a6614c8ee886bf0d7c76e83811da50d7e14c8ee6840b081413f8e74840b0a447404203840609fc7394203852239fa100c20104fe39ba100c2911cf5078e0f1820106ea3672100c3851b55078e1c18db883ab07540f183751b35078e1c28da883ab0e0c6db41cf839e07541ba8d9883ab) (q (ReplayFast.packedGroup 6 0x1ba6544899707e506fe4cb898312f506f654581bf157a06f2227c4451682113a29fc78b0bd214fa1a9c6130b921e2c1a946e78306061c09646498d8228ac160463f951e0b54324863f042e1b965a5830485df0bbc549405d80ba04c2371ca911a0e0f646888d268adb0a44351856c86cb0d9454646e193222a5a2fbc5f715291b7e547883507ad1b76546875f0d9a10e236dca910a9616a42a346d9920624140974353920a17a41fc42df86a60aa416f82c28daf34b46838d1084fb09f454446d5825a107a369c5950da31bc42d5c57b02bd05b60b685ab02651b2622e8aa48d8f1bc423e46959a3a1a5468f41b9951609840dc46c595260c3457d830a8d871a8c74c462b8ba204ca314c62b0c5204ba35ac827080d1ace0ae8422856f0adc54946b1952a0dbc56283688283050455344879516120c24346af8c72000c0984487807606da068c0d10879077654681dd157e077a0ddc1bb0497121c54c42138a46084a07cc09501f2092a338cdcf1bde36ec24d4489952600ec24483088a43187429041ff8ce22a420fdcccb199a07ec0ff813085a31a0416843ed95120fb459783f08d5b2a2c54c86c1145e1042355ca8b0d8228ac208430795260c1c582830e83cb2a340a981e503b919ae09f81328beb15740994565952a17d421341b5836a3aac27186790ac9058e2b38cb9151a2a2c65285b502c6330466a45dd836a159226ac66b09a908062ee866b040109fe335827e896b159c25a43838b3e0e0a0d6c5670b3e05440d68dd8839f167c0e743898ace05441c48d3c83ab167c0ea44c18b3e13020d5c56703551aa62b3816282ab05442b3815482c3159c0b041cd8ace167c0a881cc893b05442b3859f09390e062b38151070107f60a885670b3e07f46ff43cf82a2159c1e743d38ace05441e946a782a2159c1c48d3683a7159c0a881d28397159c0a881ca8387159c0a881c28293159c0a8814886bb159c0a8835d1a2512ee00584ba895f06d42574299836a0a621afc1b506bd0a460da829089b3177426c44d78bba135a101c66b040508163358e5d04091a962ee8e888d47177474546a18c221854097468f90521a3a34ec18f032604b234dc19b033a04b234bca2514522a9a169ca8900f2162c16946958ffe1fec0994693951e1e1c348c7ed02ad1a3e429870710491a366f183451bc917de4c185f68d170b9c176812c8cfb060c1c8467b988e1a2462246799d763a847524677910a04ca33aca8b0af620d420846739d6218e4759433582a2159c0e582ad03a60f9c65c433386660cd45524587932225ea2bcc5870af2057a21fc14507ca0a2433443cb887e2d2c1e546718f1a2a3a02ac055083d199e4138a8e8973220c160400b8ace12e43388cb70cda199c00546718356002a336c5b51945177674183ff1d09159e6348a99090e31aa0daced90ace17720a8c66d02a215fc0da466d95162a4c0da803f02a1167e2cf8a928cd739841de8e5e8cd33c540b4466782c60582332c61d0bca0fe2331c2810b4119860c484a3894611da32bc3e71949192e25184408c87099c29a84068c77061c0174045808a00b420f463993d627a409944b38966129450d4633832a065c50c462d825e056c313450f8a1e2a62313c6210b22057a312c4b3094a2882307c04d132e2a220d8c12f0d72056c547812f05b606c2055c3af07490236055808d025d182654486078c3a188409746058b2a0b122a2c5451521013e027802e8c07296c22942c5854a0b0c1628a3b11b11806545812f072a1ad42b9402f805e107a1f7c09b014a0fba2ffc08d01160fca2a5c40101320fca086c10d0a9517f60b585d506d917ee59486568bf31a143438aa6833f2a540cf85f78baa0b1a2facb2b054517ce2ec8b2909fd17c654481330b1a0b4a2f7ca890d02177c2004043805a010c20f45ed894a11da2eeca3b151913fe54787eb09fd176654787eb0d7e0cc22ebca3b0b2e23622e2c83d106a094c0bd8a8a81af101c06b844c85870b0c15243bd8b8a0ef454945c593162a522e1c033083d170605380a30ca5096654485eb04b116fe346868b154d16f6130818904a50616546875f0d9a0612214c75f026502de2048581085202dc09945bb999607dc666416d9a3a1fcc68f414d951e1fb42e98a8f08962cec2264149829a05240b6453584c214d454745b999961dec66645b79d6227ac75945b5999607b466640c3952e030c54845b395161aec3bd84128b633a5475245af99961dcc66645ad99e633ea2b7c3950add16ae68e87f51a3d16a622280d10795169e2598a8c85f30be4179812c8b4b09cc12945a391ba2d3c46f45a184c205ec129459d9c1a38522cdcccb0eda33322bac575152d030e2f1840b018611122c2c26504be2a922b7c6af083910de3f484368ac7165c54445358d822a2a197c2611516099c1978a8e81b3036419840838106155c1d98a92886f1fbc55343179c5e39120a7c07900ea027418b40838b0a14d403a8083152e2a4c1d9839f090a16841d9839b05ce0bb41cf848508e2099c1308a8f151610dc24280a9013a028c2b780a301522a2c4498a91029e17a41ca82d914562a620a7c0a301522a2c24285630502093c0a782d90b3515be46c89f114060b6221bc43713e2280c2b986c1153110de54588dd11c6163404b809b0b1215bc4498a8913f20a0421b824f0d6a) (ReplayFast.packedGroup 6 0x20e4144487d86a2380a43dc82b19d921e64158cea90ef0d44702487586220ef454981fd10160c322c3c8b10b0d21ce50a8a11104921c62ea882910ca027c32a4865952620a41f4886508e50aae1558400885f055c54c410f8b82088c099810f085d0106020841e90df182c168865e90db035c112486b843220ca434c219017d219e1e483988abf1fac2af402b806600aa432c03f10c70ef41844861806600aa42fc0330fb9215e4cd85d68b0f260c53786190b0d2156537861910491446544860b133614cc2f841fd95260ecc28841cd90560d4460281cd094e20f40fe443f90720a6421f46398fa604f431c4007800e2a92425ca2b0dfa2862164c59705921412422ca8d0b2e28ec22b4843891e124624881ae89fb213c3c384fc907b1bc46e748399dfa18a477f43519bf20d446fc8a9711fa37ea1a8ca9506a237ea36bcd170dad036607080d8817f1e941f48655013e02fa0c0c70b03022a32419c407017e1132417ca9511ee260c212482b99c207fc671482187660e6a40ec3b304d5206e03485950ff514ae295847e8fc73ad47158ea51c821f8a135c3b70736155c24282ef04d520663618ea8902f22b4459812e90271bcc0cc480f893615fe2498382807f15fc01f8a8a901700fc32a46d38c2e22cc3694805980a0f9c54581fb0df61c62401c3c907392006293854c8fff2a5c1578b5708551ff609786d908691fee16685a28387070c60247c199fa34443e047f98d4a376a3fbc3af073d1fd63c78791025d070e0e181490cf630c23f9c223124e24bc2a54199943e2d4c50e413589e604d20c8c1910332089a1d5c3c107560e721d8c3a907611fc66f183031bc91f9e0d78d271a751f966f185db1bc91f8e3898e948fc3260c3f0475387b61d4a012c367004a0dba3f0c5d5124906be1ba81ae82a30dd40a8438386ea0e0a0e2c375038912fe1ba84be82eb0dd40ba41cd86ea073224ec375093907f61ba81fc837f18340df4497892e2a4a3efc3bb1529183e02c80530c1e237218dca93069a0eb418d47dd809a107a3edc4e109ca07aa0a3c4e5028d1f66305882910491f5e039806d151a165c3a8441d936210722d6cd2b0dae0f642d647d593620f123e9c45f08c204c2391ca8d0b1e1c8a394ca8d11661ca23e7cccb0f0633323e4ca971122250c15047c7951a165c42980ce8f8b378c47a8de48f8334a4678848e8f7f3a3c74a46af88c21aba06fc57301be104a2a0c54110b22a223dbc915122210123d9c58f0ec6115a315c62b15291ec600281328f5f10a4360816e8d5f117c357462b8c5608923d6c609080d167e54a89430b3d1eae00a8011044d1ea635d87eb0ebe10823d1c14f0aa5125e24b8a9914562a2a3cfc2611516294432143759a9218246a3416186ea05843ce8cc082c3058466c479d9996333465c8aef196d1e6e2918795869a15323c9c5eb0a950afe15f82a48f1b2a2c41386aa8f0b186c30f812e83d707ac0f38aa48f03172c1fc477f954e1fbc524844c8efb2a5c2048b5508551d9e4ba82ef07351d6e24283988eb333541f38757994a122c5458cd519ae16d465b83848eab10941dac3b515251d4e06b81328ea32a340ad82ba888b0a1c2224269929a09a23a7ca8b0ebe1af4209472d91262a5a351c895152d159e2b3815e8b3f22142b2447d80d611f21d8c3b1154915c6544899b04b111f61ca847c8acf00fc54944d9945615c225ec4bd1a2a341a26bcc2f180a052213fc0a7013a0fc2102c20504fd073e10284d6835f06bc0e741ab835633621bac16119b509fe35184d884031a8c74d41e384fe38f472a41518402167c0a8856706e907560ea859f03c6373237ac1d51b911a960ea8dc684ff09fc35242039cb2080a314ca9714b62a422d3ca3d0b4d182641e8a8e866318a412982810c11046e5478a9915161b0451780bb08260cc405480db02351b2616d872c8d8f01c437a468f8c161a3a28ec1ff0a391ab624186ac85a701dc169426784c2099c29a84108be717cc54745c5905217122a4caf50a91147e383851e89db1e442e684ec89df0bc42774171801a05c21a0c04d06810b7e1fd82de8cd716443634521920a14822edc8eb060623d433543199d623acc18c86c88b8f1e2c2e385db07f10bd629482f505d1068e15b81a2891712d4245474b850e213c11943cb87962a423a3c8bb117204ba3a1c48513220e7a0d8c1b1151d0a861508a968e83395c10147398b2e0aea39ac1930e5f014c20f472d825e056c367878908391cae546884d0a091ca62ca85048e4f15fc1844725951615ec355441d8d721072391c76308791c86527840c8dcb2a3c37284068c872a3c41c86c10dca190a324c64915311c7e2bb815e8e3b0f241d242ff85b60bfa26ac4d509ad1c6e6dd8dc2868305f4017431f86820c7c55247198396074c15685b5196d1c063808a9707aa2a52334c9831529139e74784e71d760a640a2866905120f941af8eb71d4212da38bce410e271a94729827e8e23278475942b399960acc666411f823e1a2454444298ec610a2382c7990f2e04ba06fc0df02651c0671b837d1c711bee6238c45023e19ec54446799d1e3a5475584e3095e0514334828907ca19e414846f794ae17e218fcde3063e379237ac2db110610d21a0cde51bc60d0454946f19bc62c2c6f244ab89560802376c907152d1bae4cb859711b9)))) (q (q (ReplayFast.packedGroup 6 0x1442e140c38186129409d870d151a089c42686cf00a22252058c5d5012329440a54083952e2a440318a9908d62a6c29f8a8f14a211cc54686c70baa0cb42368705008211a423785a70eb6020c5058a0d01220a1c12782330162182416d821b080e184c4df839b058e0eb4549409195362a345478a510be61b1c2ea80f90c1218bc12885f50162086c04840f9951e29442ea8a8d07b614142c785950ea6086c3e440838a7e11b4235832d0eb62a6454d8a8f14a217542398a8d15221c14031846908ca11bc2d38083050e2d0412782330b7a1824217840707b61ef43dd86c10efa1a8c44882a50ea60e342c785c1152623740198a150ace06ea041c46b08de2a6c548832d08e62a3407e853f08da1d6c0318a99151e29442f986c70baa1c14020846901061824317825104a61814236846b0eb62a34234846f0b4e285407c897706360e6454982250202163c0a785c31016236a302c70307320404302858f15260b142e1838c8c0b0244058821a8beb2a340a785508acf1db421e40b1826e1812048c7c90a86088c2fa408388da11ac3ad8a8d151e1b1c52885d50e0a11a42d383db01062a3423585a7142a0c9407c831b10da163c2b340838e06020c05888f90436056c04840838f92020c38c875281230244282470392e6184c30b88990d91159e43f84570142194a07eca8901fa165c2b8453f88e62a34548804100c62a6430a861105b62a5c54786c7059a030e30a80c30d4111ce234846508da11bc23585ec865b11a4232846d08de11ac25140c384362262020c06315362a64234846508da11bc23585a7151e1754528832d00820d341ad8a97152217cc0db85ed151a1b1c23982cd0e1216542b3881b02be0c2405182230ea9010629f8a8d01862a4454c846b15362a3c031846908da11bc020860904a21c0c54b40418a7e2a341968a9115322a3c52885d500c6119423685a7080e0f6c35c8a9708e6019c020881a8e0b0ef44c1839a8e071b1c3ad8473026e22d4302c60507191b1e38186cf08391ace1c684548b97170c5494473843606dc16684728a7f11ac236846508d211bc2f6432d88d611a4232846d08de128a061c06315362a64232846d0b4e030c1a6835b152e2a3c35985d514a220a42cf840703fa1ae443288330132029c3fd853f152108ee166889a836f17a43c040c380c62a64232846d08de11ac0618a8f0baa2944414840704961b0411d87071522213442a823507360ef40db8a92847711a4232846d08de11ac2f68a8c8187018c1968a9908d211b4235840308aa0b545488a8f0be6175441483db080e1ae42e58707109a2154439839907360ef454b84851522213438385a704561294061823b0e55172e234846508da11bc23585ed151908ee2ca821a81871294548846b0b4e15d4061858f10fe08ec22b85050d9e028419282cd0b96196a196c46d08d60cb41cc8587152d1ace236846908ca11ac23784a287cb0f3c32b43b18446174416540af8b2a1b22031c063015e225c54681ff15362a64234846f08d60ec41ad8a97151e175452883e50a760944143860915221e2437282cd049621d423981370122089c359823a88e7227436443e5815e18543c782db0fea0b3444c43b18942126403181ff15362a64234846508da11bc235845509ee2a4454b83e504a2098c12e83b087cb18543cb821b0e09034636485950ea1018e54c8a8f14a2175444b8a8d03fe2a6c232846d08de11ac2d38063069a0d6c54b81fd07ca11b454c8a8f1536225c54685d500c60d341ad81fd152e294423285a70e0e20a43638309077a1d5443882c70446220c35f87f501a20c121f2c53b04a20a1c304847315221e243c586e5059a1afc43a887f044615943aa888306120f943644875941a22640ad40d18b2a0342031c4a109322a3c0ff846908ca11b4237846b0806115443a806315221e1c12885a504c60ec244fc8f70ae91c163cb8799059a1c1444ec2db1131226e44189af09d1226644184e8912f11a4232846d08de11ac2f648958b862a4a32bc2ad0cae139a446c99f0011161e47b85868be317bc2f8488b8b3e18aa444c883058d1db63b687730265034606d80d088e711cc54943f7810e01f416883f7164a17ba169c2d105a6162c59883f68f2326544bd471f8b12059438f812e8d8f1c1c3c78791059a2a5c1f287f511261b1a443c87f0cb6025c050845690ff0264052845690eb2a5c2a08a9090c704f409941bf916206fa239c473007e218c32c40419526035c43a8345003a176a016c02d0081127624e837490730264329480b90160e32415ca510be51d6e4c8875a90171a8c15245f7910617da402c8eb02651efe12e827104a51c662e0855087632a4c1d88aa50622017c1d245a584ba1692243c7ed0fd610dc474813287cb16542b3428987ca0a220dbc1b7090e202a33cc82b100906d641c8201036a1efa273c82b180a1c621a8c83909cd05461a88c05105605422eec8390cf10cd64158c050669129e41c85dc86eb0d4425341ad905630141ba81ac87133014415838889970d44265429386a20a4a0aacc0502a91276602882b09390e06602882b07010f3e60283ce87a7301441583d28d4f301441586a683a7301441581d2839730140e54149980a0522156c82b05590d764158c0506b912ee41584ba801720ac0058cef1a09051641c81448513) (ReplayFast.packedGroup 6 0x14ea371ccfb0dc51dc62f5840a8dd3085443d45638b1e1dc2179c84d0e0e2322004c99314b2216c00442c385e60b0a2a8c5630dd1138e75483e509c505a62ef828a828b05140b440a9951a15442c780a887470e8c157c40b169e0aba464c82910a9231e1c6875885f70bec39c40d781ae2a3a461ca91109a1e1c29c48c1875208a239cc38d072112462f283f2835f124439c81ae8ee31dc422b42d380ee0b4a45fce4104050f861f086e4917b1bd46ed48b79c86080a06bc5d51052035a29cca910d9a1fac29c443d96660a2a054c0a9087922ce3c3855f08cd22b62ea88290dc922ae246879683fb2a4c17581fc90c31e1c2af87b4848f036c11141f98d7e091a0e4c1c903f11c7e430871e8be317cc2f84375855a123c1ba413d9b762a4c2c187991bc6379409e849a90ff21fc099453985162ccc29c476b8dc611a23b4c7690ed62a9a1b8ca890bd6266c2ff8370915317fc16d48a78ba610c62f18430914b2c5c20148a385c21c72450c02b05be0e32058ca8f0f1e20a4058489d89ea08a244dc9af101d1d66130817b0eb11e8e3d18a8c913305241c240ef81de039a44bc35302b522566ed888d9be220ca43ec34d10f70eb41cd472b86ae0d6439548798c0e15021a8c351073521de34586d506ae0e9243ac1010c7521ce547878f012121c63c387d88d2b160c3cc87c509361a542bf48699512165c42c8570896f3a3c25b486594b22232286ca590a1908ee386823b02c91ee63dc87b481f3184407c437f86fe332a3d0c6e704651abe75886af1d651776665876d1999080610085dc8e3f0f24260c227076d108635f842085870d5c16144bf952a1e8443443f78c2a019c38f413587ee2a22009c20d002604d20eac4bf03a905d60ba81d483a312fc2604145828a07420e4c1450391132e43b84ca90bf21dc70d483390ee38620d5c1ab10f505860b0887a838b35040e2481b99ae21e2087c10f152902fe3d080be8c5b1d1c316480f91f22262405c067103511f6033847c8acf24042b346c78f121b1a015c18700551fde1a687f68d4f0d341d7855682fb0bb40be409181222a3a2a7c5e90a9d0e0e353838282fb05f442f4805909a1f5e3c388248fa7349c24847c1821a04ca3c0c34d0f011e5e3cb87c08713388471542d3951201e4169418b869a062a0d7c389035d184e3098617025d1ece049812e8f5b1784218442f89b610ba381c2ad0919138e2718702859f0b84167438f8dce0e3a0b1c16310f11d5e3ab88788f3337bc43e47978e72349a3c0c3ad07411dfe02c815e8cc71a2c2e144d789ae070c3318c1a8baf265c2eb4639951a216431c4121988e0484622475b917622e436447598502096a3a8c781025d1d3e3bf8a8e8e730f64684472b8dce094238cca6f0cf322c42f3449384023aa219ec43702ad069e02c81a684bb097412d413d91d60cf41c1813d0946124a2e0cc1b194a170415680050cf11c0e75c84a68de3378c6f287c5100919c6000838e87db16341f6408381061952332c4d70386158460d4657994a2a2c5468cb90b6a15aa329c87d0de219c231cc6cf0fad18be38b81b48c0b34fc0e2405d9d621f4c7594021804201722faccd510f1179e50d8b59142d170660d8ca515160ab4273859b03b50dfe1bf8ccc8acf17342b345839bda21f20dcc03b037115ae1c282ac8acf1e2c332453f943a2d2451044ed855a33f2255c8530e71128e156848e87ef177c1fb4375901e0dd2239cdc51bad11be247857e88db370c7208dd71c5611ae6f6887d1c2904f66658ccd03f604f43b644699a7606ba188ca9306222af418743d387a60e0a232c4db0d8610be2b584a687cb3ac431c8eb287bb1ecc54643a9809a13ba1b8c785025e164c0af43518682089a1a4c3490b050cb635d8466861b293c5248aa685b304bc152c5e709d90a5624d8374811b104404686e483af1e243c5812e83772a4c1d98308836f0e7414a8754829f2a3c52883708093093c0248250814b0294329414b9512266c2f5840082772a2c3798a2b0e9d03e63cc81b68083010454580f9106a2a3a07ec287049d03e60208a8b15222a3c2ea8a9901ab2a3c52880c38d821b92056ca8b0ec615f416c409f951e1b240978a8d0f121ae43d682b8812b32dc1f28a8c8107027c32c406387860ea41ce4041953211a4232846d08de11ac2d38a9b00c601040418357069a0d6c54b8a9101862a3c2ea8a5109fe167c04a80ad08d611a4232846d08de128a056c5ed151a02b4113838d045a09441438609080e1d4c1ed824b0b1e154c06a842302ba0f72056ca930b8600cc02c8309061a168c1de88f50449025654c8a9b01060d6c1a6846b00c6010454880c3151e36ec6998cf1097611b40fe8c1b038612d40b0887b19fe12f40ba84c1152e29442cf85d509fe076c1ec83d51c1638847758e8f08d211942378a1112ee025472680ad08d611a4232846d08de128a056cdcf115e17b45468cb70d8e1b246608321015a1d646188d0710f20f3c68a8cfb0cae34ac371848f1a7e34ec24981c5035e0e0c3528dc30936376c0eb8dd71bde130c43b887d0526386470a84cd1c5e38ac26a8e451c821d0438986c31d2a3aac2718351095612a41ba8de50f8a22f445f82230859030e54b846d08de1854305861115120b6c061860b15121844236846f142a0b342528a9302762a34113884d0d9e)) (q (ReplayFast.packedGroup 6 0x3c006868b15251b8e69986e308d104262eb8a3b02121baa4d0ccc10be912465448785092204ba455c6e30389103e2078a98811f2a3c67888ab011d267642884369327294426242439336090c16c42a3952a23dc15149138eb60bfa447c99111261022440ca3b0da60b6c1934695870e1a52316c06b15122164316899512251ff644788810ff919e651d8678931f3454695492393be2794553477185b61dc23d4c6cd0f5111be04a846e8d2b248c34a41c1951221640e0498b999633343b78775154d2436377890c929b17cc4a6813290c71f3c431497585520c1a416c7e50b05197e2ea865e8feb20b454787f50d82172420346878b92030a322c82d0c89027604e88e2847317ac4ca82388c8b1bf442a463d905225322e8c35302ca2322165c6450c7a0b2a2d4ca91109e17ac2d444398ba210e220dca890d0e263c200440f881e2cfc20d47318d821cc2488c9311c7107ce0f98aa48d972a340f486ca8f5b172429044398d02251c3d6426d84da10e243fca8f104e24423e3c7c710fd25be143884f0b41248e41e858291d7375c2c188eb1bc910fe75484dd087d0f2e544899b0a9d06360c682f10b8503f649180fd0795229e2af8223114e04ca4b6c16103561aa425a8cb70cca328a397c0310e5d077e54681df15860782431c5b910c607ea371ca8f19e21b8a4b5c12f11261ff24b2ca910d9e21342af843c83732a2c0bd81b892c72a5c448877c855f0abc54b496187d6000c0b3495f95162a643608a2b128a0e544804253850e2134129495d952e088c44888f71255210e4218a9a92b718a414648438c322504549408f9522341c1ec884280ff01fc047807a92b328c451b843692a70bac410494f95360e34452494d951e173c3494949822e04ca4a2ca990d8228ac08b49358dce0e42496c58902bd247600f868c894f385471884d309aa136c49a84a68b0b2a24143858507e523ae2c1869511d6378a489c5eb0bfd226e457889a914b2a6c45282e891f701642e143e9869a24721a7ca950c32260c41485d5069e0fa201fc03f152523be021812c8eab05fc2f640958386025219ac33509ce2a2a184c755056e0c223dcca890c1a265413e47a78c1220a412841ab8356332c0b086a9194a328c5768ccc834b2a4c01f81a48e9f26bc3a747898f121ee225fc7a7097d06be0d78a8e8f2f0b8448946bb8d762a2a14dc06d0535074e0e987968e5f004439748b383a624b206dc0db151522b604488ee90e322cc547472b96221caa1fbc06b07ed204e51d88128a6f034c29b454f915a2a221cbc2e3072d115647d854e85e71e1c1794451909e21c2146ca9b051a1152227c44f152110f6548843d08a1219642e886485870fec16140f991f603e2152c8fb0549004e007801282cf059c71b49438b92085a4a0c52305d621f2435c01b002e07ea00fc01f003a07ea1b8c371025d0c9e3798326869f020c435422b84560d3a49fc2b705522a541638a51151d24e649c8a94927b04fc1f5456b8d7a05ba04ac0950ad520fe41f840c89d713ac3cd47b3804a04c2064c0c90f6524ee15b836682cf38e4380816685bb2a242c8861f05b924e615483668d97012c117456f951a0a041b042a7951620d4355429b8d9615ba13bc2a7057d07d60f381f502dd047613b811d05351d163a281d995ce0762010c02500420dba085c10b0232236a49bce3109a6135426d84af028a0a2414889359d723aa4361874112670e24723491192222a3a2b5ccb7151a2a2c65183e70ad524c64a78955154d24be1158454925b1e5c234492b952e264415049299322090a333c16b0cce101a493ca8d09e204c40a981dc924b016446c49239522213c1e549218176036409946b7953222ec3a382db0d6d0ad613082b4847b04b411e872f8d3a1cba2d6ccfb1522345c2d647a184c21e82061ca8f106a030a48fc5d5130619623cbc1c3096a33042fa8cfd06ba1e5c547443f9d720a4421f491d875e1c723b8ca2b143106be1c081ae870734241c145bb879a0f0c0f5443f853210fc14487c50391117654b89950ee107ee6658ccd03f62a2c1f38a8d0b761172330c4830cc112de25b8eb68faf188c3eb491b877a0e6a3c8c8f70f21246611c855e8e8b0a1c3a2422b84562a5a3ebc84f0fad245e31184fc922b0a4c26649138766089c38e45478a96151a29bc0e1087a14da488c5cd029d156e2dc87cf0265104e41386c1082509c6138855a921f174c430490d88521d7235dca99151e03543608a510ba60c5408b80de8b0b17ac548425b8b0a096a06dca8f0d76104c06d8466921317540a749078cea04ba480c0df083111760f8813088b3117422c8aa483df07bc552424788ce104c2b9824685b3086c16c474582ba1d140b947118e223ac220bc56907de105a2bcc579025d015e02c805707e50e5e24183968d6f1adc16048ad909e0702455ccf119f622ac54747c58a522a6a262c8ad151d05b66e784c9098a378c6f287c51bb623ac352816d11e3349c0e247b994a21ae43dc841c912b0ffc50b43498d4a22520d3c349034d23be03b86bf10c1207e40f8823142d1d3e0b289b105b60dc6544884f06e10bf6527874e85f70bf417d48ed9be2132a473c74311b123962bf83d9151d06e60dc8a8a91bf149c2a4839091bb083c29d48d58eb6179a243c8e7090d232e1e483b690f70ecc1cd485b850e) (q (ReplayFast.packedGroup 6 0x12fa250c52709411bbe03387f48ddb0bb447d434f869e2a3a375c81712d5074e3c78964835f074c0d742fb96120bea374c909151d02d605a8a968b5f16bc54b43dd87ba2a32256c2e109591616481888e847308e454b43f7811225721dcc2810b090b96172872e853701cc14d42f180d20fda155c2ab151100b6178819d005901461dc80508d6728b45338985107d14de29b8a9088ab1e2c22a469f932a1b644bd44d79b76135a34cc68f0a4e1d6446383570a91142e175852311810a3e25e828e8923224c24841758c0a05d2147c28f02e90456175811489af2a3c28581d109ae3294354816119e233fc329465b8e0e19e2285c4d7194a1aa40b0800b097a33c467f44d78d32058425a81ab196e1aa46518cb9151e142c26b86ef0cb62a42285c96d1535135e0a4853109ae2a442858a9a8d33002c6788cff097a074434c447d916a11f234cc653151d1a3e01881930cd30bb43ee4665829212d232dc14908a230c232bc2db078911f62c9847c8a1729bc1d987c5104628ec4268c31185e165c1678a9713360e64285811f0d0604cc366890c8ca72a4468383d9131d189e089808501cd185653789168c231fb421c423f847e1a243dc45fb8f0e214c305838b0f8a1a3a1c5c39d07162a5a1c1c2b706250e061c083828bcb373c6eb852e816b251c05a82ae8bbb025c41c45d7951a0a1c0ae87448b970b843c043d187660bac1ce40b7813a02da1c1c8e50705048629386a681c31bec09083d103b5034e06980e10515170601e803b082116be2f58995081115de3598a9a813b027446c40d5951e174c06a445f9d623acc4f4845f19963334435886307ca2a2c3b985518b6a2a32297c6530b05146645886ed069a19a44bd451790521754437449b8b061e6441e849a895b0ecc38e41c7895a071a273c7df12711306260809707e1131e544861d0bca15420e0ca89132a07020dacea11c5e134c72384d50e8206d43618713085e39042db83ea88ef0bac2918476874312144cb83a0898715dc49644c18bf6196a1eec3dd16821c8a255c609104e0952250c3c9069a0e9224ac1c90a5e051221fcc47188a1bec34c87e487c7169c25285e682df2a2c515816e83b307640b940278d8610fa011c02700460db21c2ca95070a01021ccc59710b200521c2c2b7058d0c861d982e110050c0638488bb0c4d0bf645885d6821322c408442ad951a32dc1f389a0851f16b4302425d856e06ea121ca8f149a17620dbc4ab1519058e21b899d0a19051e139825c821712642508aa4812b02542474103927a059a047c9111c6d01461318519092a051a014c4c3098e20f46ed40059522001461781490eae023c32b8869152d001654880050052306c0e18757048a1b8a027c1c3070900a60028a8b030e0e340028a8b009e00a4113810315ea0c94028817b1519040e0028757048a1b8a028c149186200040c08a3b0b2e05ec1808321051e2a342cb885900a10376546859710b2265c45880518a161412027c00500522a2c0c382450dc61d5c0e18c1b15ea1e5c5494005800a2a3a00ac5eb133619fa002ca9115ea00140e18c1b029230c4545801510b225bc5464015800a05246188015000a013c5494015851e2a4c5458163000a052461881c31836014454680150792182c5468597152e17ac33f850b0e0e047c3e340158766005406e8359069a1a2c54a8a970b0e0e7206ec6eb076d0146106820f04c208cc083810315260ecc01d8876809f2a2c33281c3183607fc0be838d00020d5c173887b0ba22a5a008c8290baa2944456400582c632945458757011e1b8c32b8005196e0e141568a8f1522004461885c101ba003402780150d162a4a027caf5026e20a44268ccb199a0f8c3b785af0b3607fc017804f00b20bcc3ca8a97152a175407c82230e0e014436782cd043604bc44988d9090a26344cc82fd036d03763ab86e3011e195c6528005196e0e140088c310b822a4400a884d0dd6037454940118eae023c32b8ca5000a32dc1c282ad1516058c00887570dc6023c32b8a91109a1baa008c01102160bb4549410b871a0b9c54940118dc62a3c5488ccb199a0f8c00a8011071a149c09b8a9702160d3454a82430e3e2a4a085c10b0731090e15285970c72090a085c1050b950046383884d03fe00441ab8a970bd62bd41cd83bd098220a43ec860b0a2e29a45368867073217742428597112219fc08586f7085513061148a928493086c3e44243859a090a00ac00f002a0e32002c0050eae1b8c0478657152221343758a8b04920834549835182fa1302002c7570dc6023c32b8163194a2a2c00284850eae023c32b86e30e0e2a4442681ff0c162a3c3ec8a6914da0f2454b85eb1186165c33f82d11122042c46d842b11d21bda002cc31000a31142738c1b15222134375820d152605f406e411f952e224408588d905420d6c19240dd844e1522002ca8f0eae1b8c04786570e0e07fc548884d11922a5c4618ca51516083c124820d046a03745458699023e1a7c099800509e22a4c0be868b037a1ba41258a9513262a6206ecc4709ce306c06e83510d162a4a1a0c6150c221b220b1ca9113460d0451d8163011e0e3432b8149038630c460d8a8f0002213c0ff87ab0ba22a5a3d5c7ab0a922a4a4d1c6e31476058a375c70703fe2324547434194762a2c0b1808f0cae070c60d8a8d0682) (ReplayFast.packedGroup 6 0x506388883302820c620f0c1dd03c2169c492415382a607c40ee471d8f761ef42044099813210622dcc5b90f8906963c38a9b069a149c414835310aa06942e8870f000226bc1c686f7107e25322a7c17b02fa0bb42e180590a9d00562c6868300291c6616a85d88e272a4468383d90e89096e138825a8cff029c33f46f594a217ca2d5c8850625140e09785030b550dae2dc87cf06d51bae37a87df0e45009e01483790526009a34ac7071476179a337cc3107a5011e023829e85f30be447745d78e0e2012297cdc51bae14ba2e5c2950b7701d403b86f089e3021c04486f0802f005c00c87f086f336ec370436b8f6207ea0f5ca9503d61f6c278808506f20daa0b4c7ed02d111963a08eeb08c9162603e807507d5138e16f87dc89371e4c544446d869a12b221ec4a502ff0fd40bf41f58db207d2217c3ff0519107654588270d8202ec121417f82fe206a1b0c66309e5090e54c8a8b0dfa28ac36089451201080e5458ca30b721fd2100c57f0d2907d62e3812e83db126c70a41d9886e10f2045c08b07b223c2045c4ed011506963c7870d119100d6406803482db090c49141638b061c8a04cc40f05aa24ea01ac0351535024e1e485ca811f0b9c27c40358a4e07d454b882915322a4401a8a950baa294407c889b02ca1e24166812f0b1220542f388d302ae1d4c3de87bb12c500d640a874d1972002c337866519821e940d584bd1b76194c0e88d07152600d4548884f151221f41708dcf05da0b9c1a683d9153207d4143882900b2023c2da8cf119f634440b688f10ff2024c43e82ed05ce0bbc1a686fd07c607640ac817b00a2253c1a8829f09c216ea049cca51132128c3e98dc31006204443e82e11b9e375c1778e4d1d82179c46988c5119e37943aa8583012617540ab87bd0f761df2049ceeb1c422a5c7068e150401023e4148a8b0c561b042e48217129d022e6848d110cbe0712037c08f07d500d654c81f515262a5c3a6861914de2a44427884110a20d4c04c85871162264428c803501261bf4386816505b61b6437581a51126144c1d6897b12560adc4c2897f1262058c0374035952e2a645488eeb152607d41a9809914de186428c862b02f600d44278a89075a0b8438e40359b9e16d42c38e0d109e2a241ec8ec11b7638843a68cb9001619bc3328cc10f4a06ac25e82871052016438c85a7118a175c1b0822f006a3a846f28cf1083a07b40b38cfb0b5a341c68881d102da23c414987f9099a22347178e451d1e073c2718b5905b6022c2c4873107ca329421788990d86128c10187d308d9138e38c88c51bca3a844588a6f1d82212c50c8ca51132128c3e98dc31bae160c70a8e2b1c82080c38986c30b12138a389ceeb0e2518ae5458a2b0d820f143ea89af0e5d026630c8a9514a223dc4c180110b3e026431547799c6e0dec71c4755911a1bd4705858310fa375c1708dce8dc3370c37046e99b762a4c6eb88eb0b06247425141f58a4606540fa43698dee04ca0fac3f515260bac0fa8a8b09061d520fac6e9152a0d3454c8a930e9a0a1c02c86c10dfa28ac25283f5053e2a440fa884f15120bac1d68477074a11ec24083c3079a2a941b4887a8dd30fd454986e91516120c17587548dd32a6441486e883e738dc71c810306f60dcc0f9472f9516140c483408f8ef2023a04bc09b012e1052337cc310cde30ba0d2c08b03491b8638f872e8cbf33c425144a79c1a129a0d3c5cf01bd008616a80208133026404b865e834b025c0d381a480df20a403785fd05aa113228cc6e10a311f16247857f1b762a4c14a891d039919561a683ad11450dbe3e28e94804f38bc2678e4509aa1d04013436989f613dc552406f86de1ac41b4816b077a20a432a404b83d2012c037487b89c2116a32fc8290cbd18f631e8a8e90ef149c3e3443f809e128c2bf8dcf052a10fc0e6486f832a17b21c3cdc5070d218e143884f049d02de05b8a968887110c58b844690bf2a244ca86230f27213c3c945358a6a09421bfc48f09461bec1bf483f85aa229241ec12d042a0afa41cc2eb10f520ce75889e71d65206e24184768fe31fc4549480391da1f7c26547fd83860ab465247f59132128a397c88d0e5e1f7e41e8dd68fbb0b9409647d98c12209c128479d8d822a620e1c1c30bea206c3ce804e88f3121423c8b1107391f1e140824e84033a3c71784d309aa2a647508e2b126624dc3a08eb11d6616dc10084610f8907660ec8a8c88d333c454787e708d20f6468484a28e273a8410186c3040210bc3898eb31c9a270c37542e985aa0ba205bc991016d1f1638989611c811eae5448c2f0cf60f3a3d2c5f50cda05223ccc4a30cda123a182c6090a6a0c1235aca9514a2109a229c453151e0b5436086b48827104c5454781952e266c3be476f809e128a243c4870abd1d5e54785d514a2030a3a2cd1111e105260a485f510361e7444c4551891613b465283e70aa2328a147c4bb051d05d62468709097a194c0ba41558cca0552397cdf310651c8e6f9885e899737cc26546f59be2217a014c6f500511c7e37a8ddc8d4b1a9401441c59a520712234cd2908d106ae0d58d00801706ac005416182c233fa384c1611a0112360b0800a866b0cd4246448f866a123a245c33519f9070e0e1848a896b070c25a41498292122a37bc7fd025d037630680dc8ba31e1c2e844bf8f4a))))) (q (q (q (ReplayFast.packedGroup 6 0x30c444c83530cea06c465c41fb9b76373c54883d91a0e128c374857f1c2a38ac1cf81cf09b60d2c0e4828905223ae440c88bf03f622da118ca91151608c4133883f0c9e190a1bbce9512c2078a0fdc3eb0b9612a20d2c95706ee07ec0d2443195122a5454c841d15250dbe7508eb91d763ac475985b71d4a11841b7441d804e15845458a2b0a4e0d342a4887708e2065c1338a910c9e20fc32143e990a214320f9c8bf07d107be33689a0800707cc00181ee87ef0d2c1fb441385120722201c1490cda02321fcc4cd062e135423243f783920a4414443e98ada0a221bdcdbb0d4907be71b8e3902ce0dec1b981ee83c739040f143c58d8613721cfce311c8d0dd671784d086e3123425e400b801612f21aec4bb09790d2e77584ae85333bac14c42899dd60a2218ac16b07f107862538a9883bf077c0f04099862a026203ac0750a590036006866282d3186428c415382a62a3206dc0db151901a60b48a9080cf019c034862c80e301c4377434585ba0d72047c34b011d0cd616e83348687161454b407980f20fda172c00d05c90bc645a82f0862314c43b342dd8386122a15fc68b1079091e347838c843f213c3058014836b1a842814027804e2a620d2c7e506e905fe15b84e882ab09a4218408d82aa17d2013ca9b0a4e2a5c54d8a91034a2a4c013808d02fe161c18d860b0d32145a0d2c08d15222a4c0138a9701f22a6c44d858702ca1a64058837082ff009c54b8587011a2a4c54d8699151105e614984ce804f009c4588a9713222a540468a9102f2188c4278a93002a153c0d241799522009c0bf8a95011a2a6c5448a9302fa149c3ac820f09e62a5c1a9878714de149c32a865b0b0e0d341d68743063605f4140817b10520e3400085d102ca00d41f183650ade0d341d6820d041e0e34345808f05520afc3518311124e238401287190689009e54d8a95004e149c3534027804e2a420a7c82d1c29009e0bc814f136226bc54b8a9b1a0e06d43c284fd194a1aa4013808d15261a6454d4027985e15040a4870919e2194c67d87130a4e009a0daca93011a2a6c34c8a8882f32a443c38a95075e2a5c54d834d0a620e7c2428179029e281c4ff8a6d14d226c44d783ff1526091c3c2884f0bd606d4217892f043e16a42a287ef0fd20d0c448855f0b1a19fc2d1424795362a4c0468699151106d654d834d0a91053e0a78a9b152a149c353417995362a5429886a6829f2a6c293814f194a1aa454b8a9b152a0d341d7808d0b6a2a44683839f064a12140bc8a9b15261a640464179985e05243848653036a32e444c84ed0e26009e6dd8a931d1e135c6528149152e05fc6788cfb1a223bac1ec8e4d011a16d47608cb9113205e47108026836b2a242f5884f0d8e0b7442b85970921009e70686a50526373c6e18dd71c1a0de40da80270b76160a0bcc65f0fa5053e549817f078a28ac3608827152e2a6c54a834d075e02345488787073e12140a78a9315362a541a6854d05ce0bb416a894e829f199c04c894512421a64411849a804f38341bc8ea1036a160c00b810307ca009a06dc17902b20772046ca8b011a0ffc51588270d821bf42b980db14a2090c2968a9081b72a4404683ff0f0e10740bf8a8b011a0ffc1e2853114de2a4c54d8a95069a152441f408d9536149c54880db029e2a4c0bf8a8b078a1f5454b83b314a226bc3c38a8b1456209c36086fd0ae621fc4388467048e023428a88910f7a1eec21582af11fa1d0a0a7ca9b0a4e2a5c0bf8a9b152a0d3406d8a910f0e2a2c37e878d0d82209c315864f06a62a4c10b85490805036e2098a5115222a2c51588270d821bf42b9878d152e036c2ea86510022134c43040db94de14c454588270f0e28ac36086fd0ae62a6c1f487f70c52121454580db029e242c2ba441394de14c454a8a8b104e2a443c38a9b069a1e5436086fd0f1a193c549821705da0b9c4a7406f87d61ddc03743e98a622a2c3c38a9b069a1bf43c6864f08a5097601e825c83e3266c470419181be1eda0bfc17f0a462a6a0bfca9b02fe10f4549417f95222a6c0bf8a890b56182c28b417f82fe10f4549417f95161b0441384a502fe29445488a9715260ecc17586fd1456104c2b9852d03222a4441386c107ee21c20c8c83908f2142c47e819102b21f2409984290b6607720bfca91152e2a540bf83e91512213c2f582f703e214dc54d885f132a188c02b851b0ba22a2c45c863b03490fa617b83e9153505fe54d817f152a16ac21e8a928b572a2454881f11516146c1758a928a37209c37e87d70f3505fe54a817f0a361e5454d451b85d62a4a0bfca93094a2a4454d81f102fe2a2c2d58035152207c454d84a502fe2a2c2d588b1152a0bac5488a9715360fd4252817f151628ac41386fd0d821704420885107520d344c883af0f0e06542f6862f02360b545238a4d129e146c4ba462f91c2168c3518a0109f2107416a894e8b571bf441387870c32209229bc6a71535145e54a8a511512213c54b85eb1336126c15586410c8e1934008851709a7088c2d544a78d7e14dc20241b59c1a38542538e2b00ea06d20f8c1f11525129e71784d309aa38347508e15094e24cc71586af0e821c04317452d810e243a0f8ca6f0a5a2a4441c83d1090a2a6c4a0843d06b627ec54a8a8b1426282452887c9104e1b042b9890f04850766548878703b1) (ReplayFast.packedGroup 6 0xb6c5338a6b12f225c419f814b0db6295c2fc401d865a009c1b38a95069a006409f811b06ce009c19688b1152a04fc54b8019133607fc00e823300620fd402186f9141a28140b68a97004e0064119805d0df21b643a58a2b0d820d342f583bb13360004047839506621a8c18a854b029601b4069809882db0e342778059077224a4303404380322a5c1b3801d00621d2c09f804309de01642b84043952e00642f5832d152a0d3441a8042823711c441f88630c862a5c30682f48183172429040b987ea256a036c409085a08ac060894880bb266c3108593077100c600c8367004e0074119832d041a083c3458a97133601740368031083e016430683b880db2a5c0ff838d00021eb41ca405d86ce007441a802704660834107868b14561b0454a834d152e00642f5832d1162266c2e0811b0086107c02c83b90c3a25e43b84043841e07fc1c684f3042d007609f832d03fe28ac3608a95069a2a5c00c85eb11620eec4cd8609003a010c37f86f91426283450286d90376219427780590c1e047c494812f0c0e171c18a83f307e209fc09980991092049c0b6404387ea18240ff8a2b0d822a5c00c832d116204fc4cd82670ae6046c02184ef00b22a5c2f5805d12e6191c1f8405d8c9e08c2021c60903fe2a541a68a970bd6266c1c681bb00020ac403689b103e10076304813f065a0d9c013820d041e1a2c0ff8e211c1a30bc3328cf102c2194c1ae8d330c0a07541bd82931946052467d876b06f20dd454b8a95069a3a8400c83bb13363b0402186ff0de61be465c8899037600c420f80590f5a0072021cec10c1204fc19683671d1e009c106820f0d1607fc7108e0d185e199467881610ca60d74699860503aa0dec1498dcf1946052467d876b06f20dd454b8a2b0d82341c54a834d1d4200641ec88b1077617042b9811b00ba107c021805907ca040c18b81cf09b60d2c0e4828905223ae440c88bf1c563854297857f0f5a28ac360857319e22a5c2f588b1185e266c3b882db12f225c440983f1046232e40b580b904061f0404c41f185aa02ee05d895e803b2a5c37f86f90db23a3c36088b11c1a38841ca82db1126142421a8dbb03e20adc6e1830f003a23d4181855f066e00920ddca970db2083c0ff8a95069a17ac1dd838d09e60004154808f025e181c3518315081210b41b6822b12a20cbc2af871d0a9501760ff8a9700ba0e3208dc5c1041a083c34581ff152a0d3454b85eb026e164c1c684f30552023c15881bb0d460b5408d81f086cf2a64013819302f6065c54a834d00320cb45158367152e2a541a685eb03fe083c1c684f3106a085a1b3c471107e099c3278642865b2a442938a95069a152409f8019065a009c2938a95069a15242388261151618240cb8a99107e1aac3278642865b218c54c80270a4e2a541a6854908e20984545883f0c862a5c31a82f58c82052a09fc527152204fc54c42bf8c0e15e2123c3b3048d04fe09f80270ac21d5c54542478d160e9209fc68f027d08c654b852102ae0b6c2af86f704721f0c14e413f95322a5c0138281048e2a44127813f03fe08cc54a82310ac2082c02e838c848f2a44013828104622a540c9820b032e0c6c2b08a8b153228ac12383ff07f62c5c319838d05ea0954321864f04cd091e0138247153215845458a2b050208c454a81930416065c00c82bf152e2a5454585eb041607fc1c68835042d0afe12a883f04ce193c3214217951628ac3608a950d560ac4327821685632a541548a9709ce1ac4301816b15162a5c2b9844907ae0ac42af88910ffd091e54a841d153108c60c7820d049d08b64c088370e4105fe3f5832c827f08342a4868f044d04c638d86ea8033006454c41138e36200a00cc0271512158454580190eae2a42071c01f1d1d006654c8019004e2a2454a8281045a14942cc820f09d615840ca8a9103fe08cc54b8a9307520e34105805c8033149c5448019152a11b454940859c5612a400d405d8002038c3048a8b14561b0454a83531526139c1ca82170c9e099a00cc527152a01740138a890ac20a0400c82331526093c0ff8431152e18245488a8b153228ac3608a95042e0d4c3278267072a0004123405d869a009c5448561050200641198a9515260eec54b843111622a4454c8a8b00ba1bfc37c86d901c60d4c1b3812f05b605fa02ec0271a662a242b08281003208cc549824f0c123a847478a9908623b041238a8b14561b042b98c31194605246788cfb0ed636ec6e18a9515260eec0ff8e0d0cca1c24329860506f205d41bd82931c420dd454b8a9100020aa42738453004a05ac1eb81570fda19cc1b581fa806f1bcc33c401f9c422a5c7508e2b073e1d0440c84df06de0fda00dcea1116e206426f834b03920a241488eb91d763ac475985b71d4a11841bb4019952e149c7108a95004e064c0c7820b032e38346998c310cca2a242b08ca302921c24329860502ea0dec1498ea115222a2c54c8a2b1d1e10c47608cf119f61dac1bc8375152636ec1dd8dc3046211c40ff820f071a13cc00082a908a6006416a801d0036021408980e7007a0a9a00dc3bb003e006c02e8036803338346788a9515260aa41dd8ea11522139c012816b0032007c43588350dbe055c0fd87ed0d5d01760b580c2803b007400c401f857e04c200cc13f0032007c02e81fa88a72a2c51586c11946)) (q (ReplayFast.packedGroup 6 0x12fa056ca8b152a28ac52880ac8613220c35a41b5902e06d2164cdcf059107be3a381ef0cd60da2164c5b90235079641a82c8815b2a542ea8177015a0892037c06f1515015e54684b103ca015c1b242c78612109a0fbca8b106a0b1a023ca8d03ee011a059ca2b01650c5641483410bad0c0e20180cc85eb130c09942e585c6198210ac5b51a660852164c7630afa1cc205ecdcf017902365468cb901190b1e37f8724842b085423442c19522341c1ec849c857f26641f442b594a2035a158c5cf0d2109765468cb904b90a2e380871684ff2a2c54685b519722a2433d8c2f194a34cc60d8cf1070109062ef824084eb370c6eb858301822a62133c35314de0844039835314de1864108806b0d3d099636382db0ded097e65c8a8d151219ec0f5425d8b6a1dba00bc0170b760f9212dc5c90cb907860f08a88811b02342768d3308d222cc65182158b6a0852120c5cf0d02157211cc83f0bb108c60bd8876845b2a442f187ed089d085e5468c1b096a32e402f8cf119f508566788702819305ec064408583f60212108c16508a1080e747801e83f70e241cf41f19c420dd20f7ca89132a14ca0f5cc1b185e06643cc41e9842a0eb41d241358c1604d20f0c68307d904d6427813483730f0c0dc404b82f60b8402985c2807300e402541bb82c20dc20dcc3a70749025660d80948333306c3d5416d9c1a05b20c8c3b10265018675c8060812b2a24617867b012905b644683f882932a3451d86f307b904fe293887c810f306c251859b091e0dfc04381da80df0fac03786bd02dd048674783f8823736ec0e6410d951a0b2454440fd9d42137a069c2eb0315033625a87fc8033006454d40c983d2011e1408046817b22f408940bb9b760d22059c395067502664cb860d0be1015e143805680db299c11640618fc6010a02fc1ef038500f64ac88e2804f3b04148401d9d720d7a00cc5271522009c064805f049e0a04143801d01a600642b38a970bd626541c8847115162a6452886c1145600f44d784b880bf007406980c9032e05ec0c78aeb03262a2c54c8a2b15162a643608a9711ee0064013822708e212ac35d879f01aa0ffc497845d04720642021c35f00d900f65458395153228ac360860904ce17fc0eb82db017500765488027019211c41308a8b0c122a541a68019152e034c4ca85eb003a24144818973114a0b5454c8643007a03240138471152a0d3445282d504c22a2c54c86430c12065c32786aa807b1f1c431839501661aac454895e803b2a5c00c85eb004e032423882611516097c1328609152a0ebc1a680d3132a0074258810d049e1f1c431828315260b8405583c1153214d441f8a2b0c86229402f816b09c20ccc12d80430f160184314842f01320b0415b830f007a170413a8395048203d41504061952e17ac07e845d047216bc0ae80bd0d4604cc221850f019a018412e404395320984545832f0086157c314842f128904360138197019211c41308a8b152a0d3454c883f1456190c327826681932a4c54c80d3041a083c00e84e30fba0b9408d81ff00322a545288a9711ee000454885eb132a0b0c3cb82b7019209843a585650baa0b1c27f89690fe6151a064ca511522159c54b88f70bd62654545839514561b040a686490d6e10144d8810d01be0afc30480c90265046e54c801d041e08340698a97023623dc54a84e31525046e549817b15161b04515801d041e1a7416182b7041a00040cb8a9700322a442f581ff01a626542718a950ace29440a686b70c9210144d8810d057e04cc2ea84fe81c73a3c2d840d3803a149c069835b0aae0ecc54940d395262a5c00c80270a4e038c54885eb01a6093c141847104c22a2c12f8265003a048454a84b105ca0b841d983ab04520e741fe815908460ca41258447088211643148a99055e28ac3db879e81c7149c00e818f0326089c2ab83b31525034e00e8a930ab2083429382e5045103263a581e0803b00745494085839e0212036c299082500765488019003a2a5c06488f700da06fa064c13f003a149c0648757153101b6013852900da2a2c0bd83910a5201b45458027152e007409f80c9003201e44cd82b500ba0064013817b04c21d2c15a820f041a07fc2b38a9711ee14a401d85eb12f21a2c2ea83b90a961b6c02c855f09ea0d8436a828b044e0004115812f018a112a064c027151609840bd8a970032237c1c883590e960834345889d00b215c2036c06d153103067108379062e1d041028e1501c501b63ab801d9522149c00e405f87de15a420a404392321112018ca6b146e219200eca9700320cb454a813f004e0d346788031003a2a62018ca8b0b4205ec21e83910506017476081ff041a083c060868b048e2a6416d8031152a2a2c028803b0776125c185805b0372017c0f540318062001400c8a8b007605ec2da8ca51d4238343068e21185e052433281610ca622ac0138d33051e00a46e788bd02260de41ba8e8f1532083c10681ff1a0e0a1c54b80190bd60f644cd85410772152c65c805911321b5425180010afe03246e28069042219cc0fd4031887a0a1c54b85eb1162266c50c819914ce29ac4bc89711462052c36d8a570bf100760138367152e0064196813f003a0e442d0803b03fe083410782870d160304018839500021b5402c857080632a5c02e8287087a17ac458899b0ee2) (q (ReplayFast.packedGroup 6 0x18f412182d5129e0aa413b87b280e339344a0813f076e3b0417682e71c4233c431e83cd0786253c16a85f30de201c44a78e8f09ca138425a8a8d1972017c38485ad19f60e346e78a9706e20a0406485b502f61f6c0a3829f06322a9407d80f1020a127c6228c3106ca036c1e78d070e26059c09687030946075403d87d306f60d8c45e80bd02d901c654581f7048601c416d40d1805a2a6c5378a8d151e2a5c060831b0502035c068407f930a28a420640159536085c6888a8f07b2306c5468cf104ba1f4c549802d01822a5c53787871c4218f421e85b506a6186432a8dcf069a0c6c1408cb9041e01fc41f87e51d1e17cc06880d710221c3438782db0dee04cc0ed80150cdd035e546817b0b6a0f644148cb918360f8c3eb8365186203841e940d19d82161c706852f1c2a07ec71581cf003612a46dd8294818b3a846e2852f0dd607c41fc84d507aa16741014085887e0212060c527153502fe3798a2b106a1b1c1a988d50e8e0bfc30b857b0da21cf439840bb952a294444440439d423a5c7528ebb096e010a04fca97152a260c03c88f7013d028654686f30d7a1b743af82870a7605ba04fc191152902461fa82e480cb2a5452888ff0bed018e44d86c880c32a541118a510b3e0b2c453402d9536149c0168a9680b70e3409b809e8083260c54785d50dca247c04181f8805b2a54548802d0eae2a62016cc1b096a33c40b0802d151a32e402f85ad03762a4454783d919f632940278a8b0b6a1c0c47881d515362a5402088f7152610f47608e4d11f20d6c1ea8e0b1d4205ec1db8e2107920f341e1837b0526133402d8a931536388454a83d5099a0edc1e48dcf151610f4760817d151e2a443c38061000a083c10680bf153101865488a8f0f0e2a4c1db83c91b9e0f0c1e68a9b1c420a042e28a8b02f610f47608e4d152a0f542ea8e0b1d4222940a383bf05aa0194747831901ae0f6c1fc86f10175016e69982b9042a16941bc8d0704c60c6412e83f90afe3a446e285e5018101065488a9500821d5c54c4041805a2a3454a8a8f0baa2a4454d8a8b0082260c2c3823103fe0a042e28a991136294404884ff1116184c041404195362a2c0168a8d152610f47608e4d183612d467881611972017c2d681bb15222a3c1ec8cfb0b6a3294027870311e2075454a83d51c160104002820f041a00a43458293018a373c54c8e8f1b76005a020c02d151a2a3c54a82810b8a2a2c2ea8a910a761e1c07c8a9910e60ad444d8a510d26167c11d86a1059a0bd4097402d952a2a440168757153100b654a8a8f005a294454c402d952a00b447b80a115262a6c1ad83b70792373c7268b551c1634cc60d84b519e205845478a8b0ca6181465281c3051e33ec3b5802905260f542ea8a991d1e36ec00b8ec107ea062424182eb08ee1c141c18040805b2a3c54a802d14a22a62019c059125100b65478a95152201840ff802d10562a62016ca9b01420184106820f1c1634cc60d84b519e205845478a951516194c3028ca503860a3c67d876b00520a4c2ea8a911532226c363802d13060d4c4588613044a027c0ad84c2805b36ec7478a9915162a541ea8e0b15362a4c726868b00c603146e780171d820fd4241832d093201041c282b7077a1c142138357044e088c019802d00b60c2c0d188f5068e081c15e40179c421b842678ea104ea005c1fc40c58056089c4334061952a02845458a8f152214ec143828100c21b3429c878b1532029651d889b01a101866528c1b01422a2c54a853b050232dc02782871c1634cc25a8cf102c22a3c54d86530c0a070c1478cfb0ed600a41498a3b07aa2a441ec85d515262a64747889b0d8e167c6dd86e11b8601844c183530c2608940ad888680c3133c6dd853b050a09cc6838d331d42393426a8e21062e1d0440c84df014a3b041fa82e503120bac6e7825100c61ba41318e1506320182052ce21099e1354750801f07f2385422f84a30401028654a8a9101421d5c54c40a1951e2a540508a511531028654d8a950b0e2a445478787152602841ad88cb105223e407c85d5089a2a6415f8a3b062a1b2453482f1090e202a050ca95151e02845288a9881432a6c0508a91152a13141258a8f0f0e1754414844d07b6035c54582bf0e0e161c42680f914762a4c1078245041a08d434581bd018a2a4c4c489870e0a10dc113877502fa0292062c21910da043c3b685dd0eba115c062835107921fea052c6ed08ad02865478a950142294454c40a1952a2a44262824b151e1e1c41485d507b6035c54582bf0b0e213438380f914762a6c54980a115262a6c5478a91152a175422687ef07b61bc46788c1b194a070c67d84b502c216b454583d507b2382c1de8989130e36ec167898b086e373c6838713014a3b0408a843d090a1f242b18752814b1fe44468c1b194a070c67d8d1115262a6c71084b502c216b40dd81d109920a4c2668a8b1c9a3a8413a87d30946013c65b828102f6004c0a383bf06a2098c1e683c306320482050c86d021e1774050875d08ae03140be80130ff6089c46540a18142029215fca6d057d0cb60c4881a86531a843a840bf9536089c6dd8dc31bae20a454a85d510e61a84528840702ae2a4c34583290736160c1da84f1017d0ca654a85d510520f5470588730d420ca447b8e4d01810ca64148a950baa1134203834f1236) (ReplayFast.packedGroup 6 0x13675081cf09b6006c1a584a903920a241488eb9103222fc71b8e390e020692023ca9b00422a3c0098a93005a008c54b83531322008c4588a8f041a083c1a6868b02fa00d41c6403d9b86375c00b84d50e02053c00f403589e6009600082a9015e0b12011c20d041e1a2c09f4021802628ec060802d15362a4c0108a8f004a0c6c011802d004a34cc54783d9183612d401080cd0e12030454d8a9300a214ec13982851a0e194c0ba860519e233ec3b58029007a00940608a9b005a2a4c29d827300a200d41fa848303120a3427b83f5069a0bac23b81b9021500d60608a9b005a2a4c32a8034807b39344a08093069a3b0454b8e211b9e02f41db88bd0786041c0798e8f063230c4622846f0189008e54581f7007a2a5c18d86c706a6220405c8022807b25041a68327107e1a1c16d40239476052436980a105b6008a01ac0251a66306c25a8021019a1c2454780c1153600b400986530c0a05d45498cf119f61dac0148a971b76370c38f81131a0e373c1ec8dd7196e0c6c1a98881194a013c09e813103e23b0429d828504e60a1c0288a3b069a229441f84e1063e3a3c7108035196e306c0278dcf1b763b041ec8a3b1d4220c441d87a7030219e406e8a6b18620504043857f052a385c0fd8e2b039e006c26d84a9069638340e483d503e500d601a815b1136224c4948e0d05fa1ccc70a8c31199a021201ace21196e306c0278dcf1b760d4c4c88ec119e20f6451d867901ba1e8c4b88c31010e15fc14a8e1703f638ac0e7801b0952383403c85d5014a1d4c36687d10ae900965478c1b096a0084066870906e2004c51d80c1005a2a6c7508a9310521c1c3c3884d05e639344a0813f069a0eb432a8ec105de2a5c7108cf10c7a20fc3a18dcf0f461a5415f8cfb0b5a19cc2f983eb14d23a3c37881331b7622440e8826b0992121c08c81570542242c706829307f222343fc871280472a5c37b812f0266178c1a14021802628ec060802d15360a040108281002628ec060802d15362a4c028817b151e14ec4148a970f0e213431e82f3057e2504049831b028e0d341d68695114a20fc1db8743104629a427085f3079a0f0c55281430046224c44881330aa6029c17880a304b61b22011ca9704d62364195874903b100865458a2b0de62a3c0fb88350d8205bc39b873f0e7600845478a3b15262a5c31e82f3121a024c448831b069a0eb447340218636093c2cc8193031e287410589af05b622940eb8942802b07dc16d8a8b106a0ac43608a2b0be6251420c895f0266037c4498a050139004e5488013151e2a3414080c1005a2a6c549803515262a6c01680c1151a2a5c1408a8f0b8a0c6c0098021151e0f640608a8d0502171454d802d06362a4c32a83ad069a004c064817d02f614ec46e84f303fe08341c68a970d160aa404782770e860d4c1d281b90d460f3400a89270046299c535897912ce25c4495837d0bfa055c0418659090e049401e4023983612d45468cb900be1c2454d82170dae004c14080c10a7622ac549802d0caa34cc54781750ed600a405e817b1c422a5c064834d063623740be84f3071a023c1d68743041a1a2c0dc83a5079a00541b28167099a01443df831904ee0aa40008dcf117a341c67882b9087a008c65280b3036606a41ca89b105b61c9c14f86130efd008e54d802d069a030418d8a93075a2a5c3a180150caa373c60d825d0afe371429786eb15262a6c0608a8d02f6388454b843d1d8216d4064828119723a841b2892702ce1bec18b80231836385470b8e0d023623dc0df8c30804738ac45f820509b60d2c0e4828905223ae440c8e8e80430d4c54581f705b628ac360802112e200940ff82b1008e064c0268669053e00fc35584150df2008a023c20f03fe2a2c1c684f30002023c09786010d460a6c495813302460444207402195161b0451581f706a60b6c54682810b8a2a6c54986330c4a21dc3ab81ff056200840268669053e05cc01f815d082a08dc0114021953607fc5458a2b151a07dc16d86250c661b04549802d075a0d341c6800105520e5409784d9054e05bc14e803f02a605744af83070042077201ac13f05da0b9c1c687c70a761a7454581f7027228ac16d802595161b0414085c5069a20fc3e386e5022e10640cb81a680471e0c3bd8368802b1a8c546817b05022b8c21d81df0fb6116a009ca9115362a4c01680c10caa0d3454788291d42306c1ec878700e2011c60d84b5151a32e402f8709151e194c6838a970b0e38341a98a6f0f0e2a6c549802d01820c6c1b8843d042e1c4c0ea837b0526004c65286450faa212c01a89af0369004e5498a9b005a03045468a8f152e29bc3c3817b1c42085c6888cf100a205f421e80c90b0e38341a983d90caa373c1d6834d0636306c12e87d306f207c400a84f30026083411a838d0d160004154827703d206e40b283cd07c6249c012802305aa13843ed8e8f023a17cc18f80d080272a6c5468a9302fa005427982171a222a3c1ec8c1b19e209743e9802d01822a5c3c3817b1c4218f421e83530caa373c1a6831b10520a041df895b04723a3c37880d10e1a1c3c0b286d90002224c09680b7002605642d381a103b9011e5478a8d152e0d4c2c38a6f152600b41d68a9b069a030418d8829151607dc51586c10dfa195c16d84b3082205bc1fa82eb032a00fc02381530cd2)))) (q (q (ReplayFast.packedGroup 6 0x81400a87171c5611ac1c3827f01f2226c1084041951217ac2b888d10f0100e654a8983000a2a243068a9711621e42018c5271535009e54684b1000a2a243068eb11d6616dc4f482d108020fc4143885d10920164365822f07ca079c2608985028100965468a8912c2059c03b86cb004a0a1c3448400804b1c0408182090071005624984df00fe051414480e3004d0046002801110d22a5a008ca9b012a0d340088a930426004404a8a9b069a0fd40028a8915260bac2918a8d087a2a2c547883515320eb41d0847d0f3a2a5c2f5809903fe00f460d84b50cf630bc181870906e2328c02f8cf11a0e155412f81c5004a1d5c70683d90fa60de471080711d1e32e46e78ea10c1a0d4c30a88b10062078416d8d33002a01042bf8a47149a08ac2398343025e0e546dd82c9053601bc0f684a90de204cc18b8e2b116e078c44881cf10320f14021842b02a2252c1594099951620d454c8013107e256c2e785c905b619244af80f501ee102204ac005012a21a454b409580222a3454a8a9b152610f4545875715310046002801110d22a5a049ce2b073e1d0440c80fd00fe07241448085004e1abc14585b081230b4c0f78a88811f06bc1c08dc50359009e75d8026810f3ae414c40859d72009a041cdc50e3d01fe760834a80f7132c1ba407185260dd2036c8ed0999017e16e86d680bb13b436b405b8eb60992027c5d1152d0136533807e808f1494048403d85622a3a019c84d10b5007e0f580948037149c32a400f82fe2a3a006c00f001900265358008802f28b40364011800a30bc544867b183632e41e78a8d151e0f640088cf1005a1f4c3cc8d0680232a5c00d8a8f1d82005c60d84b5000a30bc544867b06061c2465c83cf0aa21b5c54783d919e200b44788371004a02f454b899b1536006c2938e4d1d823a84549821f0c1604d442787870796164c008834d03160b9c176894f05aa2a6474786730be614441f58e2107f20de470680b1049100460028a9b00222a6200bca991c9a388460d84b5000a30bc544867b06061c2465c83cf0aa21b5c1ec8cf1005a23c41b88025017a00cc0f88a9b1a66149c6e78ea115263a3c26a801f002e38341ea875707f2329413f8eb11d6616dc22f852f08c2385c34682c0802f2a6c2938e8f183612d40028c2f151219ec181870919720f3c2a886d7005a23c41b88025017a373c5498dbb002d00b61818cb9079e15440168a8c80232a2430583cb0b2617ac427841b057e2a541528787043e20a42ea899b1136294400882d90422144411186b914d22244442859f0f6a0c4c1ad848712b20ef418888e28067373c60d84b5185e2a2433d83030e1232e41e785510dae34cc30288bd06f204c4706852f0eae09fa012c1d506f5006e54c8005151218344cb81e1003607fc54d802515ea341c6e78c1b096a30bc33d83030e1232e41e785510dae22ac6888a8f07b233c454681eb0fa60dc40ea837b017a2a5c0188041006638341bc803d1a6615fc2978e1503f607c47108e2b19e23b046e78a931d1e36ec0264041951e2a2438886730bde09041588849107609a201eca8f06a62a242f580311162265c3068a6f1052213c133874f0a26106c13d8985067900ce54788f714a220ac11187e1048219da00dc02515360d3460d84b5000a30bc544867b06061c246788a9b151e2a5c019803d1a660a3c65c83cf0aa21b5c302837b00822a2c3ab8e0d05260f6465183350fce0de40f8835303ee0b6c360883514563b0441f8013022e173c2ad801a80832a6c012834d183612d40028c2f151219ec181870919720f3c2a886d706e22a342da8a8f19e21c0c04581d506f62a5c019817b006a383414983d9153600f469987e706f207c41a985eb006218344cb81e11d8220fc00d8ca508fa28ac06186b3106a1b0416d81170832173c09980d913be27940eb85f906861f340a5401b9c423a3c60d8005185e2a2433d830319720f3c2a887031a661f9c6e783810a5e38540fd8e2b039e006c254811b1a0d00f61a988b1151229bc1088169109e1e1c3a789030a1220fc04c4035800a2a242c3889b0baa29441a9824f0f4e01741f040338a4e2a6a016c7030cda0cd2012c005151218344cb81e1152a260c01281ff151e29444158a9711ee222a012ca9b000a2a24306899711622a54293898303c22a3454780650baa29443ab8a8b02f62a5c13388f7105e167c44580410be618240eb805d04ad008e54a8a510baa260c4b8842504321e9c02040099472002200bc6e1002e162401e4005800a2a62010ca971322160454880b70266224c0eb822c802720fc37240059522004c0168a9b152600840ff8a8f004622c402f802d00262a6c0108a8f1526008c458820d041e28ec4508a9713220d4c00283f50442009409b818d006606c2012c38d04160092002cc1b096a2a6c0108cf102c22a3c1ec8d07131e004c549802d00460bcc6998605114206ec0ea837b11622a5c1a98881000a02f46e78dbb0ff2370c6eb8ca5008e32dc027813d026207c47108ec113220144106820f01820d341d6868b074a06e41e6805b030e00d4373405b8b4a0c640388a9b041e0834549868b005a0d34547802306a6264417988b11136175452886c900b6165415483fb058901c67068e1503f638ac0268e8e80bf2a2c0fb8a2b0de620d40bb81e5056204cc54b835304c9) (ReplayFast.packedGroup 6 0x2a6c5458a91152e11d4114801515310126360882700e901165448541008a165c4bb892880872a5447b8a5115161b0441a8042808b21e45444043952a260c1aa888a80431ca40104041951200ec13083bb126a02040b8823f01cd00de5468a3b0f462d04054402d9456204c26382da8047265400c8a8d10b2002436086f30d8e0bf408480370b2e05240168845112604cc53385070c0e0e640fa82970b7e0c0452387150dc900563798a2b03ca20d41a98015001207dc15380230276016c323864f0eca1d84099855f02a900fe040817101da039a01ec991113d00e6385867102b500ae015838e806b0ffc1938a98802f23743d0400f82922a3451d8a95002e00243798079132223dc01a82870956003c2ba81330c521f3410e83de801f211c379800f02ee1f2c3e68a27074500d654a8079132223dc54686dd0aea04cc3148a570ba60874112814d12fa1f44136402984a600a2018c019151a09840c4847f04a61472016ca8d10b20612014c51d04a1005641d8014801706ac005402786122a52012c2ed0735008e360816e803f2a54528859f15161bcc54a8a89106a1b0400f82a7015a05bc2f08681087226244c3863701d21d94231827d133e2a9a00fca8b14561bcc3d74005951628ac0024015949a0132001c0031521001654584290ad604ca001ca9b152600c400a800301a6001454c4011951615f42bd8835152a1b1c09d821b00c100160188a9b002a0fd454a801115260b943ab8a8a80072a64549801115362a5c0018005006200541fa82e5003b2a3c544860d03821644545885906a620d436382db02760242001ca991526004419c801500622a6c1fa8a8d072e2a2c01a87571c1a2a5c60d8005151219ec617830305c62a3c30a86e306a634cc1ec80231a0e32e4678801f0afe009c235860d132a07fc10682df071a04dc41a803d1c4238ac750879d145617ac01284b50e12328c02f8371115607540148083111a00b474781fb039e136c16d8053041e21bc23d8481032a0eb41a6804105f20e9411e8039078200fc40c86ad1b76021c50a86f9092a1bdc144855b003a073475a84a90b62078c3bc800304e20a7a01ac00515120054549803100222a6c1fa8a8d072e008c54b89950bd62a2c547879d03ee0d3404c4023802a2a4c018801115360fd4546839715162a543ab8a98802b00c45498011153600540228035152e00140118a9900862a3a011c02315310116170818a80872a242f587b90d0a183442c841b0012019c1a986c7017e0b6c0488a6712461ea2016ce2100f5009e6dd8386804b2a247588eb30b6e19cc4f482d1012e0fc2011cc1b096a0014544867b185e0c0c38480251946017c1b88035151e1854699860503aa07dc54b835305b61b0441a83d9145632e454689950c1a17ac54980111536005416f803106723a8417083ad069a01040118cf10eae38840168e0d0fce00a4013820f071a341c34e80450e6a097c01f857f054e105404183950df2223445c86f700e2156c047846b03f638ac0218a890b6e0f94168809b07e1010e01c820509b601fc0e48289010a206474740278eae1b0441a834d004607dc1a982db1512185451589950c1a17ac452883f0026139427086b312be2514324841902d6240c15b80f501be0db4204842d032e25541b98a5910c601245528027080100e654489950c1a22fc0f08102804f050c2fc4025800a32e40cc8c1b151219ec6178303096a1c2454685b500ba0dc401a80110062005454b85eb132a18340bd8057151e1854699860503aa0f6454984b1004a2a6c02883391d4201040468cf11c4200a46838a991d1e097c01387570afe38340418915111a0c5c0e784db00fe07241448085103222fc715846b1b760e1a01aca9300222a6c00a8031006a0b840c54035806a2a6400a803115362a3c54b8353000a2a242f587b90d0a183442c841b0012019c169834d132a1b1c364875b05b6016c36c82d10abe147436686bf107e229431f869f14ce248c21084330ed203d452b8408806b2a6c00a834d152e001454489950c1a306c25a867b185e0c0c3848ca500be072c5498a8b00a217ac00882df00620ce41b88ea1151a32e425885b502f6012c1a28057129e0e340128a8f19e20b541ec808b035e2a6474781d5005200e4699827f01063884683804100da023c0138163062e073c26d807f03920a240428819117e38ac23580351c19010614184fb078e071a01cca8f06a62a24427804f0f0e217c31e807300d626bc45c85f306d1008e54785cf007a07fc0094015800a00544348a96802b2a6454a80150eae2a2a00ac015000a32e40cc8a8d1c162a540188a9300220ce460d84b5151219ec61783030e120dc475085b500ba2a5c1ea80231c9a38845478cf10eae0f64308802d194a23c46dd81af03aa1a943708915062e1d041028041152a2a5c0028015002229b401c404184fe0e1c23580931d1d00e6544860b0bd6213c20d80f9055601041e5868514ae233446b86970e9e14fa011ca93002200145448a9500622a6c306898312e205ec0258a8f14a2067c161838d0045005654c801515161d5c54a40159532001465c819918362a2433d8c2f060612d43848a8d0b6a017454a8039152e0f547268e0b1526004419c83711d4238845478cf10eae0f640168ca511e236ec0d781d50dc21a940bc83170e82)) (q (ReplayFast.packedGroup 6 0x17542a182a103a6005c39685950651001e00c8a8d00022a5c4618a9300322a3451d832500021c1c54b800700162a54548884d0f460afc3c383b3004a254c41082e70e861754004882901f2253c16a84c50ea6113444887c9103a031c2438a690a01002e5498019151a00043838325075e1d0c006800504c22a6c0058a91006e0afc3c3853d0076152410983bf01e620a4073816b153218f434a8157026629a4243800e80172a343838a3b1512002c0db88571086187c40f861b01960932006c53d1536200400c8a8d000200141308183048a2a4454983af00761a2c4348171010203ba003c00100322a341798a9080032a6c002826100322a3454880010e16147c119820d041e004c1138a97000e0064546870b147622c41c9802f00b224a444b400795262a5c1d9868b001a001c1ce85eb02022a22003c26104a60ecc345800d000e0e72009ca9715262a6c00c8a8d0002147c107820d000a098438582331522091c2a48045020200341a98038800300645488a9b151a0014130800106b60d341ac8357152e1e8449a86e70e7200a40098a98802f2a3451d8457152a2a5c3d185a30446229c0998129024e0b1c07580b514b20c32009c137153608340ff8a95152e0064546889b14a206c42f485cd15260a1c54a8a9b000a006454683b30d161bb40068015002622c4003839c80272a3451d8457152a2a5c3d185a3044608943a988a70252049c157812b01ca09ba003c10104f100060008a97064a2a4454d800504c200645468a93076615244108743006619f412a868b0272001c54a800900c62a62004c019152e00dc54d8a8d14761654067811f114e191c318815e800f1a2c01d83b3007e21a2000ca97000225c400c83251522264401b8a8d147600742f38a988003004c00c832515222a5c4c88037008a2a6c5468a3b000a098454983b3007600740008539003e18a400383fb112a005c54c8009041e00fc174804c80130ff427982470d1621d2003c019151a28ec1928a91152e264401b80130002007c3148539003a2a4c0228a9b000a24bc301822b041a083c123868b00422a642f3804d09c22a4c0028a9b00a2006454b8045048e0f341e1868b07660aa40048489000d00862bb8875002d007e54b8a8d0a7226441168020800300641928a91152e264401b801d000a2a4c01d83b30026011454d8a8d147609840ff878b072209540c3800107fe225445284f305aa00fc54c8a95101e1b24026807d0e510006002826103fe0954548878b00320c9454b8991006e0074549803b0766004c0228a9b151a24bc000803f152a00f436680a515310006002826103fe095433e8a9300760ecc4c88019152201141928a8d147624d4123868b000203cc0eb8a9901ce16542f3816b12ce24fc162401d800a2a4c01d83b300322a4454b80451536062429585bd05f607f4018820d041e0e9408086d50552027c54c401380320c945468a3b000a0a1c2de801312e2179c54c4013953600645468a91000a00cc10681ff050e237400b85bd108e002600c8325152e264401b8a8d0012011454d8a3b000a098454983b300761a2c54c85e707f6299c0098a93152e264427c862705521a8c187892b11c623cc13485da80272a5437a8034801f224440e400b951a2a24429810c800b2a64005801915162a34379808900fa01dc002400b8026003c54d800b15260b84190882106b62a5c00c8a8d003e2a62009c01915162a3454b800f0de6010c54c40118c3a25e4489400f801600445498a9115160ebc00582e1153612845448019151a2a5c42c8067001e00b454c40118d4e2a6a007c00b05ee2a4454b8019151a2a2c3798a9315360fd40078a9500222a4c0078a9700322a3454586f300862a62008c82106420f441ad835906ae2a24242869b10b217ac54c8a2b0d82294420b82230542102c35180ff0c52192c099855f02ba174c024830500d207fc128400f80162a5c5488a9b07660bdc00c8a8d0d4e128400e8a9880172a6c007800b041a083c3458a9280172a640058a8b0fb2006454686f315222a5c00980110d55003e0098a8b15222a6c00781ff1532006454686f314760f7454a8a51029a04cc549801580f20ecc410839d06b60052007c00f1531005624287c8801f002c54587d900322a343798a3b15220f740098a9515362a4c1d9800f151628ac00c8a8d0de60ffc35d400f801e20841ce835b090a1f2406a8132801f2a5c00c8a8b001d004e54c8a9b002a004c106820f0d162a4a009c019151a2a2c3798a911536002c1a686c10fb21aac3278012802b2a6454d8019151a2a4454b8795002a2a2a022ca8d14762a2431c8044804712144c883d080172a2c548800b004500d647b8a51009a179a011c7571531002e5498e2100322a3454586f314762a441ee8a9707d6383465b8ca30d520ab40d5804b15362a5432983d919e2341c2aa88f107ce008c618889909461f4c1bc8317001607541bd8915063600d41a68ea100a62a4454b804f1531014e72685490e8224bc1028a991d1e0c9c40c89af09be01fc0e48289010a19cc11681f703ad013e00c8a8b002a2a32011ca9315162a540118019151a0c6c42b8893075e0d343a188590de628ec2cb85050c7200d42a48025125e08b43c583228047008c54c404d952a088c4b382250546174c33b404b95260064546819b033a) (q (ReplayFast.packedGroup 4 0xb841ad8223004e1b243c28591001a0e2a007ca89064229bc33c400d95321c1c537867880170004005855707662a4a005c007152200641798a8c801300645468007109a2a42003c007153600040068559041e08345488a9900122a5c002826100322a3454983b30baa002c1ad8357044e1b9c0158137005e094c02c800f1512159c0e081b112d202ea007c39d090a0962003ca99000e2a5a006ca9100122a6c00282610e56002c54c8007152d002e54c8a97000200645468a93076612b42ab8a8900ce159c03286c880132a5c54a8a99000f2a440008a9b0d4e0d340028019151a2a4c01d82e1003602ac5448067090a17ac02382df0082083c1c686e7005e015418e8011092e1b12000c019151a000454b88c300322a340008a91109a001454d800706ae0d64373834d152a2a5c1ad87071476098400482ef05ae22c445788b5073a2a4c24280150baa002c0a4858f0576115c3678773059a06f422a824b1532201c52886e480172a4400c8a97151a1e1c2a181d3065100260048a9b0002001c00c8a91152e2a3451d884d0e0e1e8c1a68a9506b6002c5288a9880172a542ea82230aca2a643c38019151a1a5444288090ea50026549800515360004003801915222a5c5468a3b109a1c1c3d1834d152a088c3c3835b00760bac01180150906) (ReplayFast.packedGroup 2 0x151e000c000852715350006002800115262a6c023800700322a343838a99001e00140008a931536011c1d9800b069a2a542ea8a9700322a3400388c315220024008858b15260b8400685fa80230d3454a8a97054a2a643638a93008e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4084000009000000000002000000000000090084000000850000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4084000009000000000002000000000000090084000000850000004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4084000009000000000002000000000000090084000000850000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 52, 54, 59, 86, 91, 100, 103, 157, 204, 207, 230, 235, 242] 0x4084000009000000000002000000000000090084000000850000004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 27 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
