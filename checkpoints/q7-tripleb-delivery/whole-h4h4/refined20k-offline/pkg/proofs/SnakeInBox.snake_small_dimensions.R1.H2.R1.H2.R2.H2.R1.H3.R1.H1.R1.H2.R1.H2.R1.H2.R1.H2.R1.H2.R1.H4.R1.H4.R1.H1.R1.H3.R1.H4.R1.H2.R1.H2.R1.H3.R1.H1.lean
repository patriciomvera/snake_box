import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1c234467891)) (.fork (leaf 0x1b617c2d84b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0xee19c1b827)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1e61ec39853) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xd2d9e33a)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1c237c6789f)) (.fork (leaf 0x1ce19c23827) (leaf 0x11f637270))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xb2d5e2ba)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x14624c41803) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xe615429843) (leaf 0x12a8a4)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x10915f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ee1dc33837) (leaf 0x146685286))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xe05b924c)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1d239c63867)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xc357f2fc)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1a228448889) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xfbdf025c)) (leaf 0x1a23346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(prev h 0 6 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(bitC h 46 0 4 (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 13 6 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b635c69893)) (.fork (leaf 0xfa1742d84d) (leaf 0x10d613266))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0xee19c2b847)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1121ef)) (.fork (leaf 0x1ea1d439835) (leaf 0x14167b284))) (.fork (.fork (leaf 0xb212423809) (leaf 0x12589a)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1da3a4728a5)) (.fork (leaf 0xf61bc3686b) (leaf 0x126e46274))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xbbd702de)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x19a2b44688b) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xf3de0258)) (leaf 0x19e3346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1c23746d8cd)) (.fork (leaf 0xee1a433863) (leaf 0x11762744c))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1be35c678c7)) (leaf 0x1c22844e899))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1fa3d4728b5)) (.fork (leaf 0xf61cc3585b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xc214426849) (leaf 0xe65c5250)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1d239464869)) (.fork (leaf 0x108a0f) (leaf 0x13f84e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xcad8e240)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x13a2540e815)) (.fork (leaf 0x16e2644b893) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1308b0)) (leaf 0x1de37c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(prev h 3 3 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 19 3 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 15 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 7 5 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 103 [99, 111, 119] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ae35469893)) (.fork (leaf 0x1b616c2581b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x7a0ec1a833)) (.fork (leaf 0x17a2744681d) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1e23bc758cf)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13d673282))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xd65a5348)) (leaf 0x17e2f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xe21a433849) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0xb6d66234)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x10ea1b)) (.fork (leaf 0x1922a444809) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x12b8a6)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xe61ac33863) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x17a2ec568ab)) (leaf 0x1822844f899))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fa3d4798e5)) (.fork (leaf 0xfa1ec3583b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xe35bf24e)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xfa1b42682d) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xc758723e)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x19222424809)) (.fork (leaf 0x16a2744a893) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xfedf625e)) (leaf 0x1da3746684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 10 7 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(inc h 1 7 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 22 4 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ea35469855)) (.fork (leaf 0x1ba1742a81d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0xee1cc33863)) (.fork (leaf 0x1be2fc4f897) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ee3d479873)) (.fork (leaf 0xee1cc33857) (leaf 0x1438d6))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xdd5b324a)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1d61ec3786b) (leaf 0x13c848))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xbfd782ee)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x6704e)) (.fork (leaf 0x19e27c4788b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xf7de825a)) (leaf 0x1d636c678cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1ce1bc33863) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ba36c6a8d3)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x129822)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1d632c5586b)) (.fork (leaf 0x1e61ec3a873) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xced96242)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1422644b889) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x103e00260)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 4 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 20 4 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 8 6 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 23 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1a233c48851)) (.fork (leaf 0x1b616c2984b) (leaf 0x10960b264))) (.fork (.fork (leaf 0x760d419823) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ba2844e81d) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13be70280))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xd4da2246)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1be36c6789f)) (.fork (leaf 0x398370680ce18823026) (leaf 0x12163b272))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xb4d62234)) (leaf 0x10d1a7))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1141f7)) (.fork (leaf 0x15224444809) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xee5d5254)) (leaf 0x1ce33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1021842e859) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1be35c4f897)) (leaf 0x14227c4e891))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xfa1ec3986b) (leaf 0x147e88288))) (.fork (.fork (leaf 0xda14426845) (leaf 0x12781e)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xfa1b43582d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x11f80e)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x18620c21803)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xfcdf23e2)) (leaf 0x1a23344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 1 3 (by decide))⟩,(bitC h 18 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 17 6 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 21 7 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1e636c698c3)) (.fork (leaf 0xfa1742a84d) (leaf 0x10e615266))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xee1cc2b853)) (.fork (leaf 0x14227c4781f) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x2023c4778d1)) (.fork (leaf 0xf21dc39837) (leaf 0x14267d284))) (.fork (.fork (leaf 0xd212422809) (leaf 0xdc5b124a)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1da394628a5)) (.fork (leaf 0x1d61b43582b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xbdd742e6)) (leaf 0x15a2ac4682d))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x87)) (.fork (leaf 0x10f18d) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xf5de4258)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xde1a433847) (leaf 0x13783e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ba36c668cb)) (leaf 0x15629c51883))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f23dc798b7)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xe75c7250)) (leaf 0x1ca31461845)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1da3ac658ab)) (.fork (leaf 0xee1d439863) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x121892)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ae27c4b893) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x102dfe260)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 3 7 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(forced h 2 1 (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 19 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 15 6 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 23 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e6354698c3)) (.fork (leaf 0xc21742d81d) (leaf 0x1338b6))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1722d41c835)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1de3ac7386f)) (.fork (leaf 0xf21d439835) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xd85a9248)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x2023846e8d1)) (.fork (leaf 0x1d21e434867) (leaf 0x125643274))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xb8d6a236)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x2023f46e8bd)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xf1ddc256)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xe619c31823) (leaf 0x13683c))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x17e2ec5b8b3)) (leaf 0x1c22844f891))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ea3cc72875)) (.fork (leaf 0xfe1ec3983b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xe45c1380)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x1d239c728a9)) (.fork (leaf 0xde1ac3382f) (leaf 0x13466127c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x120810)) (leaf 0x17a2d452835))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xda1341680d)) (.fork (leaf 0x16a2744c895) (leaf 0x14e86c))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xffdf825e)) (leaf 0x1a233c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 11 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 2 4 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 18 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 14 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 22 6 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1be35c698c7)) (.fork (leaf 0xbe16c2b81f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x720d412815) (leaf 0x2023f44087d)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ee3cc698b3)) (.fork (leaf 0xfe1dc33837) (leaf 0x145683286))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xdf5b724c)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1de3a473867)) (.fork (leaf 0x1d61ac3182b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x11e80c)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x610a212422843084)) (.fork (leaf 0x12223c46889) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x12e8ac)) (leaf 0x1d636c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1fa3746689d)) (.fork (leaf 0x1ce19c31847) (leaf 0x1388c0))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xb0d5a2b2)) (leaf 0x3482d0560a814a28842024))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x20220438841) (leaf 0x14785e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xea5cd252)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xd0d9a244)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x7a0d416825)) (.fork (leaf 0x1b22844c889) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x105603262)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 0 2 (by decide))⟩,(low h 82 [81, 84, 86, 90, 66, 18] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 16 5 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 24 3 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e234467891)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x1328b4))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1e61cc31853) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x123896)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x139842))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x11a804)) (leaf 0x34c3985b0ae15029c43026))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x18628c41803) (leaf 0x148860))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xed5d3254)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1b235c4c859)) (.fork (leaf 0x10c15f) (leaf 0x1358ba))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1ba3544e895)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1021e43a869) (leaf 0x144858))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xe0dba24c)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ee39c63867)) (.fork (leaf 0xe21b43582d) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xc4581300)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x12620c09803)) (.fork (leaf 0x1a625449883) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xfc5f13e0)) (leaf 0x1ba3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 83 [84, 87, 91, 67, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 17 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1e635c698c3)) (.fork (leaf 0xc21742a84d) (leaf 0x10de14266))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0xb215c2a853)) (.fork (leaf 0x17e2844f88f) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x114a27)) (.fork (leaf 0xfa1d42a835) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xa212422809) (leaf 0xdbdb024a)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1d61b435863) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xbcd722e2)) (leaf 0x1d62ec5582b))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x85)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xf4de2258)) (leaf 0x1d6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xd219c31827) (leaf 0x11862926c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ee39c6b8c7)) (leaf 0x1c22844e891))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f23dc798e7)) (.fork (leaf 0xf61cc2d83b) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xe6dc6250)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1de3b4758ab)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13666527e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xcbd9031e)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1025fd260)) (leaf 0x1de33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 12 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(prev h 3 5 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 19 5 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 15 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 7 7 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 23 4 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xce12423843) (leaf 0x124898)) (leaf 0x17a2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1be33c4f85f)) (.fork (leaf 0xf21a433849) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xb7d68236)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x2023f47a8dd)) (.fork (leaf 0x15623445883) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xf0dda256)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xd619c31823) (leaf 0x11562326a))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x17a2ec5a8b3)) (leaf 0x14227c4c821))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ea3cc728d5)) (.fork (leaf 0xfe1ec3986b) (leaf 0x14968b514))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xe3dc037e)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1f23a4738e5)) (.fork (leaf 0xe21bc3582f) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xc7d8830e)) (leaf 0x3642e85b0b416628849032))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0xba1340e80d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xff5f725e)) (leaf 0x1a233c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(inc h 2 2 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 18 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 14 6 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(prev h 6 6 (by decide))⟩,(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 22 5 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ea3544a855)) (.fork (leaf 0xc217c2b81f) (leaf 0x110619430))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x2023c440871)) (.fork (leaf 0x17e27c4781f) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ea3cc69873)) (.fork (leaf 0xee1cc2b837) (leaf 0x144e82286))) (.fork (.fork (leaf 0xd613425843) (leaf 0x12689c)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1d61ec35863) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xc0d7a2f2)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x79072)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xf8dea25a)) (leaf 0x1d633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1ce1dc33863) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1be36c6b8d3)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1021fc3d83f) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xe95cb252)) (leaf 0x10f1c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1e61d439863) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x122814)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1422741081d)) (.fork (leaf 0x1422644a889) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x131832)) (leaf 0x1c2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 20 6 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 16 3 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ae354698c3)) (.fork (leaf 0x1b616c2981b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1622b41882d)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x141852))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xd5da4246)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12263d272))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xb5d64234)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x2023e47a8e9)) (.fork (leaf 0x15226444809) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xeedd63aa)) (leaf 0x1111c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1be36c6985b)) (.fork (leaf 0x10218428821) (leaf 0x11462126a))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ea3945a8a5)) (leaf 0x1c22844f89d))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1f23d4798e5)) (.fork (leaf 0xfa1ec3983b) (leaf 0x148689510))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xe2dbe24e)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1da1b43584d) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xc658523e)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1322240c809)) (.fork (leaf 0x16a2644a893) (leaf 0x14d86a))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x12f8ae)) (leaf 0x1ba3346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 1 5 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 17 7 (by decide))⟩,(bitC h 34 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1b235469855)) (.fork (leaf 0x1ba1742a84d) (leaf 0x134838))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x20238440861)) (.fork (leaf 0x17e27c4b88f) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x2023c4748b1)) (.fork (leaf 0xfe1dc39867) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xd214424809) (leaf 0xdcdb224a)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xf61bc3584b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x11d88a)) (leaf 0x17a2b45288d))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x5702e)) (.fork (leaf 0x19e2444788b) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12d8aa)) (leaf 0x1b633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ba36c6689d)) (.fork (leaf 0xee1bc33863) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1be36c678cb)) (leaf 0x1ca2a4528a3))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f23dc738b7)) (.fork (leaf 0x10a17b) (leaf 0x14685c))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xe7dc8250)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1da3ac5586b)) (.fork (leaf 0xf61d439863) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xcdd94242)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x150870))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1035ff260)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 15 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 8 4 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 23 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b635c698c3)) (.fork (leaf 0xfa1742d855) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x20230440841)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0xfa1d439835) (leaf 0x1428d4))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xd95ab248)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1d21a433829) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xb9d6c236)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x15a2744688b) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xb215422815) (leaf 0x12c828)) (leaf 0x1b633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xe61ac31823) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1da394668c5)) (leaf 0x1822844f821))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f23d4728b5)) (.fork (leaf 0xfe1ec3583b) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1288a0)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x2342681d01e03806c0900a) (leaf 0x1e23a472869)) (.fork (leaf 0xfe1bc3382f) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xc9d8c240)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x7a0d40e815)) (.fork (leaf 0x1aa2d44e895) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1005f93f0)) (leaf 0x1de3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 11 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 2 6 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 29, 77] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 7 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 22 7 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ae34c63857)) (.fork (leaf 0xfe17c2b81f) (leaf 0x11161b434))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e634c59873)) (.fork (leaf 0xee19c2b837) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xdfdb824c)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1d61ec3582b) (leaf 0x12de54278))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xc2d7e23c)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x640a813024043084)) (.fork (leaf 0x1a224447889) (leaf 0x14c868))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xfb5ef25c)) (leaf 0x1ba3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1ce1dc37867) (leaf 0x11e635270))) (.fork (.fork (leaf 0x820e41b829) (leaf 0xb1d5c2b6)) (leaf 0x16e2a4538a3))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x14622c41803) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xeb5cf252)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1e23b4758e5)) (.fork (leaf 0xf61cc31833) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xc611421803) (leaf 0xd1d9c244)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ba2844e895) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x105e04406)) (leaf 0x1c2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 21 4 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(prev h 0 4 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 16 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(prev h 24 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1c234467851)) (.fork (leaf 0xf617c2d81b) (leaf 0x107607262))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x620bc1682b)) (.fork (leaf 0x1422744681d) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1e61ec39833) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x123816)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xb355f2bc)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x18624c41803) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xe615429813) (leaf 0xecdd2254)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1b235c64859)) (.fork (leaf 0x10aa13) (leaf 0x13583a))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x17a2d44e895)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x146685508))) (.fork (.fork (leaf 0xda13425845) (leaf 0xe05b9370)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ee3bc73867)) (.fork (leaf 0xe21b43584d) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xc3d802fe)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x11620c05803)) (.fork (leaf 0x340580a012223846010) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xfbdf03de)) (leaf 0x1da374688cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(prev h 0 7 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 17 3 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(prev h 21 5 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b635c69853)) (.fork (leaf 0xba16c2681d) (leaf 0x10d613424))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0xda1ac2684b)) (.fork (leaf 0x17e2844f897) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1131ef)) (.fork (leaf 0xf21d42a835) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xd212423809) (leaf 0xdb5af24a)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1d61bc3686b) (leaf 0x13b846))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xbc5712e0)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x5)) (.fork (leaf 0x19a2744888d) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xea15422815) (leaf 0xf45e1258)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c23746d89d)) (.fork (leaf 0xd219c31847) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1de39c678c7)) (leaf 0x1822844e891))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0xf61cc3583b) (leaf 0x14c691520))) (.fork (.fork (leaf 0xe214426849) (leaf 0xe65c5388)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x1d239454869)) (.fork (leaf 0x1021c437869) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xcb58f240)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xea1541a815)) (.fork (leaf 0x16e27c4c897) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x101dfc260)) (leaf 0x1be33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(bitC h 54 1 3 (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 12 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(prev h 3 4 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 19 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 15 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 7 6 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 23 3 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b6354698c3)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe60d419813) (leaf 0xea1cc1a833)) (.fork (leaf 0x1ba2744681d) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1e23bc738cf)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13de74282))) (.fork (.fork (leaf 0xae12423843) (leaf 0x124818)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1d21c434867) (leaf 0x13a844))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x11b806)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x110a1f)) (.fork (leaf 0x11e23445883) (leaf 0x159eac292))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xf05d9256)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xd619c31843) (leaf 0x114e22442))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1da3ac568ab)) (leaf 0x1c22844f899))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fa3d4798b5)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xe35bf37c)) (leaf 0x2023045f8b9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1da1b42682d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xc758730c)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1aa2744a893) (leaf 0x168eca592))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xfedf63ea)) (leaf 0x1da3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 18 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 14 5 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 22 4 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ba35462855)) (.fork (leaf 0xc217c2d857) (leaf 0x110619268))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0xf61cc35863)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ea3cc698b3)) (.fork (leaf 0xee1cc33837) (leaf 0x144681286))) (.fork (.fork (leaf 0xb613425843) (leaf 0x12681c)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1d61bc3584b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xc05792f0)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x73066)) (.fork (leaf 0x19e27c4780f) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xf85e925a)) (leaf 0x1b633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1c23746a89d)) (.fork (leaf 0xee19c31827) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1021fc3d85f) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1298a2)) (leaf 0x388350660c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xea1cc31833) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xcf597242)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xf616c1d81b)) (.fork (leaf 0x1b22644b889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x103e003fe)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(inc h 8 7 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 23 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1b61ec2d853) (leaf 0x10960b414))) (.fork (.fork (leaf 0x760d419813) (leaf 0xf61ac1d82b)) (.fork (leaf 0x17a2744a81d) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13be704de))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xd55a3246)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xb5563234)) (leaf 0x1101a7))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x19224444809) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xee5d53a8)) (leaf 0x38c3986b0ce19031c43046))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1021842c851) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1da394568a5)) (leaf 0x1822844f89d))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xfa1ec3985b) (leaf 0x148689288))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xe25bd24e)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xda1ac2682d) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x11f88e)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x12222408809)) (.fork (leaf 0x13a2644a893) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x12f82e)) (leaf 0x1ba3346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 1 4 (by decide))⟩,(bitC h 18 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 17 6 (by decide))⟩,(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1e636c69893)) (.fork (leaf 0xba1542681d) (leaf 0x10e615428))) (.fork (.fork (leaf 0xea0d419825) (leaf 0xf61cc2d853)) (.fork (leaf 0x1be2fc5089f) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x2023c4768e9)) (.fork (leaf 0xf21dc2b837) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xb214424809) (leaf 0xdc5b1360)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1d61bc35863) (leaf 0x12964b276))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x11d80a)) (leaf 0x1da2b45582d))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x4e01c)) (.fork (leaf 0x13e2444788b) (leaf 0x14b866))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12d82a)) (leaf 0x1d63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1ce1bc34867) (leaf 0x1378be))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1da3ac668cb)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f23dc738d7)) (.fork (leaf 0x104a07) (leaf 0x14d693524))) (.fork (.fork (leaf 0xe214426811) (leaf 0xe75c738c)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1e61dc3a873) (leaf 0x13766727e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xcd593242)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xee15c1b817)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x102dfe3fa)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 15 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 8 3 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 23 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e635469893)) (.fork (leaf 0xba16c2a84d) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1722dc1c837)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fe3bc758cf)) (.fork (leaf 0xfa1d439855) (leaf 0x13f677282))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xd8daa248)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x2023846e8a1)) (.fork (leaf 0x1d21a433849) (leaf 0x125643484))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xb956b236)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13a2444688b) (leaf 0x14a864))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xf25dd256)) (leaf 0x19e334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xe61ac31843) (leaf 0x1368bc))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ee3cc5b8b3)) (leaf 0x14227c48821))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0xfe1ec3585b) (leaf 0x14585a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x128820)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c0700d812) (leaf 0x1d239c72869)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x120890)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1aa2744c895) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xffdf83ee)) (leaf 0x1be3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 11 5 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 2 5 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 18 7 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 29, 45, 77] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 22 6 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ae34c63897)) (.fork (leaf 0xfe17c2d81f) (leaf 0x11161b268))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x2023fc4087f)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ee3cc69873)) (.fork (leaf 0xfe1dc2b837) (leaf 0x145683504))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xdf5b736c)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1d61ec3584b) (leaf 0x12d653278))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x11e88c)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x2402803004003004)) (.fork (leaf 0x14224447889) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xfadee25c)) (leaf 0x1d636c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1ce19c31827) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xb155b2b4)) (leaf 0x1131a5))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x12622c41803) (leaf 0x1478de))) (.fork (.fork (leaf 0xb615429843) (leaf 0xeadce252)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1e61dc39863) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xd159b244)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x15a29416825)) (.fork (leaf 0x17a2844e895) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x105e04262)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(prev h 0 3 (by decide))⟩,(bitC h 17 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 16 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 24 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e234467851)) (.fork (leaf 0x1b617c2d81b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x7e0ec1782b)) (.fork (leaf 0x17a2844e81d) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1e61cc31833) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xd45a1246)) (leaf 0x1822e45a839)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1398c2))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xb4561234)) (leaf 0x34c2d8570a814e28843026))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x112a23)) (.fork (leaf 0x13224444809) (leaf 0x1488e0))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xeddd4254)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1c23646a899)) (.fork (leaf 0x1021842f851) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x17e2dc4f897)) (leaf 0x14227c4e899))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1021e42c839) (leaf 0x1448d8))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xe0dba372)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xfa1b43584d) (leaf 0x13065927a))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xc4d82302)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x14620c11803)) (.fork (leaf 0x1a625c49883) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xfcdf225c)) (leaf 0x1da3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 1 2 (by decide))⟩,(low h 83 [84, 81, 87, 91, 67, 19] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 17 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 21 7 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1e635c69893)) (.fork (leaf 0xc21742a81d) (leaf 0x10de14426))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0xea1cc2a853)) (.fork (leaf 0x1be2844f88f) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x2023c4778e9)) (.fork (leaf 0xf21dc39857) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xb212422809) (leaf 0xdbdb035e)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1d61ec3686b) (leaf 0x128649276))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xbd5732e4)) (leaf 0x15a2ac5282d))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x7)) (.fork (leaf 0x10e18d) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xf55e3258)) (leaf 0x1d636c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1ce1a433863) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1a233c668cb)) (leaf 0x15629451883))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1f23dc798d7)) (.fork (leaf 0xf61ac2d83b) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xc214426811) (leaf 0xe6dc638a)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1de3b47586b)) (.fork (leaf 0xf61dc3a873) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x121812)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xbe15c0f817)) (.fork (leaf 0x16e27c4b893) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1025fd3f8)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 12 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(prev h 3 6 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(forced h 2 0 (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 19 6 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 15 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 23 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b635469893)) (.fork (leaf 0xc21742d84d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x760dc19813) (leaf 0xf61cc1d833)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1de3ac738cf)) (.fork (leaf 0xf21d439855) (leaf 0x13e675282))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xd7da8248)) (leaf 0x17e2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x2023846e8d9)) (.fork (leaf 0xf21a433829) (leaf 0x124e42274))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xb8569236)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023f4768dd)) (.fork (leaf 0x15623c45883) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xf15db256)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xe619c31843) (leaf 0x115623444))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ea3cc5a8b3)) (leaf 0x1822844f891))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ea3cc728b5)) (.fork (leaf 0xfe1ec3985b) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xe45c124e)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1d239c728c9)) (.fork (leaf 0xe21bc3382f) (leaf 0x133e604be))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xc8589310)) (leaf 0x1141b3))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x13a2340e80d)) (.fork (leaf 0x16a25449815) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xff5f73ec)) (leaf 0x1de344678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 11 3 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(inc h 2 3 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 18 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 14 7 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 6 7 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 22 5 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfe17c2d857) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x2023e440879)) (.fork (leaf 0x1be27c4781f) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1ee1dc39837) (leaf 0x144e82502))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xdedb624c)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1d61ac3184b) (leaf 0x12c651278))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xc157b2f4)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x2102202402803004)) (.fork (leaf 0x11018f) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xf95eb25a)) (leaf 0x1d636c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fa3746a89d)) (.fork (leaf 0xce18c23827) (leaf 0x138840))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ee3cc6b8d3)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xae15429813) (leaf 0xe9dcc252)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xf61dc39853) (leaf 0x140850))) (.fork (.fork (leaf 0x10210418821) (leaf 0x122894)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x14227c1081f)) (.fork (leaf 0x1722844c889) (leaf 0x151872))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x1318b2)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 20 7 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 16 4 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x720dc1a833)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1e23bc758e7)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1418d2))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xd5da4346)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1be35c6789f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xb6565234)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x19226444809) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x12b826)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1b634c6585b)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x114621440))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1ee39c5b8a7)) (leaf 0x14227c4e821))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f23d4798b5)) (.fork (leaf 0xfa1ec3585b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xe2dbe37a)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xe21b42682d) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xc6d8623e)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x15222414809)) (.fork (leaf 0x1aa2644a893) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xfe5f525e)) (leaf 0x19a3144684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 1 6 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 14 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 22 3 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1aa34c62855)) (.fork (leaf 0xfa1742a81d) (leaf 0x1348b8))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xde1ac33863)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ee3d4798d3)) (.fork (leaf 0xfe1dc39857) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xd216424809) (leaf 0xdcdb2362)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xf61bc3582b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xbf57723a)) (leaf 0x1da2b44682d))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x5d03a)) (.fork (leaf 0x19e27c4888f) (leaf 0x160eba296))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf75e725a)) (leaf 0x1d633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1fa3746d89d)) (.fork (leaf 0xde19c31847) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1de3ac678cb)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1021f43d875) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xe7dc838e)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1de3ac5586b)) (.fork (leaf 0xf61d439833) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x10ca17) (leaf 0xce595242)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x13225c4a889) (leaf 0x1508f0))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1035ff3fc)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 4 3 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 20 3 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 15 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 8 5 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 23 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xba16c2a81d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0xba15426845)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0xea1cc2a835) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xa212423809) (leaf 0xd9dac248)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1da3a4728c5)) (.fork (leaf 0xde1b435863) (leaf 0x126645274))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xba56d236)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x19a2744688b) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x12c8a8)) (leaf 0x1d633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1c23746d8d5)) (.fork (leaf 0xde1a433863) (leaf 0x11762726c))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1ea3946a8c5)) (leaf 0x1822844e899))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1fa3d4728d5)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xe5dc4250)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1f23a472869)) (.fork (leaf 0x1de1bc3382f) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xca58d240)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xba1540e815)) (.fork (leaf 0x13e2644b893) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x130830)) (leaf 0x19e32c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 11 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 2 7 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 15 3 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 7 4 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ee35c69857)) (.fork (leaf 0x2bc3783f0600be1682701e) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ee1dc33857) (leaf 0x145e84506))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xdfdb836e)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ee3a473867)) (.fork (leaf 0x1d61ac2582b) (leaf 0x13d84a))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xc357f23c)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x14224446889) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xfb5ef3dc)) (leaf 0x1ba344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1ce1bc33847) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xb255d2b8)) (leaf 0x1ce2a4538a3))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x18622c41803) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xb615429813) (leaf 0x12a824)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1e61ec39863) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xd259d338)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xde19c17827)) (.fork (leaf 0x17a2844e88d) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x106605262)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(low h 47 [48, 45, 39, 63, 15, 111] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 13 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 21 4 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(prev h 0 5 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(inc h 24 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7860f089ac89ef222442a44f58fea1fdc4e04349869226ca279c96712e22702278c7810fcd078e0af84d903c513be4d887e914ce1f9a276c2ad135d0aa615489ae89d71224510848a89d320a415c44e78d9626d2159c9af05c60aca272c2b3135d138e4d6815f09b20cc2231c33b08c5130e0af8482897b256c4a044b982a609ba257c1ff056512b61ec83d5057d12a60ed89ac893f254c486899a892f002448e896f134112064da894f12ca11aa23cc7eb14c61fba235c947136911a63fc87f30585119e30d89aa88cb187c4d54463866a0ada22ec11902360afa22dca190db911661378a0104d5115e3f689b088a326ac225842b056e1136186835486f70dfc1bd82b6889726ac215844980fe03ca223ce351c890cf619e8c90888b0cf4647443b867a3232214c33d1915109619e8c8885fb0bf45d4440385fa2e9a1f8c2fd17490f9617e8ba287c30bf45d0432186422e6a1efc32117310f761908b9687870c845ca43c186422e4a193c32716f90ef61938b7a87770c9c5bc43b7864e2dda1dac32716e90e860058b6c86570cac58e439986562c6a1cac32b16310e4e1958b16863b0c7457e432386462bb21c8c32315d50c961928ade86070c9456e42ff959e0bfc1818ac0871f0bfc55e438d934a19e2027c9a7009d0e2e4298a6d10ad0e1e4ad85dd0db90e0e4d989750f0e231a1c0c81f110621421bec389056d0dd632b865913810d366518ca506931e244d8433d990a0004643433183ae26b2197c35500b20d72196caf501162bda193cb7105ae2dca190cb8f172205860b089ac863f2dfc4fd8b80860b2eac5d68301832a26b217ecb9d05de2e7a17dcb5d16b62ccc4fa8b3480172c84005832906562d5c17d8b0d163a2cb4005832b063a2d5c17d8b5916822d0c5998b3516522c6c1968b0a85f72d2458189e91609002e197833106562c7c1948b11064e2c041918af306420bf41808305063e0bec0058e431c822a0a005c00b15210bee17d8a9e863f0c7c5544305860a2ada180c301158d0bf617e8ad686430c84572433196422cc2197c32b06520c745a28b4716662cd45908b2d163a2c3c196cafd15ea278457b42ff85fe2aac1638aac85ff0bfc557432b96260b9458a4329863a0c9c57f431d86520cac18e830305fe2b445698acb157e2b0455d8aaf03fa2ab2195c32515c10ca61918aee864f0c9c192832115c50c9e1918af0864b2b640018ada86472b9c1698ae886430bf418e8ad485fb0c0417e8ac486030c141808ab4860b0c7c1828aa6863f0c7c1908e411c7e2a02190c00b151d0c7e17d8a9c863b0bf41818ac285fb0c0417e8ab286030c141808aa4860b0c1418e8e3f1c7a29fa18ec00b15190c1617d8a9a86070bf417f8ab085fb0c0417e8aa286030c041818e3d1c7629f2181c00b15150c0617d8a9885ff0bf455082ff060238e471b8a788603002c54342ff85f62a5217ec2fd05fe38ec71c8a7a85ff002c54442fd952e0bee4d38a928017268c5424009801228ec00542f7801228e400542f5801228dc00542f3801228d400542f1801228b40054007801228740054005800a274400342ef800a273c00342e5800a27340034003800a272c00340018002272400142d78002271c00142d38002271400142c78002270c00142c3935226944de42bf934e268c4dd42b9934a26a44dc42b79346269c4db42a19332002a146c99500150a264c5800a850f24b400542859256002a141c92900150a06493800a84fb226c00542638f2a001a12fc793000d09463c8800684971d7c00142498eb6000a123c757001508f63488006845b1a3c00342238d1a001a110c6670005087e2fa8006843b17c400342198bde001a109c5c7000508462e08006841b16f400342058b2e000a0fec593000507ee003859100090756003858f0009074e003858d00090746003858b0009073e00385890009072e0038587000906ee0018585000106e60018583000106c6001858100010696001857f0001068e001857d00010686001857b0001066600485790015060e2ba800882eb15cc00441738ade00220b8c547001105be2a2800882db138c004416b889a00220b4c44b0011059e197800482cb0cb40024163865600120a7c329000905061938004827f0c94002413d8646001209dc321000904e618f8004826f0c740024135860a0002092c3030001047e180800082270bfc000410d85fa0002084c2fb0001041e17b800881df0bcc00440ed82ea0012075c1730009038e0b8800481bf05bc00240dd82da001206dc16b000902d60b480048167059c00240b182ca0012057c163000902b60a08000815704fc00040a9827a0002053c13b0001029609c8000814704dc000407b816a001203bc0b3000901ce058800480e302bc002406f815a0012036c0ab000901ae054800480d3029c0024067814a0012032c0a30009018e038800080c301bc000405f80ce001202ec0650009016e031800480b30184002405780be001202ac05d0009014602d8004805f0164002402d80ae0012015c055000900a60178000804f00ac000402580520002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x255c4a045f3879628841e6409b81960b4c04d8377041617ca30cc3cf13ce0f222b8c9ab0c32291423242af935e0aac50382ae898f108417b84c70a9e15c239dc1c113f2070a391c723135d02de17280b68907120c4d9472580021d82390c8cf13651c4646489b28e1f231c4d9470d919a26ca385c7e713611c1e17b857081ef03dc4d546178c2e26aa382c61913551c0639289ae8dff1c844d74497910e125a183c001060d170e00185c288f311e44d846fd8fe226c237dc7ef13611be63f489b08def1fac4d8414385ae050a227c2f1089d1bbe169807481e303c44d540fb81f626aa079c0f3135503d607a89aa81f303e44d54031858e00c20eec1dd13591ba624289b2891b12344d9448b891626ca244c489136505de177817683b307644d6468582c226a4342466b85ae19aa17cc00705f11b8617b899a8dbf250c4da46dd928e26d236dc00913411b6649f89b48d8325244da46b7928a26d235ac94113691ac615789ae85630ac44d7457785a6172224ac723135d124638f89ae877700242bb4395892212544df432587760e545b28b6716ba2d6c17d8325072a2d945ad864f16b90c964d5812116922d3459c8b2106490e561ca86b10d6a0e54590832516762c8c1c985f7065a0e441818629071e2ae44eb8aba8d6b0e5459a8b3916420c92358cb3316722c8419246af935e1cdc2b546ab879612b41eb83d303ea07dc4df46a990d20e2a34ec0d1019a0ada349c85114d2215a348c9ad02a607940f0468f801215742bb41e380be01440f1468d80ba0afa314c629159918463088e088d1318447034395872a2d4a196c32d15f117de2fb8b068d0f243c47b4679807e017c1ab466f813e0ba4132466981aa082c331466791fa23fc27e46659bc624646f2466385a60dfc2f94661985a1bec617413f86aa04fc1ab465f98d60b84634465d987630f46168c2f1842286c60c465999ee1fec67c4657935603cc4f680f0814b0d744ea83588147029405183308c8b14f404b82648c73240c2ec463786e2106c1d84633883e10c4274838a83bf077c4d6462f8a7a0992315c27304d916664d7818905760ac2243c6970d3e0ae2170c74f05c226ba1d0c5ed0c750ca60a682cb037d0c9e35086a305710c8624389b2863f0b1c2cc431d87ae0f4c4df42fd90aa29c4428400b863e18ac17e832106462e34193800b16420c7459483a105f62cf2005c3a105f60ca45a08b5500162dba315c305176d0c7e5e48bc70c560c7c5dc462b86462e241ef8403077b0c145da4323877a18ac1ca8b5506460ca45a1462b96d60e545a88b4916d22d744fb8b5a872b0c8c59f8b21064b0bfc592432385fe0c7459542ff872a18ac3178323064a18a417f462f865a2bea315c5f7161118a64d88ac90b662b2a313cc77000e31e2310ccb1000a32ca30fccbf0f76330230ecd790a3235ea30dcdd909a6376a308ce050b6e380a1ccce2505ee389a195ce2d001238ba194c31d165e0cac2fb832916190c761cc8611065a0c72308c5f716150c165d58305135e1a945d6434d994a0d344d9831b1945182e13b808704b1181e27482b90f5a21422ffc9ad09b217ec25685fd82aa07940ef45fb935a07a402584a88bf326d427d84e9127d17de58180a1160917d66788d0719c233aa2f9c08100e917c61b9830d0761076e4da8947129220a427d41d7935a075c05881da8bdf0b0c17282be8bd726d44ab86b9128d17864da88150b4917764d887f10fd609442d782c28baf1ff42eb45d991ee29bc47a45d790020b0a2eac59d0b3117460b080a10de609922e7cdbd092636fa2e6c36f06ca0afa2e3c53d0b8217162c38097057d17060ab8588870b26d449f8a73128d0df61c2837c8b7f26d44ba893e8b7b0f1409d83ca8b77062426581c08b730c0434e89ae8b6f25644da45b58c7a08742d4c6490585169e1008203056d16964aa89488b4718744d5459f93c6096a2cbc17f0b2b052c0f281c48b2709d40a5825c807b117415f803d01f91646291827904b1163e0ae82648543080c03a427d8f5e1ed415c424784fa091c15089c08b1b030406282b68b17131426489be843b18f410e863a8b1309d4136458784ca09ac059858584ee0afa2c1c7370e7626ac2158581811203ca2bfc6630cca27022bec8d911aa234c46b82c30cbe19844e0457b9b7a236c6df457984ae277412d4575891a27fc243457390f6221c4e0456f90562142274c82b09d115ae4d786950da21c822b2c7a30571158e70585431c1915864d787490d961c922acc7370e41155e4fe81dc8aab13e449f454d97ca2fea2a5cc2d04f630ba2a4c64b0c9a145a2a3c88910b91516520864289fb25a427e451f90da147a155c2ab135d14de4d681e113fe12a229ac8c914c62332299c695043f19c433542198432087c31f45319bda0bcc6f7452190da1482297ca15055514b66a283db1a8d14a668d8d2c8a4f36141788d868a3b383c28e45218f3a13da28fc79d10a914262848e188a3b142470b451b91aa234c4e04519912a26c228bc96f12ca270228ac8cb1365144e4148502855b26bc1568a11055114462fd863e8a1f25bc3a689a08a1b232c4d9450b8bfa18fa284ce1305ea3852283c86d09ed14162b3886d0f3a13da281c6d30da20ae2280c7a710a913e641384f889ff181431f44fd92e6270227dc6cf0d9a0ae227cc8250571) (ReplayFast.packedGroup 6 0x14f40af866e9007201c40189c0919f231c467492188f224824bdc7c30f7e22d24b6c0c3018e0ada4b5c72f0d2a1c9a4b1c86310de146a4afc91111fa23e23b4c7690ebd2576265804106a9256e13489fd04d5256643a81de915719d447188aa92a70a244e0494f827e20fc0e049478922294438049458712169c15b80a704a9250e13a8153113124f6050809f0c751dde3b187770e4924ee21c80bf082924de3a2874d0a3524d610e863d0422231a29ac535136524c616e82b48d2b1a6434a82b88b43168418f492d806a1602495c2b70b4e248a494c2e1124f028431d49258292216e0ad81428b4b26ac061885a87130e2406185a4924705240bc8142924326cc0af853d0df61bdc18d84df0905247e13b809704d1246617784ac921b1a5410f48e79356176c323846691cb0b0c234877d0df9233e45a88b30ed619d4161425f9166097c45648cd8eca1c92465c72f11931a6c393483b819220ea0fac5430db107be0f781f50959231e46b88d9058522a64ab86b4913f0b8416e8700913b07a401f873a9137278c1d7489984da27ac1374557935a155c25448978b6e1ad244ac69b120623ea443c337018e20b243bc7670ebd16064d582cb0b0121d616c82eb137d21c6186830690cf00d4063817d0061217e18c830690b726ac165807d01e5216617082dd092121363a287290e01211e0f281e9095921160bd818109210b5616082d50e01210e0ac8142837b06f450181be907f07940f482be907b034c21c84148fa31f343e888ac90770b74160817b056915d62ba89b28b4b027403e85a490730b3c15d8560906f00fc0f481c28c731a6c31c4835859605240df4831936a255435a482d806e065c0184823867e0d0415b48178f021c92408c7b910a11cfe0a48254893f14b46a942f790d60bdc39f849e81f726ac07d89df01e920366ce8db2900336746d743f19b2635c41f847fd9a9635721dbc3b71a751e3e6908d3a8f13348469a477f99fa344a3bdc34d19cd1dc66688ce68c4f3344676461f8c4e187a3b7cc3318911db66198c4e8ec317bc60e468b9812307233dcc0918450f861f08bfa860b0c145eb465f977a2f5a314c30517a118865de8bd0884b0edc3c48d36876f0edc3bf8d22876f0e3c3bd8d14871f0e3c32f8cfe871f0d343108ce8869b0d341c783b7084a326a1a6c34d19a50e3e30d838f0ee2318230dc6110ede312a308c5f70eda30d22fbc5ef0ec2307a2f7c5ef0c52302a2f7c3e10c362ff21f0c3c107c22f9a1e0c30507822f4a182c3b5060a2efa03ac2d3018201fc10b8074887f146421f453386de1ffc40483650bdd138616b86d10a65111e492867a8887264c345444188861102029c4e100a50bfe17f878e86070bfc5a683030bee2d8a1dac2ff076a111c5a745318a6218423c5c78b0c211fee6dd8dca8feb36e46e547f19b7637223f7cdb91b911fb66cc8da88fd736646d347e99ad210ea3f3cd431ab11f8e6a08d588fbf350c6ab47db9a82355a3e9cd1b1a5d1f3e6798d088f9333d468547c787ca337219ecc5506791f0662b833c8f3330ac61f4797985230fa3cacc2b18811e4e6018c148017002c5f9479180162fc23c7cb4d07690bfe3c782ff164d1e3e5918b3a8657387419544039c360caa1efce1d1c410ef670d8e2086470c8c5ed432d86462f62005c32300162f72192c32d17810c8e3c783bd08060f7c192832317151e3e1968bc48f1b0cb45e1432b9c3e0caa284ce110a1118466ff86108d1337ec34445319bae14c23c5cdd50a6111166e984448c3b3744222443b9aee10ea214cd750851149e6b985270c3a35fa293c5271b151e2668f877f9a221dee67d865f99ca18861a68cce87cb32841f243dd993e0f721e1cc9d0785187e64c83b6869b109430f8621192e0d3465346218c4232d230fc61f19850cf6633833c872731941c9439198c60e42313cc5f071d10963b884250c4e317432f8c6c8c4f189c63d4771988e1dbe618876d98361d86603862997f2186e5f183e1979e0f061828bba876b2d8418143058bee0c141f083c117062d7c1da4305860a2eba2fbcb4b088f2c8c59b42a195760a821cccab905410cae223832b073238aa195c32b1c65111e22385f7073238a22fbc32b1c6114c62988deb0c363782298c5311be911162228de90c36377a222c5311be510ee21d861d1b0510ee2938d8e885310a430e8d808853149c6c643f187e218746be43f18a4e36221f2c3e507e20d3465743f18c4232f21f2c61f19950f761ee83e5069a32b21f2c62119750f7630f8cc887870f0c1ee834d19550f763108cb88787187c66343b7876e0f0c1a68ca88787188465b43b78c3e331219ec33d076e197c63a43b78c4e320a1c9c4450726197c63943938c4e32021c8c43b0722197c63843918c4e31fa1c7c429071e197c637438f8c4e31f2196c32d07e20c945c383dc865b0c145d9430386060f941e183b717090c0e1828bb085430e4c2fb832d07220c0c1c7862881330b4c04c82a08ebf00043d687830ec11d76169807d00e91d6e38f89ae8b3f09d40a5859f0b25175616385d4843f0b5c10f45a585a60a822c4c5a5136915fe0a985888afb234c46a857f0af90bc6178884711391d66169807f06ee01d2004c0091341172616985c88eaf25d44d9897b0985143e004850e8eab159c47b4753935e0af4257474f936a))) (q (ReplayFast.packedGroup 6 0x208a090c9ab166a0482579cdc50c3917f62fe89ac95e31edc392458584ea1612577c9ab00820b2c078413d890604f42454aed9356107c4d580c71259208640e882105712bae01b83548e1b26cc463870c95d3207c44286928b1325d42c44ae785be09e4295809f04d528d640a8a3495cb0adc2c6803095c7167418f4ae1893226fa56fc81510d2214a4c8c42d10da26422c7c53d0b1d2b760a481c895b731141538c4295b30b040e04a1f86b2287c1ab405980b201740784ad7817202ec15b4679827e19e415f4ad5885a215a569ca8d1b452b460c28abc8e671ccc48486e0959f0c3c15f4acd92aa2b12565ca1f07592b264d984d90905236e4d984d90915126e24d88db1365216e0c7885a958f10b443283ac958b10ac04483ac958726bc34a8558958310b44294abf813e0f2a55ec4cb156d2aee4718003057d292e4578a4b11692ae6365897712952ade02081be8f0b1e1439249e584da279413449db935a07744ed81de956b05241658254956721b44294ab188562572557c7a31199204642888110f6e140a556c90511f527d64fa82b8955725d44a547358e5e1cd40e04aa9875a0ec4040830d056d2a9e04383ac954b33844d88d011a06196466687708e7f255c2db80890e7d2a8e4bb86d8913703cc03680f48be30dcc186889b0be116a632385a8954306fc06d81c0953f26d44bb81da948f18f45238640953b095406e825895370c3c1ae4147828e05440a1487186e60c644384a9982ce0afa54bc7b10fd11d6604e87588b6716cc4d84a9580e601b41294187830e06fa49fc9b512ee24fa090c2fb076a04845a44a238d32285e2d885a093230d4c511835a874f0e9c51283a88fd32224428440385de0b0a1ccc399142e36446838d191a022642192c403179a26b45dc81ed064a2f545f443bd87320ef23c6ca170fd10fc66c88a1707e1149e50b85268c3f100c3c6434d932e187a150c403132e0a841a68cec8787265c1e1461188060a843088c4e87bb265c1ee47c7932e1f1a196c40306592a4e2018324860b0a8420183048647100c191477b8542100c4cb877a8ec3100c15087608bef100c15085f6884b0a844cb840308490e3e1508403132e0e3c68946298542100c314461b88060a8430d4a918542100c3088c4887c3100c15083e08783100c15083c0876b100c15083b485f7100c15082fa8bdf100c15085ef18451e4e0058792876f100c4cb82a1076d1e2e1cc878a8a630e6429844458732111230ec3990c391fb66c887ec8fd736443f54429942e10a221dca171ad610ea547cd911b292a366c88d9690f321e4370415d82ba050a545c9af05be1d4a544c82b10a1064615b837d06320f1202bc1bf00ae07120c6c18d03220ada543c9b302be09b2542c9af056227cc2724a838d7e26bc16e821b13e60ac2540c54b187529fe47e88ff138129f64d982c3118e1df428a481b8f6226c21a4c2c1031206fa18dc31b069103de07c89d301ed206640c881b057129ee26c815b066129e64bb86df92aa1b7a53accf70a6633e2539c9ab084600dc0794a71985a0a3c6174a6f86660ce415b4a6b936a1b2c4bc86d894d32d743278b5a86073474296830294cf14f40af826694cb231c29a4a61829a19dc12e4a51935e1b2c4d785610e92294438f4a5f8ace215a524c9af0326291616e82b0948737146e3857b1b5a36c251dcdbd11c636fa358c9af05be02f43584a398542100c5e683e0946f220c42e4a3590ca214a519c08304ee0972518c9ab008210ac2c04a2d935a0b74515c15f03bd086e35f821b14530b742724a278a121a2428e8a14943b0c9c4794a1991b612744d94791920223e2332c737011226aa005c4030f22002c0f68bca80170cb4005440396fe05345c043998cca26cc20189ac85430e6402282a0942f35bc2168d6c942b388c1954a138bce15da508c18713e1084e109863a91c7238c47082c29413109c21789be940f064c0ca88f4940b10cc20a4a01885a107c42949ff814217b41e444df89be136447c49fb862e0f5430c412196ba04845ad49f7911226c24fac765115927c601a803093db26d44bc86b693d3192c32689c093cf26c44d9891712ee1df439082630df9278616185af0b69277e32385e30c7d277601980490061275e26c84c093ab179c2e4400992e600224e8c9af03260b8c15649cf936226b40af86fb0dfa16cc26f83308ca700e401846518ca619444e049cd8906122c18b80eb057d264668b8d2b1a7a26424cac9af05ba26524e5c971001127261b7835283f32f7c0fc8be08607349417fcd391a9d0bee17f82fb0605271e042883e825b04b417c49c599aa33aa4e1cdbd11c636fa02ac0f700aa03ca0f6cbdf03da2f821f3cd4507ce351a4c6c98d136126f66cf8db09377301460649b9825a0afa004c91b001126de01a89a293530c6424149a789be26b210bc215042e0ada4d1c20904160ada4d0c9b10dee298422b454192ea15044d949918fce127c3f48d650fd610a44c8499f80760afa4cec12b02620afa4cdc66b0571266669e8d52932f324c1888c94932b064c1544993890e23d24c8c7ef1b2e0ef46d1898f9b6a37124c6c787122e1bf2201cde309be37921dec78b0c3a142434483bd0a3a100a4c5c7810eca1c924c4cc0d184108b6456822d1169261e3218a490c79261632385e50c7d26062f48576900f) (q (ReplayFast.packedGroup 6 0x2886602854b181a28825e9c2cb14652f464d7856713dd208615c88210e490f064d780d313290ed65908b4914d20f02137c58504dd048659083b502412aee6078c2115752e1e04f8b86979f2a3c67747a58f4a1eac15c4255811609525e5c2b7013a0f1235ec90111691aee35d86bd05710ed653483b49793053455e48418bda21025e3c19312612f1628182a897871a843354bc1829a22b2210c5a308ce290c02282cf037d105e20b8420830f00d40c340fb9356046c07d4bbf87b202542f94bbd99ee173467c4bbb872230dc6264bb799ee100c67c4bb586e60ada5d9c0e3057d28960548264878f0f1451283c6895f26bc15d84ae97630c0c5854baf895a27ec1e58095057d2eb60ff8a8480e30ea403883b087232df41c8434d96fa0d321c9cb7d07251f065be87c0867b2df419e477b96fa1dea1c7cb7d071d2eae0648b56975325344f44ba7857e12b418783ae974b21b442e4ba3842a163a5d0c53d012e0f22189c373060f0c4c1834b9f885a1ec427b4b9d922e23e25cdc3cb0792146418d86fc815f02c405781c48de31bac378863e855326bc16e82a881a303440268030973326bc4f4873d0929271e1d883ad061e271a07dc9ab007603ea031c06100c60992247c15f091d01ae1e7806b078914fe29f86dc972f106c1b88414972b0aec4984b9386e20de41c544bd936a205425e4b91936a207c36c434980820d225c7c7310e4d26ee61d865d0cc226ea5c6c5b712ae095250cc49b14320afa4f7c9af149227bc4ca4b8b99ee202467c4abb8a9630da555ca1915751ce64aa8aaa8e571cac39c89c09577126c55d426b85be09ac0598264816b02d42464b898a062aaa5c3c2df04c92b264d9815f1591279613c8273137d1b1613a815713c91b0e36186c505712e16341866a946b1e9c51a4b83864e26bc4d682bb055d2e065bc84a311ed2dfe1bc86d8969b26b416e819309c528f644c82750b89239e4d58b4d147a239a5a0cb4113692df662d82cf18b10c8e1918bcd17a92dee68783791a192de64d38b779362245c4d9465b8b6e25541d646558caa196c1614b758b6e1b725b9c20108aa05725b8c08905960954507825296df00bc01581c69583107c56042b585c207fc15a4b6d8b620ae209dc13702760eba5b5c167029e0eba563c865085a2b1c0a083a8889326ac15b896d08910c5618a830696d325343604b67935610ac020865696cb22bc52e88b296c707ac0f389be96c30afc2c28087162301b45848b11016d294e47c8a5311e52d7e2b3819305692d665dc865f17d22fac0f68bcb0c4114be4d780c9058213b64d7852f09d925fe4bf86da96af13a4428493183fe24c2464c74911912d5619387490e4d2d4e022831e96a3022412a45d5834a17525a7c5b11361108621089be8ffb20643fe4b4d9356176c32385a29697114c22a8b1c968f37042224b4584b6278c12e4b43814e2c725a0c815143507de4d780d313a107c60f881f709592cfe40f888510a1175624385d4967b0ebc4f183b0967714943834b398a32221425685f2966f1edc3dc84fa9437255449b49938e9212423ccc90313251e563cc8795185a30bc6128a1b18312a364ab88ac94530de41b88692932f219440a885c92a71ee447a4937936a1ad452d86c0926b26bc0c98a28850b26d4361867312ae11ac45688af050a254a3f6c93712691fae4d683d707a6211c4ac478d8f1a1fb221dc43b0fd90f0e21d87ea87230e441e1432d865a2fb2191c32317dd1fb654687ec8a4f2a346d243e58a4e352c6b143dd87ba265c1f28cde96630f7466d4a8f87ba3362293c527151d10a66b38428963b035458e49cd939a26ca472c8e513612c660e78b18965f06ec13e83110e49083e4da820f1545299653289b2959b159c15e80c9032624c222cc6bf0d361cbc393407b8a7a025c22c807b07912b162db8ac4950f16dc566454192f225d42a08a8694f7063c53d46df8dbe26d24c5c7a513152cb63a2864b0c79213642689ae95c3209440b492582f224924a0c9b512aa2502416c33b105902ee02680ba94230cd4229887088071ffc2e688090805272e4148aae934b36f46df85cf15c1216e22a885a928f0314508488d911a272a43bc947135d12164d9813902ca1212409c81310ed0c0610783010e3a0aa23b9c311134a1dca32fc61f0cbd2cae434885696531ee43db82b8964f25d436046b792f21ada592c45308aa0ada591c6bf0d6929e627d8a78963f25544da40f99aca10a201bc9ab006e03e258ec0d7056d2c6e06480fc9633231c33a88ae962f19cc3354383922e0e0a58ac2bd04b1033e06a86ee8197032c06782b693e31e343f5436d999a335205dc0bb02fa27c21b4c36906da26fa589c86910ad2c46032806904b12c3e48b8894961b353c585ca8f1ac2149a46ec8dd1b7d2c26038807b04b101b6036807304b1290e4d58467147a168a50ac7490e4d1b2636486c705711fee6cd8d9f1b6e1fec3c58509142a14743448a430c392c1e3d8888910a129664d782cf092a296437f4b058f6221421b6ccf706da33e23fec7670e490da667c836919ed0d2e1a58cf687e31ff41f845658f521592581c8890c752c0635088f295ff2224434885c95fb071c4ec81c481ef03dc4d54afb8cee240c4564af982c60afa57bc25500de096a510cc21186d12264d984d90912288446d4af581aa) (ReplayFast.packedGroup 6 0x25c1384c8f9a02306a646c04115b1322e1ba88c686c30d844f24c898c421532545c9af017a2a2a634c79f18d1321e5078266990b08040ac866e99071b2c24849f999ee0e6212bc25713f20962640cb1d18ff05246364c7d8a9a303a63dc83f0e7531e62de858498ef2d2453485ee8c87153434545e38bc6190a63accd719d531ce5858cd51a9e33ac638cd3918df340460d8d2498db0aec0bd8afc98d713444df4c4d9a722c3254ccc4d072101e603c86ee93b30f3c0358a98931f26d436184bc86b70d744ec835a8c37186c1a643bd878610a43f78ad3131e0ef260ec9b5183a0e8a634c9170f21319e6de88e31b7d31966938d390a5a353a164c2c90381318e15c8c618b620c7a4dcc12713711dfe3b8877e98bf032458347ff8ffe2c8262ec42306a9316e3d388fa98b32cdc59f4c0784fa301a62bc88f0bda18fa62ac9430b89313e00285a89897024c15f4c4996522b7a401ccf7100633e2556c79f1559232636588c8987f307c61f4c478efa1ffc37c4c41935e1a6c37f4a59857629625fdca4f17f530fe5fd8c2a8ecf09f43b34c3d864e224240bc519087230aa3b3c767102d289e2228a268a37224c440851a986b035c4d14a49935e07fc5244c3387ce0afc1f1cd4507c6351a448c9010f3e23ea39cc80f0e711b6e44886da986316cc0f04bf990162fe25fdc1d103aa2fea615c9df13c130a60e889e0984715cc42e4b479b8a36c45a38a26983f073c0e98bfa8e4b1d9c3c18724983b1b44369827d0a061e0c3fe425184a22c825b9c14916e5305e2a186c097570b3c39b8baa8c8707540e985a90c8629044ef428b985a0a2c6174c039652221442e4bfb9366231c39085350efa1a0416146d7882e1b5a5f8c14902852df63408534947f1ec457f4467947e2fec23340338b62291a018c03300612dee3bd877e964326c422b8a410df91a263ff82c28a3b1a2428e47fb859e0aec37f45638ac61fea1cccb7b0ac60e6251ccbf1164228e21dec56307791dfe5bd877e85432fc45908b7d054118465908bf10c211f4e5bd87d28a532dec294430596420c123bdcb2117e21dea3b0cb2117e21d822fbcb2117e217da212cb7b17e22c845be84248c532c84314461b96422fc430d4a9196422fc454843e196422fc41f042fb96420bea2a6cbf10a9917be5f88b210bdd1e4e5f8879280172fc40058c03182d0ede5bd8bf116422df41db45098ac6142228ec5630a39306e5bd8d1698032fc46004bff97e22ffa067cb7b1a3102460488079019d305616281e70389302e36886d304fa302619388fa97f31ec45fc45458a8a18fa603c9b1111e16c43854bfd935a07940e440478f0e1c82018c04700612fee216835481a300e40684bf990d228da5fbc88f130a27825fac42312b90e3e5f88b7b164233841c74a278ac614c45134bab82962bf4071825a91c7286417288e2925316dc04483a682af055c13a85c1125209a25c6c14d115d2ce60448b8c956f240c34d88f4889b134c0e0443189a6240c55b43a3936a2054418402d81920a4c15189b1111200b45fb89b5152e1ec431c882b105221541938431048e17642698041037e029c2c68125089900b606489b1111200b414982a3136a2a5c3d88379102a20ac4148855064e26b421889a71672134c480890300822b64550884703d2271c29e85f10b1a0b5c0ad82b90b620c7c30980f1010a0e8c4e683530b9a11e259cc0c9053226c44da8a97105620a44d6832711121ec442a802d052623d459c858d136203244da8a97105220ac19387b1142223d259cc43105ae29ec15c85b3063e010c309808901e12b2629e8ac8934f269c26c88f296472224530c7b110a9232e5f88b210c5207b42a6476d8eda0e42016c0c9005a0de458389b0814726d44ab8b22805b032446589b505460a644d680a301d2039405e829d075e0c342c682d702b600b44d384d9136222243d88bab0d4623ca016c02d066216cc2fe8ba700ce04ac3228b39148d232e4da8815160e26c240dc5b3066111661bc8815075d091e48088f481cf0c641e440a38546039c40d80a3053200b412384ac85031d2435988ca848f038c05981de805b00b402d853681cf039c31c89b080ef01dc02e8af88147039c05189030d3617644d840a381461ec44d840a381ce039405188891361028e05e80c90d36206c481829d0526298414c8855136a23ec4d6865d0e921b2c22c872704ba2c542db86dd116625cc4b48281048e18f42d980a31422163240dc4d9135919760af8898828b038c12e40e780ee0a6414982a301ce2fe40a2802d00b614da0a2c81b0959039e151829305320a74073807707aa197415f8aa1028a134c265858d10e21eec5fa88f897f303a407384d3120206fc55081c10cf2029c092858c97ef1154229858c903726b42fe881b09bd2fd64d385fc8cbb00b402d853682a303ac06f81c6828b05440a2814283e3309c32e41ef83de07c418e4a3f88ce28fc232428f81420254321428b851e0a2c15f4bf3830226b25f8cbf5040e2fda540cc19184a2a025f7c03f06ad180631e8601063d2fb65698db48f5b1eb43d982b88daf01141aa4447888e1b5a575c42b15d52f9e2cf8bda97cb1dbc1a64be38066287a03ac09d06ee01d25eec78907e12f6e2c282bf010e09725ecc3cd13d60f3a1e0c9af0ace0f025ebc6bf135e03240bd82c10435)))) (q (q (ReplayFast.packedGroup 6 0x211c3fe4d7983ca054c0ef4d7786361e041e34735907e1cd230bc3a906aa022c30b487b90f6215224bc74b092d2c264d582cb0076195a2bcc2cb0b0a2c440a58578932f1e744cb442793560214213812901e12b2e4d5842b11350ece0438b0907650eae56583aa984f187c4d68bcd17aa34424ddcc0d1502309c4dd4095803a005c04a84ad079535d6103889685230b3c10382910dfd16862d082b886e70dcc18c86189ae70f6404a8119016d0f4629e83d09ae309f4631466d834619b26b7c9ab0082226c4a746ad829a0b3c02186ad037d00ae0f4802b0e7517be090861f17aa2fa460785ef0c2215326b6c45508a625b26b5c9b30632114c5644d69936a205435a4d67935a077c09e883e9acb240c47a4d6382a609d41348267040e227a6b0cdab117e36b26afc1e900761ffa46ac8c711aa16bc31e408f8b4e161404743918bee0e42548cc1915210ef669383bc9abb1e0c4664d59936a13a435a43bd97fe1f7c1de41f98d6621120f9cbdf17c226b40fc81f2954726d43658aa28b7b150c04f85bc9aaf1b2c36c4d4d936a207c2df4cbf90da207c65f4d4b936a25d45c84d49890e23ea6a1c3cb0a321c2a358c9af057a07fc358477b980a30642a5877a8a9b048430f8bd517d218842a68c9d180a17dc2a5876c900311144008dc29a8326d44aa86b49a7f140c0fa4d3b82be18ba69bc9b50d6a1b0410385409a6b1d243658d1e9a67081c0ff8ac29a5f140c35a4d2d8142190255cc815157134ae29487da811f023c4ad4d29936a1afc25e4b118b0a2c4415f4d23922e302a690c7370dfd347e39b87268d6f26d436586b691b726cc0af88da8983064c2b384c083e707cc15f4d17829e345a68dc2e105ba1c8a68cc90311591266094812f057d124e24c8493137d345e09b86e898e32c2c6388d4e8b1326d4407858881bf037c12947238e6e1c8a68ac2e909c5063e0cb818e9a27054c1384d1183da2fa246ec8dd1b79343e2d98a469a1b2ca442e4b1181062c42685c7b1161d322e0a0858491ab234c46a8c8a87431d241d0418f831e0ada684c6bf0e5e1bfa682c79f181324046044d038e621bfa61bcc370725293e3418b8511422342511c4d311f1217e42f82b68cfb04845118b348a2b1c8452785148cdb19f4336899a9a03193c07e4cff864e32ba07ac041084603d267ec74918552d7e4d18b5e99f726d436589770db933d668280ce99571e7c3c8466197ca19844e343df8cb23332180c0d305c60c0203cc079056d0cae1ef832a8833106450243918eda32ac1c848e5936211a44728cf38b5e11e2214cd4f08512eb64d782dd175933b6632842899d326bc0c4852e99cf2cc46774ce580761cea66fcd51085133760c28bf0955f2abc15c4ab992aa2ae25b9c18516e5336e2668bc099b319cc5b24cd395420afa5fac33717e9307e336866a97f726cc4bb8bfb0e92307c6154047936625d40234bfb93662fec0e84b5b96ba19545ad419f833e14da668c2fb0c41333e6828bfe948b26bc0bd8a449973010421180f2877b34fc3c783bc971f1acc5c748019b362002018c031056d32766028c0d0cf63272649c2cb049e2af2629cd3f1aa5271e60285f70a962f9242bc88510ad0d864f2836706c11d9e3508767064d23266de8aab1b7d158e29385628ffb10ac4e347d3834a06ec3fe47c18e6e23221eec7c107b90cf619e83dc8f8f1f043e34509867a1f1a1efc50907bd033e06787d29803033c6954bff819e34a2196c32d18010c8e1918c008727314c1c94beb97d62ffa17ac2f511fa27025c4c81f17112f161038bc48efb1df44d84c5d8402324a38fc71f135d2e0662e89ae947f205451f4ac9959226ca2eac1a10ba92c660e98b18965f22244d84acd83722cba541c207150529ee0ff8acc8dab081c36a4a23997226ba189c30b062524362698b8089d713ac4d941038b660b84081863c8f431e84511476f94f626b2363c6c70d062432027c5b3009d0e360a6838c869b1dbc1a643bd9aa6353c1de40d18672034204cc081013127260bc8834811b00fc4e44079811a01e2665c17b172933260be8179056d2a46548834c81a305f40684cc7810e02da662c7b111e5330e132806904d932de61b876c8c2332dc55d436186c216121c8c61107212eb64d782bb1759301e4d88787180d2c164418b049983153433d476f8ec2152c3b74cbf8f4e221442e4c0390d2300a17fc2ff0851274e0e289d3038532f6050863e864b0c945ff4b5996b22ffa60dcd03183532ee455846899731d2462e4cb7995630da65ac9ad179a07b41c74cb394de194a4ffc619079e27fc28c863a99631e9c3c847018e8a1c02655c66118312afe655834c8fff071c0a688ac8efb1df43ff4a7d86362f620eac439157d07460fd81d103aa29f2657c7b111e51c7e3a4871e8593079c1644cad8a4e36d230bc0450c2d32ae321876e8d1333dc67c8b8b0d1132a62d78a46994f0c6c1e34ca5935a2f340f685f699472ee4644c9ad179a07b46444aa5954a306a650cceb191d327e3a480c9092132762a58c3699372de43c8879f1361098e1b8831d0be509461318250993300ec0e34c9785ba12ba628cc51072528666de8a191b7d317635987310e011b160208c5c82af1b140ab4af980be2be25f4cbe917fd325626988f690bf29bc42f4bcb86fa2f2a50dca1b1369324e0a4815c9923) (q (ReplayFast.packedGroup 6 0x1c8e68a89ac8ddf35e44d646a59a1226ba07ac0f5135519be39189ae8cc7340c4d745cf8996288a241ccb91355102662389b088031d245c743f7899632521e8c9b50dba29dc35a43cb94aa26ba1dec94913690d160428d72868720a457842a9810e0eaa119cb271369070e010801d03e506564d786bf0e621bfa0bbc5a704dd05b6020883482cf26b40bd8a2c81570b843a48264804f26d44d88df5066e26b420784110f76009c2a1853d1366245c5ce88f317e60aa458086a309d2045c4a488a50ebd009e4d88889066e37d44d683f7081e102420887bb004e245c6d78b9d11e6134c5f982a916021a8c27480ab147e22741578585144a29bc0ac8149182a2a8c44c895b123e0b84175883f057e24f40e18afd02ee16cc1a282cd03ba2cf40b6831c81570cdc4d887bb135a009c6d78b9d09a60ccc19c83f7135601044d589c90b4a0ada013c333067237d420883bd08120fdc01389b1066e08cc19b87bb0822102420789ad1bea0ce419989b11366065455b815f08020fdc1c482cb008229bc49589c905ae02ac0538d3f09a60d0c57e88f509be07a40f286a309d2356405186d317a620fc18b86e902ce27643b38b3c846726ac51f82af14d22ccc3dd8411081e26b46fa83331366065455b8d9b02be36b46708ccd1b9a100416b8923029205e411986a312a616c45a984d3037a1cec52c891f107d08ce6fb8d1d135a332c62187bb09d2151c05183cb0a5a152c4d681ed179a2ee45498bd517d2057c4238afd10720b343378b49046636f42e7845f0fd50f2e59e83cb167a0c445668ae114f90f2e1a18345178a20dc39d8897068d0ef615b809d0cc50d1e0f28d8a855f0c3c1ea8b3c8467306417d861f0646002c60987950a1230144dd8c51151e33bc3e48a210a522a6466a877b071e17d467583bc832b057c4d782a9055e0b740c6809d0dde08cc1384027866e009c63489b081ef222c48a850e804f0cdc4d6802701ee26bc35283370f76091a07bc7bb032a091a013c9b501ee009c2d98337081e37d44d68411055226cc20087bb068e0f2c12389b113960c6c4148001037614f4444898b1aee2e945e5893d13561c5c69f8d58879726c420889ad066e37d420782a9068e1eec1e584e911120f446fa84110eb2103c4d680f7066e0aa40138347178a26cc0af853d0f76091c3508c9b02260adc69f8d5887a32e944d543cb8d42091a089c113024a120a1a3c7bb0d46091a07bc3471bea26b4208840908020cdc4d88889136637e44da815f0a7a0fdc07b8337081e37d44d684110552102420089b11bf226d41fb81251bf6326c4d688471366057c29e833105c20f4418b883f012e0f2c65f858087a322244d98bd907a2207c65f809d127a262c4d582b70b6234bc28182d50e7d03de6fe81e9108e326c4e68483012e044c1e58cbf135603dc3ac88429bfb326c2ab484390860ada6fcc40f1bea104419b83f70f7626c444482c7135a0aa44da8dfd0da213a46fc4dfd936a22244d689b302be326c1988859113e1a8416784e9174a26ac04480f29bf7326c2ab4df9974a2bb26fac3390666169a6f9c2070b6e35620c8c0a10321130e5bc8917136614f42614df1808603ca0d3c917112103de4d58085034e03dc0ef85570256040a69fc5b712ae022455a4d05922e341208bc4e91a7d016e4d6804b03c2016c08b43cd87aa2cf409b83cc98f331e41384def8a7614ac5b14ded895a2f62512c09d0cc5242e3d889b0919f255c4674741921625443a049d593aa15dc05082dd0a860992056c0ad1449355e6ab89b4975325445d443bd98360ef2697cd2f13692ece0ef8ddd17651d063a086e099d31ec44d8430786120c1a513cdc11bee289a5a3c9af0ace33a259dc4c9167515c62d4857080df366c5a3406580de01941334deb86220ea26bfc2dd05c21252386c1610e192d1e6cf8b468bcb16a416185e50c812eae39b8bab1afd37a635f89570db9379e1878a9b02c62cf26f2c3611535378e0c985671696275a5a3c9b31b5615ec5a34c83861a0ea24c9c9af064e1b2c4c945fb935a0b8c2fd4aa7935e0c9c3a484908e0f320c4d741a78352069c07943158a9e1c1a185c30b06290fce29183f3154d2d7e15e8b5e980f26c448b8c069bc3132c50f4ddf922e294a6eec1df005e0cc26edc88905f9295624a8a550921376650181d89baf021c6eac3d90759374e0b083309ba3081c35f85929b9f132c6464a7392da29cc15b4dcb80e22be41d84dc9936a370e40f8a6a9ad325546b44dbb86f2205459e4d919b2216743034d919b221eb44148c629b7319dc4ab88b29b67021c12b4daf922e1ec45294da98b6e1b726d3c1ff0576167a6d2c809136115c62b884650e0a022c21683a89b47146421c885484d709ac15f40b5816a120a6cec7650f093666103846a9b2f0c6c3c383c89b2b26d435c897708d5327627181df005e2732308c6111939364e2f78a9889e3220c2784d519aa22c2a6c8c7ad0fd1363e04f895a9a2709d46894be388c62f8c15b4d8d80aa12b21b1c87d13810d8613a827706c20d8c1b582be965720545954d8b885a12b41d583b1010e2b3a672cce5057d2d461658b5093b726b441f82bf02aa276a6c4c051057d361e33b8a8c9b0b2a5c6c1c6a10d4613a26c0c2b909d21d7a6bfc89d057d1aa640a86a89afb26ac0f2883f08ba35ee04280f68ffb) (ReplayFast.packedGroup 6 0x31b20b1cb3d06b6058c1d98dcb057e014429b40a7814e034c4da881f160a26c2053c9ad053226d440f80a70b6e2b62053c9b5103e2d0c44289b5103e2b540538135135a0a7414c840d163a000464182390a822e4438c871d0da21b4c2818b291a1a2d3c3004b43960a26c259dc327115d2b6611d8d369587134c481889c8d0f29fc3434135853a0a4c4d580c50192030409a485789a601041aa4135910a26d440f8857102210b41d183d10b6e022459c80a7056e04d464146e191fe1cf443789510dc12ace4da86d11a952a9e4da86d31a9921fe326887f0c7d29362d98b790661290e45a8a4d1161288e4a086bf13691d863b0854b0ed926a64d9888f11aa011a232c0c905460a4c2328467037e04345a1499f866216cc31e497d861e0d6a36dc97d0e9a245436d49819ba62c5a4a0cc69136912e613a84b88a9b07b42a648cb84fa2f2a457c9171989221e2a18b7490932ecc44c48178f622f2a092c69b1a3d00a60928029056d1c8e3d887228ff712b41d547239b0a2f2a33ec0d50f762c74411800116bd19962748ab28ca716cc3b74631904e2602095c12b010a03c2052c35d085a0292233c46508cd02961ac8045014a1c12311c79d09ed185e40b89b08b93313c15f45838a86282a2b5c7450e4d158e3d88dda8ab30b8416e875a898f0c4445a44a1979a26b44d58b3314d2232a217c0f9161610ec2b14409954e276a1f5c9af0d3615621dcc0851ba90e7615f883f00762b62108c21d0c7a08441614347859616544cf8ad885231e9c12342678ffa07020cec1d9033a0cc2112c9a91365077618888c7115d00de33e8ca2802326b4100820308c6081c3918011056e35a420d830d06f600dc391801104020dec10182b7061a106c4d78a51040e21dc00089ad1ad61bec2f882af07b20774101820100220adc1868723000220ac6998bf51355077644b81f51906022c044866513562b0c2bb80a10c5a18c43118d631486119415f884b13220dbc23c4037899605fc558889d1bce00dc2db8c8300e208942ca82be806f106c59e82070d6a21242178847038a0b3c113861680231c8c4d68203040226bc1638011006e0de440a882b105213a44a086951a6615ac14886650bdd00de39182010406283c1038037135e081c35a8955135a1c8c2db82010406118c26c81dd004a008c13385831881099e4d680230836065c2658a23027e2f1441f41dd935a057c26c841b032e08041018463040e221c27181dd13560bac44f8737059e131c26580390ca606f44a7840d0ff60fcc1f54037806e22244d84037935e1ad44aa841b13660dc415785b7178a2a8c36c8543135a065c23183470092009401182bf150e160c01b89af0b0615aa01bcd6301420dc420d89ad032e0b1c2d98049004a008c026863b0c820afc4d882e105de054c13385c907722e5c2a7855b03de077c5bc84a1143e0d54204839d0b52195401b434788362f141b882af135a065c59d803913620dc44d98197135e1ec468584a310ba22741a3873a967720fc2ab4941832e132c01c889d128212b4543c4cb03ca1cea2e4c9550b6e0eac543808b135617242d482b90f5a1dda1f5c3eb16c51c8e3918b3b135e26b439185a70406063c4d88d0b040e1bec4d684cb00721cec423894106f22c1a59dcb3b135a26cc101818f141e081c40a89ad135e20a4415837913620c9c5cf871f10b20abc5338a2b012e20fa59dcb07136125063fd81bd044e08941d547fb845208ac1d54723935e26b41038d6b0df626c418682071a1636145cf87fb0be210bc0bf884715f91bee40a894085071c2c14186fa898726b44d9815f09b235ac04b818f193910be114822b074d0e864d68197009a1c8a0c5c42f167504ce44783a0823b245c4d989ad0632130a083c18b0676194a074c11d0266041c618864081cb03a407283a89a13019c0398266942b1b2c50a4d03905220ac274848712a5331e40f8a56931f1edc3dc898e8a2b14544d944f189e226c265cc2b90f022082646c17b1919326e18b83d507913256444879d1749321e4da880f1a8131a64ab83d081770d0405d44c1866e1302347c43d0d1d311e265846313ad16f626a84db137d09ae6c683ac812b150c4bb85bd012a09aa60ac09f04dd301e2658041027d300e2db86dc84bf19dc481825e8b5b1c741e84269814217b4134431f8b5a0c7a56ac41b15a92f86458814d167116763d9859d10360c7a5efc06712b52f4e3d987871106245c2d8870a9797245c4794bc586e2375a5d5cc8704c92e3e0d281a116bf245c50e4a5792ea08cc52b86d896ab26bc15e89a309c92bc64d7821713dd28f604b8cc6941717140578a3c8d6326bc3588a0b15152a9e2fd8aa69533193c05b4a738d7e1cc444f491d923a29ca4cbc889132d29f64d5845d1af60afa512c55b144929ce449850e945726b426c8a2a88cb01142324a5983ea295627489b4944b10dc1dd4a238e76008c2ab4a2193ba0ada506c9b509f216fa4ebc17f13ad276600f801703fe171a4a4c1ff057a28ca495c8bb116e13ba196c32d17be0c8c5498bb9141a2f8242fc731175516860648b5e811f004c04741f98e9207e22b2c5650b410e461c8854c90870df442f480b9016300a233c467135520de3658b54906b0c9c6b845ef94e626aa1f0c3e10bdd1dee1f08d928eb334844d7473f8342301a2dec9750b79))) (q (q (ReplayFast.packedGroup 6 0xe140a14555882e26b22a4c9ad13621c2c2d9833108e214540fa850f83620372109c5b304250bc648181f5135a26c406e80050a1e23f447f89650a92190431f85b30b5e1c643a283310362050c53f84ab04ea2c0443982c30faa0bc229cc9ad0192105a26bc4d7135513764808c5a89af032420b89ac8813245c4d843ff8c7a190405080aa860f01ac2a184750e42245c4d842f592ee2e1a035c06b13590a0e394856a83a3150c36e406b853a0a644d8828301aa03244d589b500d618e43e081d11a160bd20e8c9b1050601ac31c8b1d1a1635aa035c29d13620a0c15181d100d62fc408e8b1c80d70a0c14e806b136607441518bf104f10bf65d48a4684f3035406b82fd163901ae14c829d13620a0c06981d100d607d4151829301ba2fc418341b184f226ac0d881a10286255440c85d313aa252a13cc27902850c1e06a80d7163a29bc1be830684f326c413e870b0fa62db20a1c37108360aba06ec899107e2bf406e82bf007e07042e783f70f5e1c740a1832683eb09dc44c4143913220fc57e80dd057e00fc0e083f70e3607842d98213127a07d4132406b83a20a744d8828301a603244d589b505462fec03587bb10e22fc458e406b8506034c06489ab0e92277c4d8829d005626d413c8681081230ac00286cb12ee2dfc5fd81d101aa035c15182990e16173c3be85b30a6e0cc441f847f08fa01ac1ff83f506ae06a40a18b1d002a0bf2204c9b10f3e23920e8c9b502c20a0c06980c9135626c4151829d05320a4c204891704f2057c0ac850d0e1e074458e88d90a86135c38d81a706660fdc186841b065e0c4c50544d7963a000406489ab01a616a406b837d122e0a8c14e8299052616d44f0863f0b6202842ef85030cfa0c9c4cd83f7029a015c183858688130a0c06a80d71366056c17e8b1c84f325dc3a4827911a10bf61868842850726c4151829d05321ec417e885110aa0de421689b50ade20a41938417136600b44d389ab0dc20abc26b8ad905060a7449287b1064e269c151880701961b2c2f883d908110a0e0af842d055e218c4d887b1066237742d985c71b160a0c59686cb09fa36a226bc7b110aa10b4428837905fa0abc4d9802d135615bc4148327134e0a8c14e82990e6e135c01689ab02c213846c844d789d616740ef8ddd01d62d5c28185c71b16087c39386eb1b51105e4d887b10ade2144414832706f20bf442a82a3053a0a641498d0b122e1c2c37e83f7041a0c2c4d889171a160fdc21686bf12ae2b64157889d1b1636a467d8582861710b41bc8ad9055e22746c584ad057e16dc6dd82e50622231c5c68bda84f3235c13c430988662f6217ac9b30a7a130c2c7427991b230aa136c5030db100ae01589ab019209b413c89b5136622144088d4a84f3207c4da426d805600b44d5402b805626d212ac5b30c7506b601f81e90381057606e80e3038904d60af82650a861b62053c15f0b66293427188f28057057405389ad026a057c01582a3053a0a6440f8885121621744d882550e321c7436986d117ee1ddc0d682b884ab14f4132826d014201a412a8885103e00143bb8bb316f213644d38cff0e36142c318425597ee16a438d8641134e206a0d6c5b10c010576069860b136104d64da813502ba26cc44288110b7d057640f89b4826b26d440f89b3136a25d406982a305321b042df894d12a21c6409a89b08267295c4da4131971a292c45a84d30379029e4da8dc2805700ac4d84047826203c2015c02b135603244da881f160d00ae4d88047136a029c1518c5d053a0a9c05389b10c16034c06b80d5135a0bbc151829905262c74000802b0d7e2502015c13303621a84368866d06660f442db837b06162d840f48a2b0a6e18e40158b6e8267000430589ad05de057409989790b6213e46ab415d82ba06b412a89ad1456208c0d589d684ab0ccc015871d0da6140c2ec827d0b622d4c26988f3113a07045bc81eb03ce240447f8001111e26b40af83310b662cb42d682550e321b4c44689870c7609f4631864d01420bd4132826f0a720c2436b415d8c1626b40ae86390666136438840479366236448b8047136900ae4d6815f0056150c53b85410b5a18ac13c82390476137426b8831082e19fa015c9ad02be0bbc12a81e91bba14dc0158555121919fe1bd8c828b5b26b42a189750a8216b4132425596fe0c2c6d48b60835b18e40d68a2a82bb00044da815d0e3a1a8c19384f90c62225c12a415d8c1605744d683330e22243444e867e8e2305744d6815f1bba19fe1bd830b17b5155638e86a10d461552305c7b1070226d22d6c0691acd0fb60ac892284eb19fc60f41639a8a0fb46a34135936625d44478787123a261446a89a90e22244c0b089e9149a261a053c9b5014e034c40f8b051361029e4da881f110a2e445a189b51b86221440f89ad05460a7414c884b014e16dc44b85ad0d8208cc38c854313662d2c0af88f304ca293449340a7826a21a40538b43109610341fd8411136a32fc44289ad14460a8c14e82990526182c12d8275169e17344d8898d13662d2c31c816307662b3a5a7c9b514460a74149813510d2029c12d82750c162d0c1fd8411197e26b45a78b4310962adc5a589b31a1626c25a7c3b3169d2e4642e87b113612d3e567835a968726d440f8b0513612b66010801d029620fc6364ad589a6240c2ca43b383d2) (ReplayFast.packedGroup 6 0x2964d989ad0cba34ec09289b0801326d44d9802d135626b4151829d05320d744d9802d13560a8c14c839900121ec44d84009805626cc01689ab01a601ac15182990e921b2c4d8800912be02944af874900121f5c3ec88f911fe09b2052c2f1014a1f94523826d17521cf435a824b106d0bc63a489b112be00241b886cb135a1bdc2d98537108e101c1784399936609d43d889b086bb201c32e8d3b06ba26c43d889b3135a025c4d889ab073226cc4d6815f1362257c29e89ab0e361c643a680a711e60ffc5bc8ba917661ad440a8142873324f42d98537107e28fc0a1435d936626c4092c7b1152e0de41ae40a58bce18ec3f289b080d70fd4514802b014a26cc0168b330242309c30f8323182604945408c19053a26b44038b4909422aec1c9806b05320a8c69d8061070a0fd41bc80a30a963014345876d1bee3734005879507ba34c46cd82a7199a10346ad8b0719c60e621fac9b505320a8c03580a5136604944d6829d1a7601841c2802d100e26ac050809702be197420489b107ea1ec44d843f5939e0fd420883fb147e100c38d89a702862eca201c0a1012e26b40af893d0c7e16cc52686470a6e23e4201883f09a62a6a204c299054602944d98125135a0a7469d802d0cba26d44d5835d0f6226c21fac791048e293438d863a873326cc4d68d3b012e057c29e865d1b5a2a3c66a8cf10bea1f240678ceb07ea117c6de839919ee33e42e085cc87eb36b45d98ddd090a28644fc4385964a0094271435d812e15bc4288829064e215421680ad135a057c4d382af176504964da86cb135a00ac05289b3005a26ac03582a305321d2409280d316960dc420386e106ba1ec44d8435d936200244af826d0b6614dc42382f086b31ec44d842f185e211bc23683ce85e30bc429f84731752267a178c33108ee0f3a136c7490d962cb431e864d175213f436e4125936a02944d9802d13560a8c14c82f1136a00ac05289b3005a26ac0928749135a01ac1518299145e115422984a50bfa032c136856f10aa21441bc8829106e13fc30280a10c7a22742d984ad066214f423b83c885e309d43d889b084eb02b436589ad0ade2154428886306f220a41938837134e23d439685fd0cce2b0c6d48d8a84db1ec44d84125936a02944d9802d13561d24365812484331cf443c420d839e30a20d8c15d015e226208fcbcd135a2ee42a640dd8f6634ba06bc6cb0db903562db8089075102b640a8b12814b02944da40a9812e20fa052c9ad014a032420b40a581aa1eec4d580dd036222dc2a188d711b226b403582a3053a0a6414989b104ea1e7c06985a901522c7408680ad0b6616d41ff86f90e361c4c0a9853307ee0292056c06b135609d41498299053a0a8c01580dd036222dc06980d513621e7c46c88d70b5202a458e811f021a035c1be87b50f5e140c3dd88bd0a86086403589ab04ea0a4c14c829d054603740d888b701a603544d8879f11b2235c2d480a9163a043406b837d0f6a1ebc3dd88bd135a1c6c389820d02a602b446385af07ee1be440480a4841b26ac4bb854304ca0cc4050820c843318fc09289e10142177c17283c507920c9c4cd869107ee0fd40a6835d15f22bf2056c71313560b9420d80ad094a119c197808b0bb62e9a056c7130e36140c31c88f709a6228423285cb133502a64d589770a8602a405683ff014216cc31f83310e36083625582f081ab26ac06e8977036222dc2a188d711b201ac151829913621c2c37e85b3041a1a44463827501a616a406a80a9015a0cc405084ab04da18fa06ac0d301aa2c740148001021a086460481a70bbe0e1210cc5cf0a660d64052835d008a1c4c21682190b450e1638d863e84eb105c4d6426d8e3623ca06ec06b05460a6413a80dd04da11c423d83310b661c2a136c9ad070a01ac0d882750e1e058406e826d11ae2364151829d053210244d680d3082d10262d483ff0b660cc425588f30e36174431f43859356032420b40dd935a105c03581b104da1eec13a88d711b20a8c14e82990192034c4d585a913620e14387816101ba0ffc31c85b309560cc206ec8d7019226ac46c80d319fa16a44d682a3053a0a6414981610ba20ffc0fa863f0b6616bc06e871b0e260cc4463890d08ca176c0a1438588e211ec19885b307fd09b61c2806b04ea11d43878161135a0a8c14e82990bc210341fd826d010f22541578ad90b9e227425682bf03ea021c32d8cfa84db213c3db87b904d90e1620b89ac860f16dc5ba85130d8109d648b89b0836306c413a88d1122e26c213ac97704ea03244d580d3036226b403582a3053a0a6414989b1122e14345a5847108f634ec19880a10b6618ec38d82f185e223da13ac4171359084e1578c54836326b420b83850a72135c035830708120584151829d05320a4c06989b10362145436586830f821d24238854906622a8c109827c836326c40b089ad03ea06c438e86a10d36143a0d8c161113207d44d889ad11ee23ec25587af06622ecc60585b3000a0ffc2d4827503610e1629c806b08120584151829d05320a4c48183850e3a1a8435188e916ae034c2a4438580d610240b082a30532155406989b1070a25dc28a86cb149e1d245a584710db2232c1098330870b26c406989030a72135c0358307081205844d682a3053a0a6414981f501ba17441788721169623cc3d787b50a06)) (q (ReplayFast.packedGroup 6 0x20ea315cc0518220c944dd45eb8c361f1c5408bb915260c8c1928c1280b7310c6228adb00b626d4152cbb915260c8c192864d19123614330405b854a0a6c14f86b317722a4c19189b512ae31a42f58cfb0d6a150c4d983790c5610e44d6809f02be016c63c462b96920bec5ac8c890c99116e01e8bb915260c8c1928610807b00f45e6832c807b002c22d89b1180a18ac31d861b0a121f1c62282a3182626d401e864688b730443ca85090f8e31144dd82a3136a1f0422d45d58f6a175222dcb350242309a16fc2fb0c3d00f661382fb0d7e048459a89ad16920b7c05e872f03fe0af45e38889007a297c306867712ae100c22d8d8e8cc304842008b34807b20541bc842b0112027c15784031a2600f413b83448c9b304c326463b980a18ec28482811889193660781f08c8f1ec455b463b8c560af4602861103fe0a0431d80bd056626b231dcb4905f6309a2eac5b10ba918ae60289af18861424308861b184e048459a874917010a8e60c854b0545188608c808501f9186e60c800b0a961e5a308c00b18261e52305c45d01f918063688c488bef121468b835286730b3c16086fe833f0ce40cf45f58ac2220423641c3991e164453a81c306990fc661983f08bcf245c3c844838582120a2efc5f70bbd0cce6708ceb1549067e20f83330082112207dc9ad14fa35f417480fb0096067a04cc37f013117860448d3f0b1e0ada2efc6611521176e4808a8c8ba7022455a45d1809a0cc21ddc4db0775172e2e683528ae726c427a85730df9170658b8673117a22ca2dfc2e105ba21da2ddc371055d16b634d86a4860734c418145a3861e132c66945a192ae233c1618a5d163116760f689ac8b3709dc1ec8a3c86fb1e744148d5c861726cc6b5830a80f30df403c4591983633843b8458f8856320a2c3c5d91361160e4da882714d5107615d85ba85db260c420426385da098a1f7c8c3118a1bf21f4c67114961d9415c431587de0fa45b142cd8a4a0b3420e83148aeb26bc364871e8ad71ef43e286f68aab05fc010801d003213644ed431f8b360c7a2a6c2cb0b25152604485908a7313ec36c45338e5a1a1c236451f895a0afc1f683ce8a2b2de426c88f28a1f10b420d8b228a1b3764198450b8f622e7227fc11b007603f227ec9a30eb9135e17185a0856705ec15941f7935e159c0fb44cd8082132c2118337027d12ae4dd8c5089431934440864088f706940d08b3a88ef222454444758da20b744d7425b8296057412d44738b6e33ea154c4ad05520afa238c543077911be19388f288db1cb439e89c085eb150c17a44658f923384677445f82421882228cb231361105e3b588d7148510465ea8be888130cec575440392ae07421fdc9b3057e12b418b83b1029e15d21facddd139a077a1f6c31716ed0f266b7817902fa11421e2c3cf0792146449e43998a422cd21b7c42b04f10d763ce854686430c64190430b96e60ada11ec675047a1c243818a7f11650bc63bc8763104101ee322847700f50a8e6128c3a853b002444489b08533244427e42938bf6276a13cc9551251021e5f086bc80df0c9c3d2824680c31a5469a4009801226c4685806080d70dc46f6406193620a4c14c829d054626b400489b500c2034c05e89ab015a01ac531878304da01bc53087b1085a21441bc82a3053a0a6404385f104f101be01f884700de12b44bb85eb1b4d09e60ac80ca807f07a401f85ba84db33fc3d8856e80c301844d8420d864e232a0d8c71d0da61b444654125980a152c30d40a583960832030c9ad00c203244d5806b00121e0c53189b5063600ac151829d05320a4c206840717b204944238a2b17f60292092ccaf19fe1ec4350871b0e3a1a8c4158a590a8e0f14050850b0aed02964d6884700df132c2dd81b1007e12b2030c06b0012298c4da831b00560a8c14c8723014a26ac03089770d962fec3a48b7f024901861498299053a0a8c6cd802b1a6201ac4d68bcd001226d405289ab166607b45dc8a9317aa2fa45a482fb1946303c63b8611065a304c0f8800b0f2a147c66687c707262a3c1368df70d521c8c2658d1d14d2356c5318c1900c21d8466a85f519e22ffc3e48a61160e34f429487e713e23384037426d935a0a741f68df71ab6366c0158d31136a02944d586a90a5a34745e6832d135a07b45dc8a9317aa2fa46098b4905f6328c60781f100161e5428f8ccd0f8e2ccc63b861107262a3c15380090e46338467787c90a521f6c4f88ce910aa21bc3f484cb00d6298c48e82a3053a0a641498d8511f623f4037853d02be029c623826d00c501be216852d1a3a29a45a481ed177215ec6cd8dab17f61fbc60c81b10ec233542fa8ceb17fe34f46a980f915a636d40378b0b0606323c67b8cf9171629d41b7830b03a619d4256895703ba36ea13ac0c10b1a118c125c30d12b9029600489b50e4601ac53189ad0546158c3d88a611b0a23ec21684cd1b9e211c151816d0be21632004c299053a0a8c015806b0636002412589b3014a26c43d8885106f21d24092424b936626b40308ac8824b26b426c853d145a138c42385b313fd01864d68d3b00c20e12052c9ad001226cc5a582a7014a26b400489b316960a8c14e8af502b62fc2052c4cb13ad002600489ad014a26cc14e892504f1029614e89b3005a26ac4da82a30532029401682a3053226ac13a87b11361) (ReplayFast.packedGroup 6 0x20a42d986bf02be1f9c27183270ab11aee4d589b512ae028c4278829105626cc4d88b5f1362341468589170fa112ce4da89ab0b6626c43f489b3014620a441585af0b62290440489b112ae342c48b87b11b0a1cfc44886bb096601043be4809922e09b23f4c9b1136a1afc2d9815f0fce138c6c285588fcf26d435f80a3105220ac67f83270ab229323eec9b50d7e25023ecc9b512ee1552381c70316151f5e68e852d17b91f5643585008ca305fc02089b1122e1df447888eb06722f2445643fb9b7a36fc46e8a3b11be19421dcc3b907f504ae09589aa8fa72ef43bf477d9362173c3cb835506ae04fc188877c8fa305fc2e7804117ea0cdc26683111bc21df658c877d05860b9441f873a8f7b1ef461046bb8d760c9c15c885913011f360f488e285b716cc5bc850c84c70b6c13147c989d2214a13fc27f05f11ee64da86bf0e621ee439382050d4226d427480a28f8b1644692468b97aa1a2a1e5c17b03020f2a3b1cc190ec51ef60f68c7c8f371f743cd47b983f61afc4da47b78d4228323dac79f048d1ece64786648f3733e43cd47af99aa19b23b1cc7d0ec51e9663e8cc08c6b18d45a447a3830205ec37f479b99c232823cbc18102fe2f2a336c6610cd9145e437886312c6145c48388b28f27146421c88508f230cdc20d883c8ef3245c58041fb897a07ec1bc80a283f726c40fd842d08361ec427b47718cea2d92382c18102f6198a2d0c9630e0907ee0fd82050d4226d427480a283f716cc170866302f607ec4d985370b8a2cf4187883f080227620fdc1fb102e26c20fdc2e10ee226d433189571b2a15542a1870b03fe084a0e9c1cf03a607ec2d047719a1626c22e2c9ad02f6211c29b457f8a8615fc2e2476d90da13a41ae470f8f361c3a1f0c81f07c11dae60c854b157d1d8e61087618a962eea3accc050d1d1cfe20f842d16451cf60398bde8e671a8447a472f999226b2326ccd50c990f86436805a8387333460c8bb903da0d340e183e10e53335c313472182c2299238ccd251a4e1dfc68e886519990dde1bb8bb481bf03b406f4713922a25fa241c48313551c4645489b485cf14ec173448f89b2123a387c76515c109be625826e8daf26ac57686d68e1705fc265889c8e1336f446f8dbe8e0734c463246898d1226c2380c9b5104a29aa37ec6f7019d1bee39687008df309dc6d9466d8cda1bde6708cea8dd726bc16e80c10ea51b5e1c482b68d9326b40c98a2d005e2d3235ec6d30eb11ace4d5841f0b011aa64d78a85186a0ab2352c09f100e283c533412182422fac5e6845e83b3017c028836710ea0762286c50d13591a765b5813b0dd103ce07980fd0c9e1512348c4ad075914e64bb85388d1f33042a58bba8c532d24314423389f208ca314ca690c511a2e0f68be88c8707b4321468782f62eb2340c62b150119fe22f8642895307bc0ef84a902aa012c256467d8a3210e4349467b9366057c275459d8b3a31f222dc79308b512ae30f862b0f2a2a04255409592ea0252182c2df060919b66838bfe8ccb341c60040cf9a0e033a232cb3108c919865988cf08cbf2a3c232464d951e33c21c9cc3907250cb61968c108c8f0cb4609400b865a002a191c323182118ae1918c128c3f0c8c005461b947219ea308ca39181d0486090865e8bd7048430f40a7814e26b203cc69d00f10bc617882b8873b05ec1ce43e187c21d82261c09d098503a607780e887d30fa45b245db8f5a32e2047c017011d0e461f0839085670acc4d745ad964e26d22b7c90110ad15566f489b481ab255406a42e785ce1a3a280c9610e65062e168818a88a31bec4da43ed998e26d2066c6cd17090266066809886c716b44d742f78aaa26b2140c1a30e7d0936444800881ef1e8c40e8d9c80b71e7451b403d936a00de02d803701ee1a6c4d7803d019217aa01ec03701ee00f4666805b0d3e1a5c478890509d2214c3e68d8681ef03dc01b803d199a09344ab8afb0f9a1142126c05b135e03242f540f7806e16b401b8281007a333402d8037049a26b416e89050f4e23ec5bc82f703261cbc35f8727057a1d143a68349056a0a7c25a80f7122226c207bc0f713662b240af864507da212207bc6bf0902140407b83628a0327044308500869327dc004424d80b629ec4d6403780b626b401e8ccd006e132c0bf8349029a324c1268a7b0bb628d4188842b074d0bee2748c9480b700f4666805b05f615bc17d803d199a1a6c152456f806e0a4435086a3146226c42748c5e867b1e9c2b742fb979a0cb402d8b350242309c30889ad007a33344d78c45067a31443268ca302f62eb43d3890512ae0a4433b86970fa2340c429405b979a0cb44d6862b0d721afc30d89af188a0cf4628805b184e0bec5a4817b0c8d18ae315803d05223332323c6bf151500de5e6832d064a1844621833d18a2016c01b864c8c771e9c332462b8c5626b40c0863b0d461a844ab8d588c772f3419683250c22311419e8c510c9a328c17d8a8b169118ae4d6803d199a18ac34f86970b721a6c4d7863b01920b743a9463b8f4e21b427488528c5700f466687a7007a091c666445b8f2a116a2f5c9ad05ba064c3a944ab98a20cf222dc4ab06790a9648287a711e9016e6098a80807b00f45dc8a93064617ac01e8bb915260c8c22d87c70c5626c401e845b0a121f1c02d8c45188626d44d682a503fe))))) (q (q (q (ReplayFast.packedGroup 6 0x1afc0e8829f0536064c3ec874913662b240af89b1062e22240e0893d0b0a09c2083c04d020d06563d88917064e2c8c47d82830c6905f62fd830282df205457f40ab89b60b9a027c82b0f5a1afc415882909d225ac0fd869915c500960128363136900f61758a24804b26d4010816f0022013c02084cb12ae05fc01e802502be14f426c86bf01560104265817f02be136435f82e114e60ba416a81ad15422cbc21585f7057e021409580f10c7e1cf437a85548157377427185fd0b6622a436e837908560f242fb82bf012e191405586f5160626c20b7c9b512ae00840bf803d004a1afc027816f014620ac41489b10f3a222431181950dba1e740be86bf109a1f544ab8d85094a1bfc26e891b122227041448b650ce61ab441a41959362255c0bf853d09b2236c0ca82e105d206cc2d985af0b6210bc66c82b8836726c449087f30f861efc4558210832b14f446d89b102be13640e083f512420b943e187bf197505be4da86bf0042013c012803d004e35ac29e84d903ea05bc4cb89b082df0dc420f80a3105620a4193819506721564512816f08aa1b5a0b7c17f145607ac26c85fd02be377429e89d707ea0ee426481b3084e05ba0fac02102fe00f4012853d09b226d435f855b0a9e101420584b5014620ac41483270ab2130c2fe86ab145500f64da8363007a099c02789b5004200944d8888908560a1402084cb002205fc0af84d90d7e36143d886250672216423c81f5035a168c424836506a5099e4da803d0d7e21344ab80250faa26c414288890c461e74133897b08f10a16010817f004a26d42598a73038109b635186a11ab100f6010817f136a255c01286bf009e155445f803d004a26d42aa88c3118a22fc4b7896512ae1afc42689b10f3e2c844bd850109e900f65fa8311098e2e3401e4267918222e428d84ee807b23b419c8430804b26d41b189b1051e222413689b512ae1afc4d982850d120744027842b00820084265817f0f62361448b8195067200f413381ad154211e401280970b46172a147c04f004209b44d989b512ae010419b8de1085626c444487b10ca23694679426d936a1afc42689b3136226d41364285936a1afc228426d8f3a222448e87d512ae1afc0518555090213d423c85b109d219cc5b288d3116e22ec2b9424d885a107c311423d91ba1c241ba83fa842f0a6447d416f82fe236c0b7877c838316cc271419f85d21a92046c53b0775013e4d589b50d7e198c051882b10520c9a012c025009e0e5c1cd808d0959067615c869515c505f643e886110a904f6698813c82f3323c5d8413d893e042c69e41139a6214b43ed410b8dee1992010c02113690386160843081b336f46df88dd1386232451d88e111be27a41ec85af0c2e0a3c2f940c3809614da032cce11362339c35d406389a6253a029ca7f121e23e2027c04f136100864d887b1004226c448b8b8f1602255c35f8d58809f365c6a1402588f2115c28c8ca6804326c431c89b30a7a057c4d886bf004a014c01080630e6210040ca889f13b100864d9853d033a1afc027806503d2079441f83030041019635f804f0e621e8c0ca89b3145a2de46574063883626ac0208339010a226c0788c9f10b23422027c9b30a7a26ac19c804f140620fc18787b50bb2134c0cf404f93560ce4020841b02be013c06380c310b2018c0bc844914de0192027c04f0bb101962b785d880c707040ef8b7907ed013e4d580410896106c26981c102fa05e42248a6f0add008629e801b00420c5c1ea804f0a3201aa029c9570d7e1a8c3508d58809f255c398841b06e21afc002831719360f14050874d094219042d48675047a0e1c157402988660e543744025936614f40af89b10d7e158c6c28b23152e2e7c3d888890ab220a4415826d0f6a176428a891b09a6143401289b302be1afc2ac88ff06f20a0c29e84010cc61c144318a2d108e1cbc0328217198611641d582c71be60c4414240259356044c020824d0216009431286ff00c603640708053009e005c6ee8051027a05e40148a1e8e5f211c41f830f16790f2608a8bae822726ac020833915960f242fb844b022620fc39781de827b26cc29e815f0a2a1cfc09e8cc90e691df65b189588e7f000408e8a1c8d130de435a463590c629fa0cfc9ab008210ac4d9894f0f76067c1a9851502b61212312cd850e3d113622687fe8b0f335c6758aa487970f7c5bd430386e210e45d7419d833a1ee210bc1f517420c6410b419d833a0c0c4d887b117950c0e4ab86a30d421afc6ac42678082099a0cec19d0d360c0a0cec9ab0b661afc1e583390b0e134c02081bd136206745bc8cc4833b26cc0af86bf0ab20672224c9ab08460c34224442f9366057c2ab87cd09d50f2e35186a109d21afc3a742838d7e0a0a181c9030b0d09ee617827b185907e6010801f1779072e0e581cf0d11006600b8019177900f6259817f096626ac01e817902fa06044da86bf01460ce44d580410846213c47a819f08920c342b7403d8fba26d405184b30d7e37dc59a85eb1356356c1d1882910560c9c1488ccd007a07e45e68c1917aa34443408bcd0a5a34746988dcd03da05ec1e58c4306c618d43128c5117722d7432f877b069a14a466a87af0c4e1f6c69e85911aa60c0c21746518d7e2fd419b83110ca11aee66783df0f5d12ce25989b10b5e1aec4da80a31056) (q (ReplayFast.packedGroup 6 0x36b44d28396805300a44da8815080626c201fcbed161a140201bc647150100a64da895703ea26bc160817b136200a417287b108060de4415882900ea025c1ec803f122e06dc01b8063014601042158abd075e05340ee8da51bc2118c25d82151489018e4da89b1080620a41bc81e70f62255c0fa8b9b0a8607446cc86c30992120201bc9b5136200a401b87b1080620ac414803f122e06dc5dc8a930af6255c6ca837903ce356c1728ce11a3a366c0fa89af05ba0b040bd8c451b9a32ac5ce8325199a010407084ab0d0210ac0a68c51075e07741d58bcf0622072c2948ccf02620e6c6d58d6102be3664322403f805226c401b81e707b2025c4da840306f202140fa89af05820b74093801d002e255c0bd89b3174211a42f98319008210ac3fd83af062204c401f80bd0b1a2c8c16b8ba3025613ba01fc4ed01fa00fc2a884b10aba04a425a84930cf500fe27680fd02e605d408c81290ad210fc220856c806f07d44d7817b175900a64d889b503ea26bc160817b0f62100c41588290052010421581ad122e00dc26581b7007e168c4a7840909760cd45784037835a15ec4da89571b2a00a42158037008233344d8840310520de40f387b119c234746cd81f5135e0b040bd8c451b9a36bc5ce806317720c94269802715261a046468aa11ab63144423883f177a0eac5e7830f199e14a41a9839b0b9a04e46d58bd90a320fbc23c86dd0b621b0a0dbc9031a9106b6014842b008207d44d782dd02f626cc0af853d035a132c26c85f7107e28aa0d6c9b1005206dc6ad89b302be36b44da8037199a100c414882b03ce1ec46708d1d1b3607d44d782dd058205ec0f68c451b9a1e645e68bb9064a2a4c31581ad1432074c05e8b4919a231f40f88c5107562f3c294839b199e2b645de41d383ea26bc0bd82dd0ea506b60d68ddd09a6137a0dbc9b30a7a10ac02087b1136a07d44d782c1004e06da014c9b51362100c414882b03ce14b46988ce11a3a255c6cd81f5135e0b740bd81ed188a240432c80291ab613745e68411049a245c6ca857b0a16074c20b849f183212ac3408bb90f9e31441cc85290ec61f6c03289f1133203e410d80bd16922c8c290888916b62cd41a68cd706661c6469c8b0d1b3e0d246e284e11b6236ac0e0856a843726c44da8403105620a41268917093e240428581f5135e01d44ab82dd058205ec10d84ed09ca11ac25a84a7096212ec10a86ef073a222418982b7030e251c0a685b312562d92126c90113621ec44da840303ea26bc0bd89b302be137c29e8a2d108e20fc68b824d1b75100e4da81f5135e0b040bd85170e21079e4da895703ea26bc160817b103e145c1e84029936a255c0fa89af02f614bc5eb8b470aa6157c20583d1080600a2031cddf00c62e720dbc9b302be05ec0f3817b1206114426f81b71459079e4a784d309be28b441f8151890a05420dbc1b706a900a616e817b0f3e24046558b9d16f21bbc4d9815f145a37740f3883f0a3e0c5c014451798be086a280cdc51b3e36c427040e7856e0ddc07344f580ca14a41cd412783ce049a1c3cdb10656371c1c344ef911200cc6ac44e18672289a03bc07706b5030e0f480c282fb05ec17185fd02f9030e17180c287330e6422f439b9a6214b41cd44dd873217aa1d7c08507b20eba264c4b513dd0db6673836c8987359434f89b512ae359434b8d588967121c2ec449f890e2ab2240c9b1111216c44904469840e1ae469d44578d2e340a228c3110cee255c68c4133936a207c099439b8fb60e6a225c9b302aa12742754445854e0caa217c8891855109e3a8888b0e2510064d885d70bb90fee18e8a09075d0fde6e6861c87eb1ec45e543e59b8a1112095c60902550f263a3875113810eee2438564847b2374384823d13821d1c2a2436d99ea1bf432c836c873727c41cd43978fde0e5a1cac2d507290ee60f68410842707b4109439b93320e6a183cd9f060d0eae67089b10f9e0f7c32f439b8fde03e41cbc2d517da0e561958dc5070f187415343759a9e0f921b1c5270fe10d262938db686732b4c3f8430795a636da182cd3d0fc50bd669e8d5485cf187c3ca400b80161e5216acdf70f150b366fb8530854f37dc28e429f811615da14dc5b712aa178214cc543060d0a560068cb2851f14e44da4233846626d2142c9eb098500f629d803c811b0bac04642838d7a26ba047c00d011d09fe34389ae84e31bec4d7425584aa186a133c4c905990956090861081f702fc07d4127824e09fa109c30517d10846050825481471fe405141fb8e9221da0fac0210fb9078602581e083671d2c4464151883625f203dc07b1091013e2158ba6804b00d40a84021804a00840278349096a332a0cac9f70011028e463877108d1013e0278025136222240048cca809f0094010829b053e26d435f895703a206cc01289b512ae1afc0e882a7053e0a6c14a87d91a52028c1bc81f5004a26d4051882b032a20a434a82830d7e25ac2aa896f12ca19dc4ab81d1053e07ec28b87411362222402785c109c2241c0b089e905ea0ffa0fac9ab011210ac02a8212836726cc56484c309b2057c18b82710d9216120cac021004a26d44ab86bf03a20a7c14d81b303ea00941538a31004a00842b389b5014620a4415855512de25940ca41f59366130c69d4195832a26c20d9c025052a008401f89b512ae) (ReplayFast.packedGroup 6 0x1c5dc81ed0bbe335c33086fd00ea2d040c64075983214f40af82dd03fe152c13f8bab0542356c01f80750cca04f4182821902261c0a0c6cc45166617ac4d68bcd077218ac01b8c05137631446068b49064a26ac534857d000e07b45dc85df19ae198422d84650dfa366c4d78d311b5a26cc68e852d0cda1f6c2d783c3031a09fc4d6418d9ab600fc5d880f9043232b46cf8dcd1b621c2c0fa84091431001e6cd8c45166617ac4d68bcd077218ac01b8c051376314422d8c0d064a26ac2be8465135e34c46d689b3000e306429e815f05ba07fc2a5840909b62eac5f28cd70cc21bf40c6827f135906366ad803f021604f41828075071e08bc10c407580ea3732003c9b5188a2ccc2f589ad179a0ee43158037180a26ec628845b181a0c944d5857d135e26cc4d88223136226d40f989af1356159c48185d50bb21a5c11b89af03e6311459985eb135a2f341dc862b006e30144dd8c51181a0c944d5857d08b611940bc89b11a62347429680650fb616bc1e183710ace240c4da85d90d2e37342af855313661014444849f0f62340c6668a5312be217449b8cd51236218c437894d031a2ea41e489c10f3615140038d2501420bfc2f983d300c5088e6ad85211112333459580851b9a17545838829105613a427d8487044508de40c8a1a83e726b40f989af05762912117c8c9176221a447342238ce219ac0c982dd03821bcc3768b0283e707fc4d741c3935a15940af82dd08122eca0c6c88912be246c17e4179936233841b6403f935626c4552852103e500de4d889b5006e28fc4d540379b3600fc10389b50d7226cc29e89ad135e0b740af826500ea373459985eb179a0ee42e48c19100e2d24192859d184202742b28dad0a5a34c459985eb135a2f341dc862b05ce31146668509136a1ae401b8c510cbe347429487db135e152c11f8241046e2eec3d785af02f22a0c20d8371190606320bccd5b073608644e18bb1136226ac5348bcd135a2ccc5cf83a708a2070a03ac09d135a26bc16e89b303260a1425a8385132900fe25e803f00ea26b44d989af018626d44ab853f0d1227ec4d78ad908120afa042c52d1a62347432f85290fb633846d689b319aa1ebc0428ceb0b5e36f46df89c30432127453a817880eb00fc03a89ae837f26b4171817b018617f428684ad022a043c2f94075936a11444d98359098626b40c989570d1214fc17180c30bfe0bdc2e58baf085a368a01fc4bd0b9233346228b330bd626b45e683b90c562d2419289ab14d216740f88c511a3a01d45dc81ed0ef61ebc2d785c11ab614b469882e70a12197c29487db1b5a26cc4da8d9b12ae1c4436e853f0d12088c6ad85c9199a311459985eb135a2f341dc862b16920c944d58a690b3a07c46288d1d177207b43bd82e70a12197c2948cd5135e26d44d88ce1173e33ac44484cb19aa19840bd89ab1a3a36b43858ad9055e0aec15484ad057e08bc1278dbb0a2e06fc249834b18ce323c01f42239b9a0e6c10c8dbd1b7e270c5d888e11362070c2d4842f164622244b98a470c5a218c437823c80eb17244d589b512ae240c388867700ea097c57d86dd1b7220ac3b98775088626c424385d51112266c11186850b521bc2254c4a91359172e4ab8689167917264d889ab0b8214822e3c9b10f3e1fdc48889a08ae726b45e68572885314b4214447d88fe11f430c45c184fe26b22aac555135d16be698852d1331136e5e684db135915f60f687588ae707b433f43879a621f5a1a4ccbf1369086607c843b1b36038208cc9511212086206ccdbd1b7e270c06c88e1112630aa070cd9f06920464070857b05aa36b41c3456d936a25d44aa880f077915ae21d8cad023115a64da89571b2911866de8a1908c2330a2b2c2dd0cb9030e0bd80c285ff34c429682fe8ab71e7c2f34555804226b22a7c53101f114ee3cf8b9c8a731a8c3d588f48a6314b4629452f8a5a1f7a293c257075a322c1d4451d80122f1a28dc9b311b22df228bc0170a2d137633884dc8a2f007c48f89fd18a9136e1928642807b136c01e44f583fe0aec1d98be689df0b740ff894289db26bc06589d089c3090c1148a8489bb1a5c06644c98da6209c36c449f8f3e21b4444825b10b9124e3248ca889031d242f144798da21a8437f44698bea33f222bc7a10d5e1db2220c82b192907860f481e0887f0b742e344218e921c1a20bc2bb02f6071a1ccc399135d102629e81ff05ba057c13b8c90880726bc52888390d961d244228afc854b26bc4da89771aae360c1f7425b920a115c152405795ee26ac12d80570b9210821f7c6cb0e3d0f2e35187b6872f30141cb439985760aca1cbccc106250e5619182e6836b06d41aa438f82160e6a01fcd25007d0d4e15f84ad153107ce6668626835b07cc59989ab169206b2199c6d310150c965998629135509ee67089b118a22f3c35d827b17750c4e2a58c36849b161c692421b936615f429a421589f627b2056c9f3015a29b456f41739b4205ca0facdc509c1079e5c98da30be5074e1b885670f2106b6534838e82e736b43fa8db11b8e0b341958801054d04e66d08348825733542908ccc824f1d7c3c188a311a104661b18394822733844d883cb071d038619c87f50af636b2051c81f160900fe66a8d31022604f42968d3913e203e401f40859a3a0eac27a4075936a20a43a740639366))) (q (q (ReplayFast.packedGroup 6 0x35fc087807a82b707041ff4147808a0d520a1c007136226ac1f089b4827b26b426589ab016e26cc4d883370836001c4da812b0d5e05fc1f5869b0baa140c68d84f90e1e1e0456681b5145504ae0bf802b0ace2e52088c5bb0551043e2db837f01030204101852681ff02dc3ee800681c3171c27940d98996114c4eb40cb9b7a36fc4e188e10bc9030e60289ad166617ac5e683b9181a0c942be40b7936202dc4da80a3000d02de13f89ac814b240c259406381c2018c0b18374810b366c070407b903e32fc60b8cc30cf101d636986008097084c4d6403f825633aa011c5b512320f12003c007135a26cc0118b41033d00de04880ca80631c2c15f4007935a001c4d98023033e1d244da86cb136200c401b89b51366001c0118031135a067c4d8803f136a001c4d68023013626cc0188075033d00fe56c80c3010900de6c28490806326b40cf87490d9610e420d8371177e16ec0188a510922060441f840302960afc025889d0a6e1344267811104c500c64d689b103a618e456c80c3057d008e4d58023136a28fc4d840239b3614b468e89ab14d22f341928b49166617ac4d683b90c56001c0108c05137630346988dad136626d40118c4308b631442be84650a521f6c0188bb903da271c66b866d0b5e0f0c01f852d1a62347459989ad135629a400380210bd62f341dc8c05181a2d241928d9b0046310c2be862b08b626ec62884650a521f6c01881ed1772271c66b866d0b5e0f0c03d89ad000e008420d85bb0a5a34c468e8b33135629a42f58bcd077230146068b49064a366c0118c430afa18ac22d89bb18a2119429487db006207b45dc89c719ae19b42d783c31b5a26cc4da870b051600dc265817f0e16106c2dd837113561b2c3a48421107223b447788f10b2a12b415f82a9167a0b942db8da90622131c4b98969178208b412889b108d206f42d489e10586201414380451482170a01bcc190a7a057c150811313622a946938ced0f121e3c5f683751b3e36c40fa88891432319c04b8037014901ee6e6807b135a001c0108d1d166626ac53485eb179a0ee46028c0d16920c940118c430afa18ac22d89bb18a21194294803103da2ee44e38cd70cda26c44da852d1a621f6c2d783c3016e2a943138ccd10da0d7422083ef10520c9a03dcc190a960a845528d251a720bfc070837502261e2201fcd5b007e03e45d88bed01c2367c0b98dcd1b620e1c38581f51b7a36fc50c849d14e201ec60c811280f702144d8403785c22eaa018c52d1a62347459989ad1356001c01085eb179a0ee46028c0d064a008c621857d0c56116c4dd8c5108ca14a43ed89b51b5a26cc34d83eb0f821abc481866f0506081c60c82e102be152c26d8d3b17ca027466b866d0b5e0f0c018841b06e216ec01b89b3135a34ec04e815f09b22844142818f00f500de31c89b08063356c01f8b2901f22ec46b284df17da367c50882851b62063c0fa8ddd08c1008e68e89ab000e29a45e6832516922ccc2f589ad077218ac0108c05137630341738dad136626d40188ad9023e07b40bd839707ba119429480231b9a03fc01889ad000e00844d9841b06e216ec01b852d1a6234745a489ad000e00844d58a69166600c408f85eb179a0ee43158c0513760b9c606832503da0e5c1ee84650a521f6c4d980650b5e0f0c67089b1083616ec4da80231b9a05ec56c80b701b200645618c8f0bb233ac35086a319aa0bec66640378a7a057c16e81ff09ea2eac62a8565013a00dc11d8239190503fe6ad810f199a1ebc1cd8dbd1b7e126c4d88d8501fe0362087c29112021e9c43685390d421f22083cd85010a03fe56185d881b3102415f40b789021d241b88d1d1b5a26cc4da8d2505fe2fb43fa82d506561b8415380d915e500de0bd83b303d2052464082b700920a52011c9ad15b226cc3858023006e02144d8409188aa03fa042c9ab0dc21b2c5838b230f6236141bc88631b1628546d4872d0cce085a01bc4cb0e16136456c8267066e159c20d83710982050c6f18415140a0afc154843707e62d8c20e8c6d007208ac0488b24806326d400389ab0f82008c31c89b0804726b416e89b302be14f45d5809d03fe159427789ab09b2064c3648b4d050a070c256829d096e12d42528b25061e12145e38023046a26c450f89910c6e188a003cd9b000e26cc01889ad1682067a018c9ad006e001c01889af15b226cc06184ad020a356c05b8dcd166617ac5e683b9180a303462281ed1772117c34789b10c5626ec628845b135614846668084820b26bc15d817b05c60344542841b0be2268a05bc9b3135a26bc04d817b136213645088359016e12d406580ff82b6082466e40cb8196041c15b40b7935e26b417189b309da274422a815b0412216c3b780ff09d6051c6ee82b1020a12b41188243048a02dc0f382bf085a053c1d34031935a26d44d98007006226bc04d819f00eb26ac4d682e31362240c1ac85d5160e281c23b84df105213a4243879909f60b5c10f8a1102c2174415b4031935a26cc003819f136226d40fb89030bb216e434b869f046e26bc4d6800705c6034c156855f0aa610e44d989b108360dc404d8bbf0f6216ec26f84a90be617c408789ad0662075c0ad82bf14de00c2003cc45166617ac4d68bcd077218ac01b8c051376314422d8c0d16920c944d58a690afa11944d78d311366) (ReplayFast.packedGroup 6 0xc099414398322ee40f6834c822b045401089ac819f33844d880cf02860f7c4e2412b99c226c463a812a822b04540018568826b17ac025862b03da04d208ac00302660454001855b1361045608a800313621ec46ef41158432356c6228b330bd62ee4090868118a226b40f68ccd13562f3422f8763022a03e42d780650426347208ac9b119c2087c04f80031ab626bc4d682dd160e0de41118dab02be14f40df847f08fa0f1c08a85c48447311459985eb177204843408c5119c22f3c2968d310956197c4d681ed00062f3422f8763138a033c3c681f6843f311459985eb177204843408c51179e14b469884ab0cbe26b40f68003136a2f3422f8763138a033c6ad878d183226ac5a48a69147e0d3468e87c51a722c340eb421984fe26b210bc5af05fd08564d889ab03c228fc68e41d79b3615ec19c830703ad084e4da898f15bd05a665687f502a20cac153857b02d1084639487c483f715ec0ad8ccf028e266407c843b0fde054419582a702d232b45868d3918de1ca463a8ccd19c6240429d41f79b3615ec0f9cbed0672075a0f8c1e11a7106b65868d5107ce0f8c0d6878883cf31340f0cce10499075e0a881690889070e0b18dc082571ecc1ef812a827b14b409e41b58d36346a0d9c58506c22fba0d7c04b0f7906a63d28312833b26b45e681ed138d063e1c885df19ae0a820c6c3ef135d06062f583b9135905f64d682df0d1505e66e383f682e7371416641699b8a0fda0b1cd9f1019056e66b866082a3373416a41478a520c120a1ccf50fb5033e06787da827b033c3ef413598fa07c2095c5910cc9043e6f889aa82170e0c4d940ff82fa26b2070c2151369032e26489b4816f1ea450b408f83f626ba042c6431359020600f808e80f70f741d5400798a2116c1d54003800e26d4001881f160a26c2031c9b5129a259c3604003800626b44d9819f016e3724003402b83c226b2001c9ad00f602dc00389b3135626c40af802b00f626ac53480ff16922ccc4da80b7136218e408f85eb180a0c8c4d68bcd077226ec1ca8c0d064a07b41cb83dd075605e4003813d18322ee40928cd719c2339c2c3810b0a5e152c6e686a10d4613e40018c430226349c29880630e2e1d143a683d1129a2544401808480c701ec00389ab016e26c444780ff130a29a45a48b33136a18e408f813d183226b40f68bb9179a049466b8ce10bd6301419183b913763034192839719ce161c085854b0006310c0898d270a621a8435184f9072a0f741d581790a5e373420d89b317f202145db853d0a2e35d45e2402b8bb223f401580071362223c4d580b7135a26d417082dd10b2223424a86d30da21cb408780e0805726d42ec88ff11fa223c40f8cc50f62151c48d82db10c62cb40404003816e01ec3508007136a1a8c27c89ad1362060400189ab027a223c20d89b300560b740ff871b0e3a050c66581350db2225c41881eb0aa6157c050857f0a821514187831513ca0d8432783b107fa113a001c9ab14d203fc5a48b33016e26c431c811f0bd6301419189ad179a0ee44dd8395181a0c940f6839707ba0eac0bc8007027a30645dc812519ae33846738587021614bc4d9815f0a9637340018019019626b40f489ab14d203fc5a48b33023e30640f68bb9179a049466b8ce10bd6301419183b913763034192839719ce161c08589b302be152c1ca83dd075605e400389b1111e02dc4da81810d421a8c44e8ac309f213446cd81431886044c693812b0a5e14c41e1801901fe152c4d681ed000e26ac5348b49179a301459982d905d60d245fc8ccd1a3a0edc2128cdf00c504ae6ee87b109bd032e3da85d9199a2b0c3bf817b1a4e310c29883b7021e032c4da80b70bb223f44d58007111e0b8442c888d092a1b4c368872d01c1032e07f80b70f6a33344d6863903da2ee4003888f135629a45a48bcd1b9a30146d68b33198a2fe416d8d1d019610940958cdf0ad5050e4d682dd03fe1c6c38e8537042204d209ec9b50d96160c3a485ed0e0206cc62b83d110fe0c9c325894d14fe1762042c9ad03da26ac5348b49179a03fc60280b7000e26d45998349027a333436883b7190e3474042413d935a07b44d58a6916922f3407f8c05016e001c4da8b33069233341db80851a3a0ccc4184085885210ec042812b884a14b41ba407b935a26cc03d83a101320c2a08cc7ad033903864da86e101c23432087c81f136903864318081938213cc5b4407b800e26c444789ab016e26b44d984d9066e26d40bf813d0e1604ac0af807b0da6209c2f486310db2150c04082e10a22227a040c5fd038219042508081136a046413880e08103193c0a8859b057d01ee4da80ff135a04f438589ab000e02dc09589b3136237240a18011103e057c0bf84cb111e136419b841b0f62151c03d89b10f62207c47783270f022b342788b2106b60d542d983650aae16140d781a9168901ee03d86d108f2156429e860502b501ee26589b1066e106c05b807b00020c340a3883480f726ac00380b713622fe44da80ff135a04ac008881f13662dcc0af870b04ce132c4478337083601ec0d28781159a0d6c1aa803906f60adc6f38b3d0102043c2c281690a460a643608d3710ea09a44b8896705c20bcc5cc863e80f7207c3d8854713562fe45b9815f0e1605fc265833708360ae441a82c7008a183c15b8a870e76)) (q (ReplayFast.packedGroup 6 0xc2858ac3095a026c3d8802b012a10f43c984351b460de42168d8b0be226d42db85230a4a25dc0ed8b63058e31fc15b4095822a26bc0bd80030a162b0c25681051ab6156c666852d1a3a34c46028b330bd60c8c6228bb9024226ec0038d2b19c207b4628802b136a25dc5e6845f00e201944e285af01f210ec04a8b330bd604546028323177204844dd8c4518a234740f68bcd08be01c403285af0a5a34c40038d2b1ab603e421d8ce10006156c66689c503ae2c3469c8c6f177a2efc1bc8b06812b36ac28d816914ea31c2042c02b168101c63d2876080a7000c015801901a60aec0298825104e0de44bb89170ab601c43658cfb07960834042875480e305ec17180d10576034c20d82b3040e268c601830d19062cf4038835b09c22be4636405394d6083c1594019805600642f68003130626ac4da8095135e0aec21388851a9a207c1038b370d82018c42e8053167d006600180191b5e26c200cc0191b56012e08a802b168214b400189b5054a34744d58b3314d22d246028bb904aa34c42f58323009626ec1ca89b1135a156c285850f02f6047c6668ac30626366c03287c70cbe051c2d783c3019a26b42dd8409057d03366ad810701f231140eb819d03cd02664da802b0bda000c4d882810f0e223c05184f906e20bb420d83db167a2b3415c80e109f60a7c32d4019803200ac00189b5012a02644da802b003217b400189ab135e0aec21388851a9a207c1038b37126e018c029885c813331646a64095936a00ac2f6800313561d2436d8aa319f61b2c43f8827104a25341e58533106d014e4d6886302f62a14170863f0c96014c5d44085914e033200cc0030032240c28589b080eb356c59989ab14d22d2408a8c0504aa14b469885eb0646012c4dd8003072a32941c983dd08ca019469585af01f210ec0fb401980ea347459989ab14d22d2408a8c051772095429689b51a6217ac191804b1376000c2bd839513620c4c03d8d2b012a021403a8d9b13620454001855b199a0dc420d8d1d1a6214b459985eb180a0e541918b49135629a402589bb17720954189807b1a5633840158065138a16bc1e181f705fe31bc2e0801908e6044204ac7230a423114666811f033a09ec0f085af1b360bfc1e181f2810b26ac5998a691692045408f4075968200ae4da89b1000601d440f89ad010a028c13f81ad135a034404c82e908360dc40cf809f055e042c0b08bab077e17c4664802b02ed01d64da800300ea36bc4d8407593622ee408a854b166617ac6028323054630640df8989186e044c00189ab0ab633342b98cb70c9a04cc03a80850f62000c099847b0ef213a43c989ad0a161e5c561809f06e204f423d87b10ef213a40ff81b1012a1b6209ecc4316662ee460c8115180a15cc2a58be50006156c66685eb06460a8c0df8989186e32dc3268113042a04ac10b40759ab601d407c8d1d0d7616ba099c115135a000c48b87b1180a30640df89890a962ccc5dc8573196e17ac19182a3186e0e541ee855b199a197c4d7827f15b204ca089c003022636bc4d841139362044c6ad8b330bd60454602832305460e542a58c19177204844c48c3707ba26b4042819f1b56000c2ad8ccd0ae6197c65b864d019e1e340fb41339ab626b4042819f1b5614b4698854b000626ac4d78c4503fe2f940e581fb15be3472089c9b51362044c4d6811504fe2ccc2f58c0506460a8c1ca854b18322ee40908989186e0f7400187b10ab611ec3bc8ccd0ae613a432f8cb70c9a033c21d85af0f5e34744aa87251a5d044e4d68085033e36ac00181f6810b000c0428daf1361021604281331361021608a8c0518322ccc5a489ab14d2012c4c4854b136a084c0428cb7197e33342f58323054630dc00185891a3a1ebc08989ad027a000c5538ab31652032c4d8413d988a09fc5f28d5b0422153a099c9ad03da2ee40898115180a30645998b49135629a402589890a9626d41098085196e17ac19182a3186e000c2ad8a3f199a2f3468e81250f5e084410b41138006044c6d789b0822704542a58b330bd6301419182a318322d244d58a690096262461b839507ba26d41098085196e11944d68003177207b40898133197e16246668d1d179a19343d781250e52084409e41338266044a09ec13d0a6210ea099c1150a962ccc2f58c0506460a8c60c8b49135629a40258989186e0e541ee89b50426021465b8465000626c4670855b147e339c6668d1d019e1ebc2d7843a819f34c429680ce8227000c0998113154e2acc59480cb136101d64da80750745044e2968d31026626b40f68bb9022a301460c8b33169226ac534804b1312152c4da8213010a32dc00189b10f62143c285847b0ef228fc3cb87231586087c5e684e91a3a16ec09281e11a720dd43c48113188607fc16e81b10afe1b62099c9b5135a09fc09980a3136104ce08a854b166617ac6028323054630645a489ab14d2012c4c48c37136a084c0428cb7188a2f940ad89ad04fe356c5dc8003136204ac2ad8a3f199a34745e68132819726d44ba80cb122e1de447c8b8f16be13e411988a50f09072e17481f90032072c5de857f04de0b94386421f83ae000a10cc15309722eac10381d084272f3419241bf96662f340c041ad8e721b4c3688767119504ce69881150a96306460280030e521f1469c82f501f206b40eb4115822a) (ReplayFast.packedGroup 6 0x8602082c1142210ac0c980890122008413a80fd0c9e291c2d9882d056e0ddc4d18b5500a61d72010c0910b1a1602005c373056d00164d8800500060a940018005135e342c0108d5b135a008c0cf8dab166617ac0028555180a0c8c1518395188631441ee854b18322ee4090898917761194698800b1a3a14b4695857317ca056c35d899901f210ec6ad852d1a3a34c400181e11a722c340384021935a008c174800b00321c2c20d80d10b7600841038943182a12b415f81590be201e2010c9ad00460344005801904ce106c1b8803d02fe1c2c265802b0b2e079416280208057106c1b88111095a221c0ea4023966617ac4d580050aaa301419182a3072a310c62883dd0a9630645dc812113122eec2328d31001634742968d2b135a07b4001857b16920ed4534876b02b61aec4cc8023001614b4698800518862ccc2f589ab136a15546028323054631442a58c19177204844c48bbb1a3a26b40f683b50ed6056c35d899914d22d241ca83dd08ca34ac00c817f0e16132c00189af007a0dc420d82670b7616146cd83c300560bbc2cb81e5150e0b1401c8021040e1b4c4a182e1179a063c01b86d10da61eb444480a1127a15142d885a90a0613a43bb403792b614f42958dab06d231bc69c82ff00e20dd43c48cb5199a0df4682402b803226b4385800b083616ec2c283711112000c4da89ab000a26bc08884ad057e16dc4f18b3d05ca025c1a98311005600642658011044e08ac1a881bc8057145c2a1853d03a20ef436886d3109e36042d8863d05c21c5c44c831f0e41008e6ad852101f2333421d82111a722c340118cb5070d008e1b1813902e60cac15383e51b36070a010c2cf02a6006444f81df128613541008227063a2aa2005c00501ba26ba002c9ad05ba000c4da804b12ee00640c989ab00461b2c24b846b154625444158829000a1cdc3638695023213a43d68727014e07f43a186ed0a6a086c2d04005936a008c00c8003009625dc00586cb00562a8c4158da916fe26ac0e989ad004207fc0c9870b15b2132c15d80370df20afc6c587fb0a360014187808b09ee16a402b87bb0f5a119c0a686830e2a19aa015c9b5102a1b7a011c003136a012c01189170f62137448188fb0d3e0262011c019001626b40ff83c11ab6366c0258b411a3a34c46228b33179a00ac0c080030ad230144dd80070a5a34ac4f88c51136a25dc67089ab17722b640f6803708be1e943b08dab0a36019453a85af01f201c45868d39007e31ba005c9ad05ba000c4da804b12ee00640c989ab00161b2c3a4848108d6222455c85b715462dfc249882b105201843858ad905520014161851b0a7a070418b8022801714b45998b49135a26ac5348bcd064a04d46cd80030096002c67089b5188a314403d856900ea030c68e8ce7019e01942d783c3010a09fc4d640859ab6148407c8ccd1b4e02140ce80e1177102164d68ce11a62000c0f08d39161a01c40428dab0f1210243e9409989d2034c372893e80eb26d44aa800312ee205423580cd0dc61b9c2d88b02809726b404c819f1b56000c00c807501ba074c6ad8d9b1a3a34c45998bcd001600ac151854b183206040108c05131230dc03d852d1a5627c44d581ff15ce02ac2778ce10a4233345e7804b0aa2041c0568ccf177216bc2b980f9196e0402025c9ad03fe012c00c410198e601c203ac9ad09de026400c81ff020a0f046ad8d1d179a0b740c989ab0a4202b46668d9b1a622ccc005802b05463114628807b0a5a34ac4f8819f1b5606046708003177207b4257845f0ec6040403289c50b3616bc5de8074820f2ef41b481230b3501d607c8c6f00e9041600c89b5013226b40ff83c1135621a440a838a815b000c07089b48133152c59989ab14d226b45a48c19179a0c940d780ad0042301426d8cb700560a8c61b80dd1a3a01942d7800b00f6338467380cf0a5a000c69880191b360f0c08285671ab603e46858bb9013207b4586812503e104164d681ff0096006206ec9b5000626ac40a895510260372056c003136a006405681050ace0382082c019135a07fc02540e19112245c3d88b07151220a40db40ad9b362ccc5e6800b00560a8c2a589ab14d226b45a48c19064a06bc61b807b19c231145dd8ce7019e14b416e81ff0032064c4da8d31028609fc25785990256356c05685af13e2347407c81e1189a026206ec0dd02dd034e4da8977051e049c54f40cd936a204c53c4037813600645088036813300644d585050aa2159c2ae82dd03fe132c385800300e236ac32e843f173e12ec6f240959b3626f2042c2dd003205fc0018d9b00e215ec1838dab03ea136436481630bfa0fc203acd39161a01c66568d9b0af61402029c2e11979012e16e8599032a332a005c00b005706043234019805626d400180191a9a1b345a08098803326d401580190f76000c0258aa3105620a45af89b0809726b44d7817b188a26bc4d689b5037e04540158b411a3a000c4bb80190f76301459989ab1362245c6ef850b17722b645618bcd057607b422f8095095a01c402588890a1e36ac61f85f105c201d420786a88033045401580030032369c1524019800600646d789b0803300ac0018019136a2a8c4158829064e22bc4d84019936226bc0018085019a26b41fa8019000626d46a680a300a60c02066c085003226b404ac9af02f6)))) (q (q (ReplayFast.packedGroup 6 0x26ec00340698016035a032c9b50d96002c40a86d880bf132c0b6405d81b60512025c02900e1002e00589b080770cb40be89bb18a2311455b8bb903da02aa010c0650b5e03e40f08023087632b43fa815100960caa005c06d00fa25dc00180991682296c036889700be002c01089030bb21a9c34b8089135a05ec15e89791366150c064841f00ba0c44458806900761eec13e888905a60104518830d16362b943278d0e8077150c4bc8977136602644d6800b12062d040108003019201a41b8808900da24dc20f865b07aa296c44b805d06222f144b98a5312be137c0488003007600d403982be81231acc5d4888910ba291c30687e514260d0c3cc407d8f6222244284073800600a415e8a9d089604344d1406d8016008448185d90d2e340a034c7b109be03fa005c97700061ec403985b7125e2d04005888914022f14428400b92ee000c04c854312f226b43d8800b00da01cc2db892f18be01a40a5839d09a601f2034c00300520824105808902f60af44d98431012201a426f883f057e105c0aa80df006a033437440698052022415e825307b22a5403480e7006a280407e407392ee000c04c800b135a01b452d80210a862d0449b842b000605ec34480790f62026c0bd842b0d12022405383d9108e0d1c269807315b212b2053c2bd08b20eb4188810d0456268c21882c70bb222b41108d588137000c04489b30bb2137c039809b075e0c44456822109d20b1c18689a28137000c4d9883f057e052c0aa8417044a26da03cc4d3013a010439d822b0ff901ce0bd82bd0122357c1158dea80db25dc0018a5b1682019a005c97714b6000c5a0806712ee02644d68b4102f6000c15e800b0182031462f8379085601b4269809d15aa05241ce82b7061a0eba036c977013226b44d9840912ee26cc3d88099135a137c41f816680cf10ac18782af04f21a22005c099135a2b644bb8099135a26cc04d854314b625e44bb89b30006026401089ad0016222401480890f62257c0bd82bd12e625a426988ff013a01041ce814d05920f642158a3101fa27a4039812900ce01b43788a4700f216dc44b85230b621a24414882b0116266c2f981751705026e204807d92ee02644d689b30f62137c41f8166801705ec15e800b09a62b54020842b0c420e72005c2e301360e643d8817b057a176426f873304da1a8c14985fd09d234fc560800b0c41004e009874900f9024601d81e9082d017620f83a6804b318415c402192ee000c02089771366000c04c818900ba02440578021014e22243598089057a107c58d864f056a284419b8a470c7e16cc050866915c900864bb8003015e1ec4048802501320af44d98b41011200840578521146100860208a31085603f4010842b008200e4603845c8043222454484f710a2185401040af812202644bb8003136628442c64091813225dc4d980911359002e01d8035095a002a02fc0290412174a02ec09912ee000c4d98a1100ba163404889ac80bb25dc001842b0132150c01284bb0962129c25a85670082017405787b1057a26cc56586211112148427b8a8910a21854010c829106e00844d6405d813225dc0018041094e12ec2b3818913660224508842b00ba287c02f85211461017e25380031366317c2c68297105220ac16b816d0ca60eea02ec2bd00be017456e858d01f902be00189b3057e0c5c2468165029e10ac1af402592ee000c04c814b03120af44d980b5041600942528b25006a2ff2012c02502aa26b2012c97700060264014814b01120af42a189b3016a082c05782530b6e0624218802514b602c424e88b30ce202cc4bb89b309b226b2059c22513460b1c6ac40b1891226b2057c0030296062415e89b30166038c07680af039200d459280b0816b25dc00180990052052c0c482bd168a02cc07180ed015e01040e440b1891226b2057c4a5094613aa012c97700060264014814b03120af42a180c3168a000c0a58189057a26cc01280af0162129425181c7016a00d406640258006082c0a58189057a26cc067818900060af425284a3044a122c01289a2819f061c0e28b25134603ac19040cd8632268a061c15d016603b425284a3091502fe2a8818a815b07fc49a40ab99a206a2053c371083e159c49d8341067e135c4d6409d859602b204cca5b013226bc3a48d850eb502664bb8003135a026416589791366150c044841f06e2027405f843909fe27ec5df830305ee052c1ac80ab17e602b42ec409d8132296c4d789ad0e9215844bc8977000626cc4b48543014e0272056c4d3008206f2055c003135a0b2c4d989db0862137a053c041135e21143ad82cb108e071c39d814b0292132c25680a70f621a8c35082710dc218544af84e91845029e01d841f01120b2c3598aed008e169420381910a8902764bb80030112107c1b88a5b135e1d243ad865b04d9026652d808e812b0d040cb89dc810b03d444d868c808f00ec023402b85960104265816d154200ac39d407d857a003427e807d0109022e4df8b63099e1cea042c0a101e501fe5f9824680f703246ed407981120b44292825880eb2f4c5c44071800a000c1f6405b8f3a218443d4029805226b202bc0410b45014e432881f00b5012e153809502f100fe087861309ed00e619d842b0c42118c03f80fd02360ddc5d34037813a18ba015c4630cf1008e698852d1899) (q (ReplayFast.packedGroup 6 0xb2c48080690022156c65589b316f2057c02482070a061c5c466824906361f843f2821d0a7a145c3748aab010d007e00f89b48017002c4da406780ce26d2089c25b1369043e17d89b4821b06344da40a3814626d2085c16f1369042619e89b4820f18ec4da4105853626d2081c37d1369040623b89b481ff265c4da40f7853226d207aca15136903ce6e889b481db264c4da40eb9b0a26d2074cd231369039e59c89b481c7196c4da40e1946a26d206fc9cb1369037631989b481b3181c4da40d7905226d206ac381136902ee41589b4816325c44da40a7926626d204cc9391369025636689b481231b3c4da408f8da626d2041c815136901464a889b480971b444da404996f22fcc02582cb10621ad42db8089083e2dc400e814906e20e245e280c3057e20fc2ab8049056e014408e408181061cf407e407583b226b2036c01911f223cc5f9843080d720fc20b40658b1e0104030cad70c15015e385805680a70b1c2ba40458a0626d200bc017168e0112028c5b701aa04344a2403d829225b200ec2cb0296374444b8b70802f26b44da801186e20114044841f00ca0044291806c8023011400881e90036005c0288389061626c4133803d00a601ac6858060802326c4032801d06e2012c028804507120c2c165808904ce107c0088593016a12b459e831100ea1b443698d810102011420f804b01120b2c2c984ad167a0e240a4830d056d02065f3808102760c22040c03d008a012c165817f04ba035c13987a1012101d60328371008a107c0258089059600442c98527136201441c4830b1b52225c04c882910560afc68284cc80db0f5c1d6406b83d20b2c262858b10ea27940964053883e10cc1e9812f06ce113a008c37100a601440228389061626c444480650112099c20f803d14f6081c2d38011000201ac0258a0f040e0b2c044817f108e0f5c1e984ad0296054c12985b700da13542de887505f2086405080e880db054c0a583d307ae05fc3f586ef033216fc048406b875a225c4158d0480cb012c022803d004e29ec032806b132e26c2035c267008a107c0448bf50022132c0d983a504ad019602284cd132e26c202ac09f05d2012c16580890b0a0d1415f814b043216dc129405380aa0114029841f06e2132c2dd80890d96002c6d480ab1bae211c030c2cb02fe165c6724055808a0224365800b011e032436c8829105601842414053902a01b2028c04501760d0443389f70b6626c40638035058e012c165817f00a20114063809506e2052c029806500161b2c6d480890161014e0a580451362031c04a837114f6014c008822b0452265c0584053829601144d880c7012a0b1c1b8801d0596014c1fc840500aa02244cb806b0276007a02ac4cd003d014e01e804b008a29ec0a5834113ee26c40638095006a0b1c1b882cb02fe106400f84cd01121e7420f82670a922bb425680c316c62e9422b84590e760c4466d405180a2219c4fb85b300a6291a028ca7b01ae022420f8aed16e203f402884570eda16dc0818641038e1b440e880a1039a2eaa029c41f00a3031c01a82cb01123404576401f80960afc58880990a2e16dc0e885130d8100764d8801d136a011453d8011003a081c6a589b309b226d440f86d90402080c02283e10112014c20f8aed0b4e0dec59287570212225c1d4401d804e26c4018801f08160fe4209801d1362011402589b309b2057c02a82cb02fe13342658041107e0d5c0e4814b057e01442ab4055936a207c165808907c2164c02a82bf0186014c34e847080a7014c4da40318f0e01144da8d4b103e2f4c36886d30a062abc3b48bf4803f007402282cb02fe00c44d98b73003e00c44d989b1008a02046b689b507c201d2040c0311366132c4eb401f899a007c26584230082036441f8357039225b40a58085036a28aa03ac0410d6500c64d887b1003a0114587801f01ee3414553401f859605fc00f814b1579007e2668030803b011402582cb002e007400f8b110b6e020402280750682219c2d980bb02be012c00b801f0596007458885b704ee26c44da881f1a6e305c1708269160502064d980a680eb01140258017003e0b2c00e8b110b6e28cc0a489b1136a01d40258045059626d440f8017003e007458885b7010101d615b830b000201d2040c6b7182e0202053c0a71369036e00b801d003e2c42022c003136a00144ba881f01b60ef42db856d00e2352c10386f9001e2acc4d589ad02fe132c19b89b117a60f843d6850305e21da41b889ab08360d54022832f1bce0afc42f82ef0ae1036e13f89ac81af010426680290596132c53d817f039220fc51980d3802226d2036c955001601b2046c9b506de005203ec7b1122e06da027c1ff0aba023428c807c807f064c0448463009e0c342c68a20804b0af423a803f004902465b18090813b1e6404e40d183ae36b2067c09d0bb103360f689ac8187196c0a080d4816b148c12c8171075902ce4a689b48163107c34840af903e26d2055c9b50d9600545bf865a814f207c2d6409b936a1b0435a82070133150c00585168123162c4e9407d857a14744f7407382f626b2036c6cb129501362d9804d165a12844e04069936a002c6ab401580d226d2007c9b510561b4c36c40098412066c00489ad02b212d45f8400983360af40368889002a003c0048af1135901b649889ac800f) (ReplayFast.packedGroup 6 0x744d9800d0a7a00a4008804916e6005c265800505962844044842b02fe136454b815f0176035c1bc869d064e011406988590a9a007c01b81e317c5003e0ab812d07fd003601484cb000600141658041003a26cc50880890856002c2738069011a2dfc0078da90156019c06b8dd7064e00340058003000a139c033842b011202ac6d48b7f011a00744d9802914220b1c00989ac801b049416b89ad02fe211c00981c9001a014c0a5803e8027375c26582cb008202240bf8057108e2b740e482b702960194009874910ed00a600180050f6210ac31c89ad005206840d282c70d46254c04e84d3029605241bb82af0056002c2738da91bae0e74086402b8f62000c002842b00520b1c3518953034226b40d2809d02920ddc157814b09a6068c1658089003a26cc0cf853d02be222401585b1106a081c28b83ff057e180c02340298006001431c82cb008226b400e89b30f6210ac01484d3099e134447a873309be2fcc52a8a9702be16ec1b887eb158a2cf404d8311107e1ffa014c0110006001431c82cb008226b400e89b3085606f40a6802901ae29540228bc302c200ae3d8801d136626b40018005002210ac01480bb01ae0c9c28a8379055e11bc31c8041059606f40a58089111200ac4d68041059606f40a5802d001604346d48bc5073900b64d6853d10b2009c5d5850d06ae025c6c4402b964604b401580890016043407a8da9005a1854135402b833e14f442c8bab05b634b2014c639135a010416581bd02962724034853d152e009c1c483710d8a0c34664896d113a253c040822b022100763d88003000a10ac48b8d0b059600a400b80eb002e245c00887b10006001421588fb0ac62a5c1bc802b0006001400887b10856342c48b85cf11f6007400b8563152e0de40188311055e2c8c44488ff0596010425f89ad15420ca4385805700f2362c17285b708e60774098801f039e16ac2ee84010fd900c6157804115620ebc25f8c7b135900ae0158797135900ae6858041122e1ec42e78357059610c4550873b0cf2375c4d684730a4a08ac28b859b02d637ba014c81700da2e745c78779135a2fcc0a58a55158601a460e80290b761c8c4da4029803e01e41b880ea803b000c00280111a1600ac48b87b10b9e0104215801d002e020c583401d803a02241bc82af00520b2c0208335097e2a8402f80608053092c014402b85960524568402981120b2c03085971359007602482cb008200740148335097e017c56b8038805302241658041180e257422e830d0b3603f403080b9005500460088003000a0b2c0448029002e016c018800b09ce01a400a800f01ae02cc0288327187a244448d89c10e861c9c2368b668063000c0088029002e038400289ad01120b2c0cf809f1366069c08186a10d46041c06e811714aa195c5848c850cfa00d402a8377079900a64d689010ab600c40cf89b28023000c00287b1005224044d685d90e6614e40758a55002100c600585d900d2003c06b8326805324044448029002e04ac31187b10a0e214408480eb000603fc514800508560224165803d040e012c27380f3014e03a441a88fb1366010c3e5853d135a2de40788bc10e7a05fc0af8129006100f6444801702561ec4283810901d6000c07f8a29000a10ac04489ad02fe22440d38b79136628c4016849101da0b8429e815f14562eac34e80a880631a7415f4029805218e43d88895002e00c4025808f008a03643f080de806318e400b805b0f62225448d891100521a6c01e886b00621cac4e087450e4d00f631c80170c4500c605986b508d602ec14483e880531a6c05b40038062139c3d880d5110602bc42e82070052012c047804d00c6009c00b8003008210b4057803d027e134c2ec87670b7500f63d88017019626cc4d6815f00060104165842d015e016430988350b3e15240d280010f022b34362835b0ade134426f80750af20afc5f380f7007a020202cc00300820b2c2d2806f0d460c9c2ed8001062202242cf835b0bde01640a48bda80df000c0208017135a0b2c2ec80cf09a615bc0a5814906ae0214063844880c71ec406a80170c710136057808f00961ec406a898b002e01ba018c7b1110602bc42e80d5000635344d980310fba1ad42db8089009a26b4436842d0f62005c5b88aed052205241bd8011158e03ea026c7b101aa000c05786b50112220c42e828d0b6e1b640588543106229ac03187dd006235344d982cb085a005c5b88149135a057c07286090c1a185444f8bab014215dc0398017135a1ec44af85b71366220c35086a317e6176c02688a509bd01364d680410662077c2d981ab009a19042fb837b00c901ce37f85d9012601cc56140939366057c02082cb11e6176428a885905b6134c5d585f701420afc09680930c8103960208a3115da2bbc224840d01c900c63d880d5000602bc3ee801c8007000c0188018825b267430480f0825706940dc81bb01b104a616581e9193100ae0c2802a803b022400e89b480270304009407586d601d208bc1171369049e00581da824b002c2fc4123925a26aa056c0ad135d030e04480c3136904860648ae91369011e02389aa81a707fc069411f857a2c6a08ec00b03b504561bc81148237021c58a4119810e2522038c0871b4d00a60148070822b0c444178b3c810f00a40384049805201c2008c9b50d46))) (q (q (ReplayFast.packedGroup 5 0x14215837901060aba002c005135a26c4051827f0005003e6dd89b4801b279c4da40078b1a022421580fc8003000400189ae80030064020800700321e9c0088007001a000400c8901196226b45bc8089001e10ac00c400f801e211c0b389b30a1626c2008ca010022006462f89b08023160464a89b0801f038c08a8bc08003001c1488901010e003c00c82cb0002268c07380110032003c00089a30596039c00387a700fe0a444808311115a1a9c1a78328802300440dd81b9034a1d9408e89f51ab208b4353871d0daa111c1c6400180020c34008c0870032008400387a719620a4403f8071001a006416589ad002a004c00d8087011216dc291852503fe0974139801f0a8600442a18007135a32c400c82cb0112003405780990226147c13681c7148a07ac0ba83fa8023225c38e827f00221a4c09085190a3d007e2db8007135a1e9c03f8019059600343608113003e071a010c1ff16a1007e423842b1679005608c8018802726b40358ab70f3209fc08089b0801f00640038013000626bc062800f0c4626c2007c42d001d004e4d68007120226c43cf827f0e66001c4d88aed058e043a006c003001a001c00980111359004e5f982908023325c4d7400f90da048a006c00706f226c400c801118be26ba003c00706f226c41b887b111122142003c9b1001a006402482cb180a333468e854b0026001c001827f1359001e6ad80030f6226bc6228a8b019a2d2408082df064626b45e686eb05ba104401d84e51376001c0628c5f001e035c0578c190f3234c44c48bb90a5a34ac13d8bbb19a216bc3b580f90029007624c89b90115005668e81e11b3627c4010802301a1004e0ff8003135d003e00c8049059610ac04480b5001a002c4d8800f020a005436e89af0122009c00e82ab09ca00942a9818301de26c40068019001e0b2c21580410b761264009801f00020adc4d68b6315b9009600c801d00161b7404a809104fa00544d78937011210ac08e80d7055e26b422e899d004a08144448a46804b00944da4027802a26bc00c82cb008203f4577811f017a2c8c444811d0c1200ca00fc0a5011626b200ec015135e10ac05e8889023a16c452382af1339005e1bc83ae8027133c635400f80e2000c4d7400d935a05ec4d78003936226b4008800d0746081c001801d1366020c29e8b1f000a1ec42158a970136005c31c810b0a8e012400282cb00820e24013808906e228c4419859f15de101c00783cf062e0c6441f8cc90899003e1cf8076801b00a40088003000a022400e89b3085601041658017001a14f44d684d9152e067c0af801306f21a7444485b11646034c00740138006) (ReplayFast.packedGroup 3 0xc4d78013002a03240058851111226c2005c9b1000a005400180110d6210ac4448379135e030406282bd135a29242a88017024e16c4523800f000a000c4d780150192004c44488550c12002c28d842b0112003432a8aee801f14f40028003135e021c15e89ad14921544027819305ba02240ff8b251456138c20481ef00ba00bc00782bf026e053c2474017800a26b40c982dd057a021c0ff8549011216dc06180e301b6046c1e9827304c216f45d94015800a000c00889af057a02b44d640138f6226c2008cb410001001e0028083000202fc0c9808906f20af421580110e1601045d3801707e60c3400e80068023)) (q (ReplayFast.packedGroup 1 0x13bc4d8810111120024006858d01ae35ac03e8006800300140008003135e26b416e801302f61d4c03d89b0801b00140098003135e0324428400b800a) (ReplayFast.packedGroup 0 0xa004c00189af03fe0af400589ad000202b45248bd10aba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008240800000000004000840000000004001000a0600000a0200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008240800000000004000840000000004001000a0600000a0200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008240800000000004000840000000004001000a0600000a0200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 55, 77, 78, 85, 87, 100, 114, 154, 159, 174, 219, 226, 229, 235, 250] 0x40008240800000000004000840000000004001000a0600000a0200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j16.mp hpred)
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
