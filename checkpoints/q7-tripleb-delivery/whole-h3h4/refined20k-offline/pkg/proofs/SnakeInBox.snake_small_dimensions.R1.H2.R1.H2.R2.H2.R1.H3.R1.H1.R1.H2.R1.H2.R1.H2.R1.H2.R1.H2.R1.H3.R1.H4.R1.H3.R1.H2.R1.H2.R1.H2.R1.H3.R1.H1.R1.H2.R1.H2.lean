import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x12d82a))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x15e27c4788b) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xc214426849) (leaf 0xbd5732e4)) (leaf 0x17e2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0xee1cc2b837) (leaf 0x10de14426))) (.fork (.fork (leaf 0x102145) (leaf 0x2023e440879)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1f63d479873)) (.fork (leaf 0x1b62744d88b) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xdb5af24a)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021c437869) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x13a2540e815)) (.fork (leaf 0x1d22c454889) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1e23a4738a9)) (.fork (leaf 0x13e2644b893) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x121812)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1fa3746689d)) (.fork (leaf 0x19224444809) (leaf 0x118629450))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1ee39c6b8c7)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x17e2844f897) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xe75c738c)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(prev h 15 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e6354698c3)) (.fork (leaf 0xda1942682d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x640a813024043084)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1a625c49883) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xc4d82302)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1da394568a5)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1422744a81d) (leaf 0x145e84506))) (.fork (.fork (leaf 0xd619431823) (leaf 0xe0dba24c)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xea1cc32835) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1622bc1882f)) (.fork (leaf 0x17a2b45582d) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1b22644b889) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x123896)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ce394718a3)) (.fork (leaf 0x15a2744688b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xb4561234)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x2023e46c8b9)) (.fork (leaf 0x14227c4e821) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xee1a433863) (leaf 0xee5d53a8)) (leaf 0x1181cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 13 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(prev h 17 6 (by decide))⟩,(bitC h 36 1 5 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1a233448851)) (.fork (leaf 0xe21b43582d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x5b036)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1de3a473867)) (.fork (leaf 0x1a224446889) (leaf 0x13c848))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xc157b2f4)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1be36c6985b)) (.fork (leaf 0x102a03) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ba3544e895)) (.fork (leaf 0x1de2bc5582f) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1b627c4d81b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xdd5b3364)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1b235c63857)) (.fork (leaf 0x1e61dc39863) (leaf 0x105603262))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x15a29416825)) (.fork (leaf 0x1762b45588b) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1e23b4728cd)) (.fork (leaf 0x16e27c4b817) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x122894)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3bc3f8700df1b43586705e)) (.fork (leaf 0x15623c45883) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1ee3cc738e3)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xea1b432845) (leaf 0xeadce252)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 4 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(prev h 12 7 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 111 [112, 109, 107, 103, 127, 47] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 16 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1e636c69893)) (.fork (leaf 0xde1ac3384f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1322240c809)) (.fork (leaf 0x15229c52889) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x16a2744c895) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xc8589310)) (leaf 0x1f62f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ba36c6689d)) (.fork (leaf 0x12622c41803) (leaf 0x115623444))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x17a2ec5a8b3)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xe3dc037e)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1c23646a8c9)) (.fork (leaf 0xf21dc39857) (leaf 0x133836))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xbe15c27847)) (.fork (leaf 0x17a2b45282d) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023c4748d1)) (.fork (leaf 0x13e2744d893) (leaf 0x13de74282))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x124898)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1da3a4728a5)) (.fork (leaf 0x19a2744680d) (leaf 0x13a844))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xb8569236)) (leaf 0x17a2d459835))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x14227448821) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xf25dd256)) (leaf 0x1da3746684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 6 7 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(prev h 14 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 2 3 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 18 7 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1c234466891)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16224447889) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xbf57723a)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1be3746d8cb)) (.fork (leaf 0x106a0b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1de2c45788f) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x17627c4d88b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xdc5b1360)) (leaf 0x118a2f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xee1d439863) (leaf 0x103e00260))) (.fork (.fork (leaf 0x10813d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1762bc568ab) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1d239c54869)) (.fork (leaf 0x16e27c4b893) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xce595242)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x11e23445883) (leaf 0x1378be))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ea3cc6a8d3)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1be27c4b88f) (leaf 0x14d693524))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x1298a2)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 4 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(prev h 12 5 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 8 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1b635c69893)) (.fork (leaf 0x10216d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x12620c09803)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1aa2644a893) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xc6d8623e)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x2022043f841) (leaf 0x114621440))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1622bc568ab)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1f23d4798e5)) (.fork (leaf 0x17a2744a88d) (leaf 0x1448d8))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xe2dbe24e)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1f23646b8c9)) (.fork (leaf 0x102175) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1722d41c835)) (.fork (leaf 0x1622b45288d) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1722844c889) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xd5da4246)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e639471863)) (.fork (leaf 0x19a2744888d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xb6565234)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1c22844e899) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xf05d9256)) (leaf 0x1da3346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 14 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 10 6 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 18 3 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1b43584d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x6a054)) (.fork (leaf 0x10f1a5) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1d239c638a7)) (.fork (leaf 0x340580a012223846010) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xc357f23c)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b634c6585b)) (.fork (leaf 0x1021f42e83d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x14227c4e89b)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e634c59873)) (.fork (leaf 0x17a2744d895) (leaf 0x144e82502))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xdfdb824c)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1be35c69857)) (.fork (leaf 0x1e61cc29833) (leaf 0x106e06262))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xda1ac1682b)) (.fork (leaf 0x1762bc5582b) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x111197) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xd1d9c336)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x2023846f8d9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11de34270))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xb255d2b8)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ee39c5b877)) (.fork (leaf 0x14227c4e899) (leaf 0x1478de))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xecdd2254)) (leaf 0x3943a86d0cc1963084504a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(filled h 41 (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 13 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 17 3 (by decide))⟩,(low h 101 [102, 97, 109, 117, 69, 37] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ba3646a895)) (.fork (leaf 0xde1ac2782f) (leaf 0x1308b0))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xba1340e80d)) (.fork (leaf 0x1622a452889) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1d239c728c9)) (.fork (leaf 0x1aa2744a815) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xca58d240)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ba3546689d)) (.fork (leaf 0x18624c41803) (leaf 0x11762726c))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1f63cc5d8b3)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xd219431845) (leaf 0xe5dc4250)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1b235464859)) (.fork (leaf 0xfe1dc39857) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x20238440861)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x10a131) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x13e2744d81b) (leaf 0x13f677282))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xd95ab248)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1d239452865)) (.fork (leaf 0x11718d) (leaf 0x125643484))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xba56d236)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023f47d8bd)) (.fork (leaf 0x15629c51883) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xde1b435863) (leaf 0xf45e1258)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 15 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 4 (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 11 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 2 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 19 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e2344668c9)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x12223c46889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xc214426811) (leaf 0x11d80a)) (leaf 0x16e2cc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1101d9)) (.fork (leaf 0xee19c2b837) (leaf 0x10e615428))) (.fork (.fork (leaf 0x105145) (leaf 0x2023fc4087f)) (.fork (leaf 0x1622bc5388f) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ea3cc59873)) (.fork (leaf 0x17627c4d893) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xdbdb035e)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1021c436851) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1f23a4738a9)) (.fork (leaf 0x16e27c4c897) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0xcd593242)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1c237c6d89f)) (.fork (leaf 0x19226444809) (leaf 0x118e2a452))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1b235c6a8d3)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1be2844f88f) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xe7dc838e)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(prev h 12 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(inc h 8 3 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(prev h 15 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1b635c698c3)) (.fork (leaf 0x1da1b42682d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16e2bc538a3) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ee39c53867)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x11f88e)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1c23746d8cd)) (.fork (leaf 0x2022043f879) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1de39c578a7)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ba2f45089d) (leaf 0x146685508))) (.fork (.fork (leaf 0xe619431823) (leaf 0x12781e)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1b235c6a899)) (.fork (leaf 0xfa1d432835) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1da2b45582d) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x10e1ed)) (.fork (leaf 0x1722644a889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xd4da2246)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e6394718c3)) (.fork (leaf 0x19a2b44688b) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xb5563234)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1c22844f891) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x12b826)) (leaf 0x1a23346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ae354698c3)) (.fork (leaf 0xda1ac3284d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x6604c)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1a228448889) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x11e88c)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1be36c6585b)) (.fork (leaf 0x1021f43a85d) (leaf 0x11161b268))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1de2bc4782f) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f63cc59873)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x144681286))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xdedb624c)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1b235c4b857)) (.fork (leaf 0x1e61cc31853) (leaf 0x105e04406))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x7e0dc17827)) (.fork (leaf 0x1762bc558a3) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1e23b4668ad)) (.fork (leaf 0x10d197) (leaf 0x140850))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xd159b244)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x116a2b)) (.fork (leaf 0x19626c45883) (leaf 0x138840))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xb155b2b4)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xda19422825) (leaf 0x12a824)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 13 3 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ba354698c5)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x19222424809)) (.fork (leaf 0x1722a453889) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x120890)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1c23746a89d)) (.fork (leaf 0x18622c41803) (leaf 0x1368bc))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x17e2ec5b8b3)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14968b514))) (.fork (.fork (leaf 0x101163) (leaf 0x128820)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1c23646a859)) (.fork (leaf 0xf21dc2b837) (leaf 0x10c611266))) (.fork (.fork (leaf 0xca12422843) (leaf 0xbe16c2b853)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x2023c4688b1)) (.fork (leaf 0x17627c4e89b) (leaf 0x13e675282))) (.fork (.fork (leaf 0x10815d) (leaf 0xd85a9248)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xb956b236)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x110a1f)) (.fork (leaf 0x15629451883) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x12c8a8)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(bitC h 48 0 0 (by decide)),(pinD h 15 0 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 2 5 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e234466891)) (.fork (leaf 0xe21b435865) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x5602c)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x14224446889) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xc05792f0)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1be3746d85b)) (.fork (leaf 0x1021e434839) (leaf 0x110619268))) (.fork (.fork (leaf 0xce12423843) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1de2bc5588f) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xdcdb2362)) (leaf 0x2023045e8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x1be3646b857)) (.fork (leaf 0x1e61d439863) (leaf 0x131832))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x7a0d416825)) (.fork (leaf 0x15e2b45582b) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1d239464869)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xcf597242)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x15623445883) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1d239c728e3)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1468dc))) (.fork (.fork (leaf 0xda1a432825) (leaf 0xe9dcc252)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 4 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(prev h 12 6 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 8 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 16 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1e635c69893)) (.fork (leaf 0xe21bc3582f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x18620c21803)) (.fork (leaf 0x1ce2bc53827) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1aa2744a893) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xc758730c)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x2022043c861) (leaf 0x114e22442))) (.fork (.fork (leaf 0xba14426845) (leaf 0x17e2ec578ab)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1f23d4798b5)) (.fork (leaf 0x17a2744a81d) (leaf 0x148689510))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xe35bf24e)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f23646b899)) (.fork (leaf 0x10a175) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x20230440841)) (.fork (leaf 0x1da2c45688d) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x2023c4778d1)) (.fork (leaf 0x1b22e44c889) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xd65a5348)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e639c718a3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x11b806)) (leaf 0x1161b3))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1822844e891) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xf15db256)) (leaf 0x19a3144684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 6 5 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 14 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 2 0 (by decide))⟩,(bitC h 24 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 18 5 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xda1ac2682d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x610a212422843084)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x16625449883) (leaf 0x12de54278))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xc3d802fe)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f636c6585b)) (.fork (leaf 0x1021fc3b86f) (leaf 0x13583a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1422744a88d) (leaf 0x145683504))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xe05b924c)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf21d439835) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xde1ac1782b)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1da3946686d)) (.fork (leaf 0x1422644b889) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xd2d9e33a)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1e639c728e3)) (.fork (leaf 0x15a2444688b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xb355f2bc)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1822844f89d) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xeddd4254)) (leaf 0x10f1cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 13 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 17 5 (by decide))⟩,(bitC h 36 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xde19c2782f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xde13c1780f)) (.fork (leaf 0x1d22a452889) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1d239c72869)) (.fork (leaf 0x10f195) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xcb58f240)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1fa3746a89d)) (.fork (leaf 0x13224444809) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1da394668c5)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x14227c4d897) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1ca1a432863) (leaf 0xe65c5388)) (leaf 0x1101c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1f23646a859)) (.fork (leaf 0xee1cc33857) (leaf 0x10d613424))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0xde1ac33863)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ee3d479873)) (.fork (leaf 0x1b62744d893) (leaf 0x142854))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x12581a)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1da39462865)) (.fork (leaf 0x15e2444788b) (leaf 0x126645274))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xbc5712e0)) (leaf 0x1722dc59837))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1c62cc51883) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0xf55e3258)) (leaf 0x370680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 114] (by decide)),(prev h 15 4 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 19 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1c2344668c9)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x2023c460881)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x15e27c4780f) (leaf 0x13b846))) (.fork (.fork (leaf 0xe214426849) (leaf 0xbdd742e6)) (leaf 0x16e2cc53897)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x10e1d9)) (.fork (leaf 0xfe1dc2b837) (leaf 0x10e615266))) (.fork (.fork (leaf 0x103145) (leaf 0x2023f44087d)) (.fork (leaf 0x17e2c4578ab) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14167b284))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xdbdb024a)) (leaf 0x17e2dc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021c437831) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xee15c1b817)) (.fork (leaf 0x1d22e454889) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1ae2644b893) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x121892)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1ba3344e85d)) (.fork (leaf 0x15226444809) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1ba36c668cb)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1be2844f897) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xe7dc8250)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 3 7 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 15 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e635469893)) (.fork (leaf 0xfa1b42682d) (leaf 0x12f82e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ee39c63867)) (.fork (leaf 0x1a626c49883) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x11f80e)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1c23746d8d5)) (.fork (leaf 0x2022043f87d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ea3945a8a5)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ba2844e88d) (leaf 0x146685286))) (.fork (.fork (leaf 0xe619431843) (leaf 0xe0dba372)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf21d432835) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x720dc1a833)) (.fork (leaf 0x1da2b45588d) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3d83f0780ed1d43305606c)) (.fork (leaf 0x1422644a889) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xd45a1246)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ce39471863)) (.fork (leaf 0x19a2744688b) (leaf 0x139842))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xb4d62234)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1822844f891) (leaf 0x148860))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xeedd63aa)) (leaf 0x1da344668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 13 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 118 [117, 120, 126, 102, 86, 54] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(prev h 17 7 (by decide))⟩,(up h 102 [101, 104, 118] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfa1b435865) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x5d03a)) (.fork (leaf 0x1ca2b452825) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x16228448889) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x11e80c)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x104a07) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ea3545a895)) (.fork (leaf 0x15e29c4782f) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f63cc69873)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x12681c)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1ee3646b857)) (.fork (leaf 0x1e61dc39833) (leaf 0x105e04262))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xea1941a825)) (.fork (leaf 0x1762b45582b) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1e23b4728ad)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xd0d9a244)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1101df)) (.fork (leaf 0x19623c45883) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xb0d5a2b2)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xeb5cf252)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 16 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1b235469895)) (.fork (leaf 0xde1ac3382f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x15222414809)) (.fork (leaf 0x1622a453889) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1aa2744c895) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x120810)) (leaf 0x17a2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1c23746a8cd)) (.fork (leaf 0x14622c41803) (leaf 0x13683c))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1ea3cc5a8b3)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14968b288))) (.fork (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xe45c124e)) (leaf 0x1ca35462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c23646a899)) (.fork (leaf 0xf21dc39837) (leaf 0x1338b6))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xde19c27847)) (.fork (leaf 0x1da2f45688d) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x2023c4748b1)) (.fork (leaf 0x13e2744d88b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x10615d) (leaf 0xd7da8248)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1da3a472865)) (.fork (leaf 0x19a2b44680d) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xc214427849) (leaf 0xb8d6a236)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x10ea1b)) (.fork (leaf 0x14e29451883) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x12c828)) (leaf 0x1da3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(inc h 14 7 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 2 4 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1c234466851)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x87)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1a224447889) (leaf 0x12964b276))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xbfd782ee)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1f637c6e8db)) (.fork (leaf 0x1021e43a859) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1da3345688d)) (.fork (leaf 0x15e2ac5388f) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14267d284))) (.fork (.fork (leaf 0x10aa13) (leaf 0xdcdb224a)) (leaf 0x2023045f8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1e61dc3a873) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1422741081d)) (.fork (leaf 0x15e2b45588b) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xced96242)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1be36c6b89f)) (.fork (leaf 0x13623445883) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1f63cc6d8d3)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14685c))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xe95cb252)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 4 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 12 6 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 8 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 16 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1e635c698c3)) (.fork (leaf 0xe21bc3584f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x14620c11803)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x16a2744a893) (leaf 0x13e84c))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xc758723e)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x2022043e879) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x17a2ec568ab)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1f23d4798d5)) (.fork (leaf 0x13a2544681d) (leaf 0x148689288))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xe2dbe37a)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b235c64859)) (.fork (leaf 0x108175) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1722dc1c837)) (.fork (leaf 0x1622b45282d) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1de39c5786f)) (.fork (leaf 0x1b22844c889) (leaf 0x141852))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xd5da4346)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e639c718c3)) (.fork (leaf 0x19a2b44888d) (leaf 0x12263d272))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xb6d66234)) (leaf 0x3642e85b0b416628849032))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1422744c821) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xf0dda256)) (leaf 0x1ba3346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 14 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 10 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 1 7 (by decide))⟩,(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 18 4 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b6354698c3)) (.fork (leaf 0xfa1b43582d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2102202402803004)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ee39c71867)) (.fork (leaf 0x12e25449883) (leaf 0x12d653278))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xc357f2fc)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1f636c6589b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x17a2744d81d) (leaf 0x145683286))) (.fork (.fork (leaf 0xce19431843) (leaf 0xdfdb836e)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ae34c63897)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x107607262))) (.fork (.fork (leaf 0x10ca17) (leaf 0x7e0ec1782b)) (.fork (leaf 0x17a2b4558a5) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1da394668ad)) (.fork (leaf 0x13225c4a889) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xd259d338)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x2023846c8a1)) (.fork (leaf 0x13a2444688b) (leaf 0x11e635270))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xb2d5e2ba)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x112a23)) (.fork (leaf 0x14227c4e891) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xed5d3254)) (leaf 0x3943a8670cc1963084504a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 13 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 17 4 (by decide))⟩,(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b235462895)) (.fork (leaf 0x1de1bc3584f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xda1341680d)) (.fork (leaf 0x1722a452889) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1d239c728a9)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xcad8e240)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ba3546685d)) (.fork (leaf 0x18628c41803) (leaf 0x11762744c))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1ba354668c5)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1458da))) (.fork (.fork (leaf 0xd219431825) (leaf 0xe65c5250)) (leaf 0x38c358670c818e30843046))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1dc39837) (leaf 0x10d613266))) (.fork (.fork (leaf 0xca13424845) (leaf 0xda1ac32863)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x10b131) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1762744d893) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xd9dac248)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ea3b472865)) (.fork (leaf 0x13e2444788b) (leaf 0x125e44274))) (.fork (.fork (leaf 0xe214427811) (leaf 0xbbd702de)) (leaf 0x1722dc59897))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1662ac51883) (leaf 0x14a864))) (.fork (.fork (leaf 0xde1b43582b) (leaf 0xf4de2258)) (leaf 0x3b0680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 15 4 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 5 (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 21] (by decide)),(inc h 19 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1a233464851)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x85)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x14224447889) (leaf 0x128649276))) (.fork (.fork (leaf 0xe214426811) (leaf 0x11d88a)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x134838))) (.fork (.fork (leaf 0x109145) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17e2c45782f) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1f63dc79873)) (.fork (leaf 0x1b627c4d893) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xdc5b124a)) (leaf 0x17e2bc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0xba16c0e81b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1d239c64869)) (.fork (leaf 0x1ae27c4c897) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xcdd94242)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1922a444809) (leaf 0x13783e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1ba36c6a8d3)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1f23dc738d7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x129822)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 12 5 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 8 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x11620c05803)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x13a2644a893) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xc658523e)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x2022043f861) (leaf 0x11462126a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ee39c5b8a7)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x17a2844e81d) (leaf 0x144858))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xe25bd24e)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b235c6a859)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x7e0ec1b833)) (.fork (leaf 0x17a2c4568a5) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1e23bc738af)) (.fork (leaf 0x1b22644a889) (leaf 0x13be70280))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xd55a3246)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e6394718a3)) (.fork (leaf 0x15a2744888d) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xb5d64234)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1822844e899) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x12b8a6)) (leaf 0x19a32c6284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 14 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xda1ac3282d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x6704e)) (.fork (leaf 0x10e1a5) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ee3a473867)) (.fork (leaf 0x1a22c448889) (leaf 0x12c651278))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xc2d7e23c)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1021f43685d) (leaf 0x11161b434))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1be35c4f897)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e638c69873)) (.fork (leaf 0x1422744d895) (leaf 0x144e82286))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xdf5b736c)) (leaf 0x1a631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1be35c698c7)) (.fork (leaf 0x1e61cc31833) (leaf 0x106605262))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1762bc5588b) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x110197) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xd1d9c244)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x2023846f8dd)) (.fork (leaf 0x1962ac45883) (leaf 0x1388c0))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xb1d5c2b6)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14785e))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x12a8a4)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(filled h 38 (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 13 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1aa34c62895)) (.fork (leaf 0xfe1bc3582f) (leaf 0x130830))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1d22a453889) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x133e604be))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xc9d8c240)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x14624c41803) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1ee3cc5b8b3)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ea3cc72875)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x10c163) (leaf 0x1288a0)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1f23646a8c9)) (.fork (leaf 0xfe1dc39867) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1b235c2c857)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x10915d) (leaf 0xd8daa248)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d239462865)) (.fork (leaf 0x10f18d) (leaf 0x125643274))) (.fork (.fork (leaf 0xc214427811) (leaf 0xb9d6c236)) (leaf 0x1722d44a835))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023f47d8dd)) (.fork (leaf 0x16629451883) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xf3de0258)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(bitC h 48 0 5 (by decide)),(pinD h 15 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 4 (by decide)),(inc h 11 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 2 6 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 19 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e234466851)) (.fork (leaf 0xe21b43584d) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x5702e)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1de3a4738c7)) (.fork (leaf 0x16224446889) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xc0d7a2f2)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ba36c6585b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x110619430))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x17a2d44e895)) (.fork (leaf 0x15e2ac4782f) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1f63cc71873)) (.fork (leaf 0x17627c4d81b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xdd5b324a)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1b235c63897)) (.fork (leaf 0x1e61d439853) (leaf 0x1318b2))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xda19416825)) (.fork (leaf 0x1762b4558a3) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1d239454869)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x122814)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19623445883) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ea3cc728e3)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xd219422825) (leaf 0xea5cd252)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 4 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 12 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 16 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e636c698c3)) (.fork (leaf 0xfe1bc35867) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x12222408809)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1aa2d44a893) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xc7d8830e)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x2022043c841) (leaf 0x11562326a))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1722dc5a8b3)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xe3dc024e)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b235c4c859)) (.fork (leaf 0xf21dc39867) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xda19426845)) (.fork (leaf 0x17a2b45288d) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x2023c4768b1)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13d673282))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x124818)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1da394718c5)) (.fork (leaf 0x15a2744680d) (leaf 0x12363f272))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xb7d68236)) (leaf 0x1722d459835))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1c22844e891) (leaf 0x149862))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xf1ddc256)) (leaf 0x1da3746688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 6 6 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 14 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 2 2 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 18 6 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b635469893)) (.fork (leaf 0x1da1b43584d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2402803004003004)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ee3bc73867)) (.fork (leaf 0x16625c49883) (leaf 0x13d84a))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xc4581300)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1021fc3783f) (leaf 0x1358ba))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f636c5d89b)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x17a2844e895) (leaf 0x145e84286))) (.fork (.fork (leaf 0xd619431843) (leaf 0xe05b9370)) (leaf 0x19a324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfa1d439835) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1622b41882d)) (.fork (leaf 0x15a2ac5282d) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1da3945686d)) (.fork (leaf 0x1722644b889) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x123816)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ce394718c3)) (.fork (leaf 0x19a2444688b) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x11a804)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1c22844f89d) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xee5d5254)) (leaf 0x1121cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 13 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 17 6 (by decide))⟩,(bitC h 36 1 2 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x108a0f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x7a0d40e815)) (.fork (leaf 0x1722c454889) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1e23a4738c9)) (.fork (leaf 0x115195) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xcbd9031e)) (leaf 0x1f62ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ba3544e85d)) (.fork (leaf 0x15224444809) (leaf 0x11862926c))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1ea3946a8c5)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x14227c4b88f) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xea19431845) (leaf 0xe6dc6250)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1b23544c859)) (.fork (leaf 0xee1cc33837) (leaf 0x10de14266))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x2023c440871)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1762744d88b) (leaf 0x1428d4))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x12589a)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x15e27c4888f) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xbcd722e2)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x2023fc7b8df)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xf5de4258)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 15 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 19 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc2c1a942798b32167c13d827884c30984738428b84c239ba143c937126a2892142c389142d0a0e2bb85b2844b191c3138224850327ac500427f93962714512427d8ba209ee54685d284f316642cf85d0819f283433c80cf0ced097612e8a1084eb15c4292426f8c1a045a136c6d10bfd096e4eb825a84d7283435286010cfd09a6324876d0d4e1a7a133c6a70d562892132ce1907de386a131c18308b5098673581371cd9097e37486e7021109764e7825b8c561c2212cc74915721d3a12bc6e50dc60422127c75b0aea16c2126ca7506a909162d88a990b5d090e5068677155219d211cc7b113662402108c211143108de3bc87488467284436f89cf0e1108b6417810884570b8c50b4227826e123a112c12b0dae18142ff42239372267210fca0f0c4e1a5a10ec9ad138a086e4d18acb133d085e47588ed0211083e430820e842b22a44518a2484270c5418b8104842303cc421820f90ca045a104ca0f0d422a9434d4207873a0ec44e181fa840b2844240808d03a9080e53486f883f71ebc0fbc939120507be1898311020903ce50c883f01e6210a0f6c43b081107ae17482ef0225075e7468e9c82db05b467741d382da33b20e8c16d19d5073e0b68ce8839b05b4673413b82762ffa0e5c13b17f9072609d8bfa838f04ec5fc41c582762fda09fc13f17e1070e09f8bee838304fc5f641bf827e2faa0dec13f17d1050e0a18bd28377050c5e841b982862f3a0d6c143179906ae0a18bca834f002c5e141a382b62de20d0c15b16ed067e0ad8b74833b056c5b9419980fa2d5a0aac155168d065e0aa8b4482af055c59c415d82ae2cda0a2cb2902ba051458d419382ba2c5a0c7ca0b0f7506265058552830f281c29d4051940a01420bdc58d13e21d420bcc30d020905de310869e82eb340c68281738532285a0b6cce3000233920acc809101a2892010c2c700420b3a0a9ca0d0cfa2a1c33d4151969e2d440a3c5391431023e2a8808f1421050e5e3812b179104fe5f28be701df18b450780ef0c5e284209ecbd514a22f5a08dcc03021b043408d8a0d0c9a283a09dcbf302622fd203fcbb7176a292c5c9400b80162e945d9400b82da01fc0ad8b7b029e2db40ac8b5d02aa2d3409f813d0286051c0a8813b00163a6c74c8adc8017002c575413b82762be20a8c1511605051e0a38b108287050c590413d827a2cc209fc153167d01fe0ad814f00fa05540ab8b8f17222dfc5bc8b6916d62d845ac8b47167205cc0a2813f16322c6c58a8b0900fe2c1a0b9cb290b8e2c920b6c15b029e01f45d08ba31726057c5c58b7916d62d5c5a78a4116a1057e5c98b7d14922dfa0aec15d160a049c583415d827e2c220adcb6f025e2dc20a7c07d02b22d6a03ec15b02ba053c0a2813f16562cb45928b1916362c54584807d160d05760ab8b3a82b705545a4415982b2055c0a98b3c82b305545a541579666000c59a4155968204a45a14153827a053c597413d828604f458f4143828e050c587414782a2051c580415182a2054c74c8e9715b5054e0058ae882a304ec57b414f827a051458e413d828604f45864143828e050c57f4147828e053c74b8e9515b1053e0058ae6828f04ec57a4145827a04fc585413d828604f457e41438286051474a8e9315ad05160058ae4828704ec579413f827a2bec09f81431d223a3c569414380162b8209fc13b15dd04f609e813f1d263a4456a413f80162b8a09ecaf102772824576400b940a2b7a004c009150a002a09cc0091506002a09bc0091502002a09ac00914fe002a099c00914f2002a003c00914da002a002c005146a001a098c0051466001a097c0051462001a001c005145e001a000c001145a000a095c0011456000a094c0011452000a093c001144e000a08bca0b140e2882089ca09140a287a084ca0714162872082ca051412286a080c00b1406002207fc9e1001503ee46c800a81f31f4400340f78f9e001a07ac7cb000d03ce3e4800681e31f1400340eb8f86001a074c7c1000d039e3df800681c71e6c00140dd8f2a000a06cc643000d035e320800681a718fc00340d18c7a001a067c639000d033631b8006819718cc00340c58c62001a061c5fd000503062fb8002817b15b400340bb8ad6001a05cc567000d02de2af80068157157400340a78ab6001a051c51f0005028628e8002813f145c003409d8a26001a04dc50d000d02662858006812f142400340958a0e001a049c4d70005024626980028113133c001407f8996000a03ec4c9000501ee00384c7000901e600384c5000901de00384c3000901d600384c1000901ce00384bf000901c600384bd000901be00184bb000101b600184b9000101ae00184b7000101a600184b50001019e00184b30001019600184b10001018e24e800880c31104004405f8552001202bc2a50009014e1518004809f0a7c002404d85360012024c26b0001011e13480008083098c004403d81ea001201dc0cb000100e60518004806f027c0024035813a0012019c099000900c604b8004805f0254002402d81220012015c07f000100a603e8000804f01ec000402580f20002011c077000900860388004803f01bc002401d80d6001200dc069000900660028023000d005e002801f000d0056002801d000d004e0028019000d004600080170005003e00080150005003600080110005) (ReplayFast.packedGroup 6 0x3a2a0ebc1d70712068c740438983423a22150c2a11c8a0e2471d42a18542393a1c8c3911c860e2471c4391854239321c1c3831c820e2471b43838542392a0e9c1d3071637820e9c1331bd907460e8838b1bbd07460998dea839f073c1c58dda839f04cc6f341c98392073c0ba8d0e839f0e3468e41c99a3e34a20e3c1c7039205d468641c9871a346a0e3cd1f1a4d07060e081c702ea342a0e3c38d1a31070668f8d24837f06fc0e081751a1107061c68d16837f347c691416d82da06fc1d88cd2837f0e3c67041ad83a606b41d88cd0835b0e3c66f419d83a206741d88cce833b0e3c66e4197839e065c1d88ccc832f0e3c66d4193832607240ab8bdd0381064e0888c0882bb05740e381bf035a2f6a0aec111180d05460ce838302a2065c0ae8193072108d671e81991c7d08c6118822f046a0de4506403d807a28421c9cda71b520cd41c9436d941e1a941b6437394261de40d3436f80020dca1b1ca0d0d520dba18cca1313e2069a180c12706c50206094808d01010bf6094831885f728440728300850324d449b82fd05f500260048280885f04a413a442d8b662a442dc422591da0892134c269141d096612c8a12814b04bc05244298d42283a213c70f142110963858a10800f001c3c7441b8d3a283a20cc69f141d105e33f8a0c882700043ce4411826a25da09bc13713c504e609c849a881b1d2c509440b8e8e284a203c12f0add10164228a188807210450c4271800209c20c4c08f031110064218a1887ff000c28c43fb826219121fcc129010103f609880fc87e304d4223412d825a28321f7c12b0bfd07660ec8a1083b7076c50841dd83ba28421f6c67b14190fae33a8a0c87d319f450643e7827227ea172c2e5142d0f8e16e8a1687c3002450043dd8e9a284a110c22114250f6e3a78a1287b31d2450943d78e8a284a0dcc0090941055e0dc8157177e2ed42f08bb682af2e940ab43d594261d1c556874a87a7273c36f833287a31d6429b85b4879f283c08a43cd93e20d4a1e5cc370d5a30e20a6c14f0a06053435043c9874204120bbca0f0d4a05da1e1ca0f04120cfc354811687230e44593415782ae2eb21c2c3851cc10efe1c28e5e82a305445a9438387062d8a1ddc107021e05e21dcc7b1108d0ede6aa82f11aad0ed6643871919110b266d388671b51014e163805305910ece35d8171022e001408943b19992053c6634395992a325c6438c8918f629ac639439390ea2892170c709142109561a98a4706b906ee3bc8744834f16343a241998876285a0afc86310be28920adca130215053e3bf8a1304aa1e0c50841438a9e172a09fca0f0c560b8a09ec50302770b8450b411b824e1362070c0e10c26283203ec81f10360422005c13d037604ec09f815517c6050c0cc811b001601f40a7815b17862f140af81a716fe2edc2cb8b50834f2d5c5b581a716fe2edc2de8b60834f2de45b38b77171a2e745d28bae8237046c5c381a700fe2e620ccc1a700fe06645ce8bb100162f120ddc111181904f66108c1f0376303c09e8c10837705545ef81c30396067e0888c0a82ab06ec0cf8157176205540cc8b9e833f2f040ab8ba51759055e0aa8b9b1732057c0a28b8282ab051408d8b88828b067c1c9839502aa055c1c88144872b05445aa439387062d921c8ca1707222c942818b228723283c592805d16450e3e66a800719ad0e3668880051a250e2e6eb82851bb10e261c48e3312be38d21c4ca0d1c66109471a43859cba26dc72d41a39cfa04e473f41a19d0a0024743419982362e340d18383029e2da208dc1a1023605440cc411b87062d9a088c1110236284c3298c02822328340888c0283ab075450841ff990e07fc644438396be023c5b0437b976a2edc2f885eb022d08ce508862b0eea08ca1bcc4e10b610dde4d189a5105e095a1bac12f02250dce148827086e3207418e436f89ce19fa1b6c6210d390dae000827704e10af61b482bd0b690d8e2b984e109b10d66077808f0e0e07521a6c0eb01ce28641a38ac910890d264828abf120d0d1e41e8a18867f283c17180cb0d350cee508803d066f022c08943359b4e36a443e8a188667266c56489a282f30c240bc41df83be2842194c43108110c963bc85ca809f0c9c027832c864719e4506410d821a194c50940ab8b9e02ac18fc5db022d05fe0bf818102090c764d988dd13490c6e0f180db036d0c660c08080862f0ebc1d68104862b28643d888a7103a26cc18143079432210c55f88448157173c05585ca860b07ac1644303907e2862180c1e303b900f60ea81db007a0bfe0f2811285fb17b42f78a2485f724ec49b89351272045c2f385e914490be670c893d1c350bde43c887f022d0bd650c81170a52083c42242f3836228fc0da42e38d2e283a131c48104c508b6418822c85bf1f5408442db9cc6121c73242c394261d6c16142d98d3e2a3434e42d794261ddc36f874a85a71d6c3a342c3942619242ba877904b10b0649f894314490af62998a1885730b7c50b4281919a0a0215bcc3d18a50ace64381e919110aae2ee85df04fd0aa650986490e9d0a9e4238a18818302840608108854b28443c085490dca0972151c64f0c0e17fa140c78505010a8672381351c910a7e3038108853b386470d89471292045a14dc99f1572269214ccd791b1d04ce6f181331bc90a2e733828a84f7)) (q (ReplayFast.packedGroup 6 0x2374267890688d7038c23581088b7f284c08c45bd8f5e045a176c151034606ac15b81bd07963092175c2eb05da288a2ddc7b3028e0c0a2d6c08703ca06da2d5ca1307b20f742c4825e8b53285c6b183b68b4308d47098265095611941c5859b84c2164e231828b0b250b862128aaf05c1162e1b3824d849a0d5a235c9b30f522402005c1a308d6166c61185990b16002a2cdc193001516660b08c0e8b2f37bc4718df083472f540708bd682a3165c0a884ef0345165e50681a3009605422cacdcd0ac6372a2c9ce7b0341162e0ab81548a37146c50c44dd8b16140426e4587879630422bec28511960cc2078c0f1125d15ce3d38900812b174404a85ca8adf2a3c2d9456d8bba177c512456b94321ecc2b4c5370605152654882a6885f15242174567941a256c30882428acb0a4c1384563917e2862078c0f1124d15861bf82548abf23744cf455d88fe116a2adca1302311566352811684cb387c71082651c1638320b3cc3702ce30e20aecc870e4232220a2c3cb184a110203fc14500fe05722abcd5f0aab34d46a44553986e1b0461c4161986e058461c45519b4e0d0c6d440d7941e188449780d70831152e6ff8e0c8a871edc08b4541833e072a04bca0f027e18ac04b453f98ba319229dc46108b514e6643872319110bde6d382f71b5102e615380b9060514d661b86b3187114c63d8890a812f025c20c43f187de04220b2c16507e1027e6cf8db28133027c04c84288a5f36cc6e1452b99e2142c679452988621022293ce031c22387a292c4ad07160984231819f0516072a291c6470c960422290cc6518f51396272810881a32404068890881b3284c52b8220819b036406684268a3f175454b85ce8a3b13a42ed85b68a37083c08b87ab080914662ec85470ba1145e50c87b113860c0a28ac8b909da144e29b87670b611446508862b0a9e275c17045058eb61412287c5d90a6216d215ec3670bb20af2286c0a9015a0412285c7b314310fae48384cf013602741f54509883a0114163450783b229540ed411b821213dc08d45058c921d4227ec121024605e227dc65902160f5a206c3d715561032271c4e3023513e650881e301ca077227bc6570caa042227ac4cb141e1962279c107020913ae14084cf09ce10b226fc6510c9e042205ec6690cda2402003c0bb017a001a26ec4e502350bf618680a905f9130650c87b10981136e29985d90b6913662c688ab0a6617643ad85b489af237c470810889ab1e9c20944d3882a132a268c1050229133e49c893b022d133608c8103141a043416941dd9422077452181de8997297420443c9873e0f22264c76f0ea60962263c29504e113163bb8a1085fb023404282fc81c72394473810881bb03740718926898736d46cd8d7d1b0d130650c88a7060512fe20a8397065112f66fe8e0e839f37cc6e781ce897736ac6de41cd839a367225ccd831b3912de6c18d96896b356c6b844b382ea3512258cd311a890e3e6988d4a871b0e3c1c644af991a328a229cc8d1951113e0e28c768893318463b444798c231f20dec1bd18a504460888c2e888b30546174443822230a2220cc15185110f61d884531b590ec60e6844f1b3107360e684491b0907360df84471ae506fe0cb84451ab9065e0ba83b11a8d05d60ba8197037e073467c417582ea34ca0cbc43b032e110c65d443b886e11046524437886610f46474433838a10ec63c41c5838a10dc63141c5837a10cc62a41bd8356071461f41ab822206f461541118356044460b43b38d6605a41d944699426195c3bc85890e8909b632a88e10256189c304826c84eb20b429581290db2152c13a42a38256239c37382a2887f235429f438993b615621c2c9f50f79075e4fa855680ab10fc02a4145828a11a20aec145175205741c48bbc835705140d581d717550a86150838488b311641c2446585421192256c45908c912ae70b8e248953385471244a79c2e388a252ce151c45128e6fc8e08894337e4703449f9b8e074a24ecda51b71126e6d18db8893336946db44979b4636da24acd791b21124e6bd8d8e892335446b3448f9aa6359a246cd531ad1122e0e48d3c82db32bc0b64489996205b223dcc85193111de6418c9888df321464d446d98b631b2005c00b189511ae0058c4888d32ea40d5414588d205145c2446997022e5a0d0ce750341072e73981a0838739d473c419f9ce639e20aac1551865064e0aa8c30801705540058c3482af064c60c415588d2067c0e581c302ae05545f0446983263072233c1931835068673b81a084c339a413043859cb20e12232ce5707090efe72a83be88c7394c1df42a19c620a8222cce2f05410e467168390871738ac1c843839c520e0a0e9cdd503a507466e981d082673744099838b1bb904ce0998de888a73654227cd81089335bc223cd59088b350c1d8c1751a5d072667f81c8838f33f40e341c199f607021c6ccf7037d05d60e683b1071a33d40ba8d06871b0e3468a43b19a3e34820b6ccc302d906b665f81ac833b32f40ce438f9972065a0e6c443039a0e3c65b83b119950e3e1c78cd888873284220cc8b087b31d421dcc5f086f3144219cc3b038b309c0dec111182506ae5dd815c82230e2408881c5037a2f645dc81aa822304446024389974e075e5c08b9482a32c540a841a3962605420d0c1d70342068c74141a18342) (ReplayFast.packedGroup 6 0x149e4dc8817133d124e69a8d4f0d9a12346bb84931b16125c6cf85031b661294329852704691b366a785a88447207411146c98592364a29fcc95072a0ed429f447d88c211f4185818b08b5138e28084e28d8f107c20a83488d8b30dc3628c388d870acc64846ab8c921aac27a413988be04e2360c927159a24a235bc5ed1c16111c6488ca7033a34d46a48d5f1aea361c6cd8daf007219dc70884ab089212bc1c684b1096a12dc25d8e011c1a1ada35ec7810c561c4a35bce2107160a84130854105160efc1c186b585f238722fbc9b30bed14a62948a58885310a420c802f03320f8a28dc07500f2146a108c21114311ab600281168d0b107c20a841d0b7a283230fc9f104be17da108c61f0421191e50c88610d09150e2a189308c4b019c03586470c0e189434c46ab883a2832353c9f10c091a8e0f381e114451a8636b86d902111a7e35283fa8d3b07740f1833a8cfb19f454384da8bdb32d41208cb282ab17b40aa869b185905560aa8c448d3730dc61c8c2514c2308a2bfcd6d061e35aa271c57f09c51a6607183f08d2f17ac32c8a12808306bc02081b08d2b0664218892e851b0a341384529874e14a201ac903157a241a019c5850b120422016c033006a00b4052469398820f2c348cc11088a28346208c4302c2308c220468f88020da2346c7a500fa104a345c5750ea11a2601c86879b5e36c41648d93096d0fa650686a50c1a0fa2342c7af0a911a0e1b28a228d03283c3c0813e8cff02bc2c5467d8a6617642db45bd9366133c2e086150c1a16f21d5c3a90756182233dc81d0cf507e664381f9191119ee4d984a288f71ddc1eb446f88f611bc6438c8918fe31cc5358c708cf3229c40e88a0801b0034008817905220dfc19344a3933a2adc4d244a1974a171403f449f893e128a0e9c1d3094507060e984a0833b06740e04193832631122f6c155188d128e2f684a28cef17b470241c9826636ac6e041c7838e14ac0e48d3e8ceb071c69d45ef838e34e2099c1330bdd07466e281d08c1302c4304467394320bdc35c86b507250906120876b14190b7650b892f125625ac0b982dc8b271ed42c9464b831a05c2292ca130ef2149226ec64b09b902ae03980aa86b70dfc1ad467186fe285a264c4c9142517ee4d988dd133917960cc8408846f140411b439b905e17ea186c5e5143106560ca80b1061a020214ac39b06120a541b5440d881a284a0c3c147030d1116233844485c30b84508466f939a2692335c9d1134119a61d483ab0209199e2c187750dbe1412332c817139a157a330c9cd0435197e1d485648ca7370c0e84609816604121f7c60907dd193649c87b71255191645a82868c8703c408b464185d60b3a1d2c3a3074a0412281c49f094101760d581bd056e0584611402f80ba140c507402d805a00bc0d945079b5e00e62f78dbf026500de2838a10806b00d401c81b2806700cc01b81b28c7f16d454385b68ab31aa42ac45a1937e0f9a297cd9f0a5e07422c9c4d70f46104a25dc4bb039d12f67008e130b4212ac6fd84ad097a0984710838b0b250b7e3eb82de8c7b22ac450463b94260f5c54d83dc8c73284463883b50c6f31ec64845278bda149a2b4c9b90ad118d62b48a1885ff078c17f425b84b628421cacc97072a31c463d463391ba133c4974631942e04ec53882b88683273418e415d82ba14e408b4301916213b42d942378c960c02113c237142505be1a0822682d705ac0b78a228c5f17b4701462d941a041a30fc533022d187629687a902110cae1968a7106550b4e50984df05a518660b982970c2f24c4552892a8c2b26cc46e861392062a8448446058dbe273c4d3460190fe133c2ffc003067a044a2fec7b9082517ee47284d58faa13522b9c10901c615ca2fcc4e104bd17de46e89cd134d05c64e7899a82d330dc61c816902e2044a18fc5d9063d0dde4e7837680bb017450b45f5974a01fa2aec4610ab908de2c682368be704c408b4597943226e42b545499432152420145959426160c4f883d48a4b15d41ed4235846a149222cc23508b1127e2ca849e839f165c2ca81ce870708d41c141338b2a04ca233c1a308cd0e36295838c82eb068c295815102ea352a0e0c52b038110de0d18151086e32a20e3c52b038d122e295848a8327068c0c941578346055a088c151034604420aac1a302a9065e0d1852b02a2065a259c151034614ac259444f8346054422744338346054421943b182a214ac0d183b0837f05440d1852b037e35c2221c1510346110a21dc1a302a210ea2f8c151034610dc65141bd834605440de41ab834605440d5407f8346054403f41c5834605440e28c7c88db002c23641cd834614ac0a881cc895b08d425642a1846a0a82232c23508c90e4611a8390871708d41c544a38b2e128a250c597094107462ca81d083a716546e481d28bdf165c6fa45ed8b2e37da2bdc57b0afe04220ddc1bb142517ae086810b141917a6090812302090d8e1598c94815701d427f80aa864728341b184e70d520c8a2f3c37f06a517962018abb0801178e4108823021117864e7855f9366157a2e6ca0d082e0c8e55083228ad322ac2b445cb829e1e040ed41fd990e07f464445c98dbe27444cd44279422273c31584268b8f2edc2f08bb48b8b2df42bc8b7e8b87038430881b685af284c36f8a1305ae1ddc55587448b83))) (q (q (ReplayFast.packedGroup 6 0x283a04dc09b0b691cbe027803c8aaf350450b8d2d076e155a1aac56311560d52396c8ab0b611c3e221870e841f083c29983068143028408444658ac622ac1ab43918722119228bc5370a2d124e15083bf09251ca62a881130e23369c19e8da88bef205c2fb470f856e161c02e45ff9b4e36a42a885ff05ed10be296842e8e0f1ec418146e18f5e1ce235dc64704211ade1a181128d6b121c240831c8d671acc35d81168c6b191c32082110bdb0c7c05584ff152e17522f3c31f0b691716187881d0bcd15fe2b185418e860d72295c7a90c69124e130828b0a81118e0f7836e887b382c70686b485b7118c145423586161582015c271005604120fbc57f05b6124a0e7c2db0469068e16d857f0d6d01760fb85c500b904ce2bf81f70b8a04ca0a8c57f0b8a07dc2f681cf0a5605440d1843d1b790bb60fb85c505d912d62bf84b482eb07dc2e285ed02e910de2e281f7086d12562bf8494853315fc14c41118b8a04420cbc5c503ee065a259c5c503ee12ca227c5c503ee113a219c5c503ee10ca1d8c57f03ee17142f683b088871714221443b8b8a07dc21d45f18b8a07dc2f841bd8b8a07dc0de41ab8b8a06aa03fc5c500fd0ade0fb82b6838b07dc2e281c488db07dc236400b83ee002c62d8c6e839b15fc0fb85c50bda0732130c2db04c10a2e16d828a8daf15fc6ba469383ee3162342c1f718ad0b3e2bf8d7680bf0b3c010805f05fd13c62788685059d13c645c84f10b61145e45c851687bf037c23083de87a314dc3ac82c7013616c2163c75907a20b1c21646858ac61cca338c2d1059d1906310893b0e0d16e634186408b3714dc3ac8575063e16e41e882c78096158c163450981e619c42b188ab06b9132e1b38508837f07dc2bf85c51a8206fa232c2db08ca166a25ec2b318e1114e6498c5d089110060fb85c508860adc2cc81bc870f114c0ce42e381de0b8a1b1c38703710d1e3d8870c85b70b6c73189d91cc90b6e16d8a10858b32041ca42559432204c455840083ef31340b58c4e831b10742654185942231cc63f836282d7063450986e1030a2842074ca130ef20f6200dca1900361d142f186e71426171439a87290afe006c50c870f030a31343a2830f102e26642f182551b26394436b86e70dc62e4c64f8c730bea2e9423385c7022235043498c5701d1006e38880e701f2286439a8745102e1ca4187835d06d20d1c12a872d048214dc0a38b9306ca0d8403a80790d0a364c6b589991322389c3878185000a284c64e86df0eb631cc50684bd03ee34b40db82b5058a0bfc0f38a17025a05ac00d84350c611cb63a387118b8a350439a8745061e286440b872904aa039c07c835d06d20d1c29b8b930bea119c0a3835300ea01e44cc8e511b2635ac093870f030a31340ca8ba50b8e04443498c570432327c0748c730c5603c40cc84cf0e2103a63878185189a317423685f508ce055462c8c6908de31946408395091232ac0d681c7056618dc07c8da91afa03a46ab84910532125c71387351b76329c0ce86751a9a358c6bb8d8b0e5a361c6ba8d5f1a9234dc1c684af08921cbc0858c0e8e8f284c03480670af6195c3bc8258897b03e46d48d7d0e1e0acc0c28c4d18ba11b423b816d0bea119c0aa8c5918d231fc64a8cab035a071c0748d570bde123c14c84971ca21cd46dd8e6518221a4462b872f0c6e112465384af033a0e3469a838f0d9a357c6bb8d751b16361c6cf8d9b1b6636bc329803903a619dc25e84bb1a8212dc25884b48e8b039c07c85488e870b5416747418ef216aa369c4810da51cf644c888f054d1cee3178e108e7324e448443018ada1d9418044f3821e13ca39ac73501f2039c2a44737895e0e32025c4ef00962832396c0f91b5239946d08db30ca6074c11a80391b5e366c6c987b70e591cd640e8a188e67012c2d8432f9272184a0fbc0e101be07da07bc32f14860cc2074c0e901ee185a31bcc5d0566319431b472f8b8a1c3c0c28c4d0e3a0adc61b8c3914c2308c2e38ba503791cb649c8616836b11840da472b81be16b207cc0eb01f2185a2d6c23d0b591ca61bf8a168e4b285c21c83e28e47285c21c83e28e3b17145d285c703551c6e17f81de8beb17142fa40f598ce31ec36140e781ce03d430b4719943222e429b834683db107c0f64717993e1cf464e4715820a1c4e04683268da70e74185853a8da31b4436981088e1f284431580f103321c3c389861683e707ac0f982ea8e2703ac0738a1714221c4c50c881d0a911c4e1bf86df14261ed412b812701ce286438980b10e211c4e1a984fc8e2301e403a86850216102450683c90c251c3e03a8079099d1c3650c88a7054d13763eb84dc8e17153c42e4709882a0e74204461d9432152430e83068e0f24b4560892e8e0b045408e82128e07043c08382128a2328443c085108e03284c08545698a1615a2341c3610d0512ae19e887909551bfe506803f003604b21eaca130eb20f5237cc19d1922329a37bc71b07f515a62b48a18826717b409981a30a56054421e8dc0833b17b40ce438d8bda0e320d6c5ed035912262f6848882db17b40b641978bda065a259c5ed096506fe2f681be8deb26a42b646f18aee22c445045f3890a2842255c5f3022508d670586771c2212ac11a82f91c3d1b6e013802903a900ae013802b064d00c61988031064d1b6645c84ed0b61) (ReplayFast.packedGroup 6 0x42c185837f0872283c21884350856108c20e8199020e13d43a7810f020a00a4012877911ba0964120818d03c212040db802b024a1e6a0c6ca0f0ef22844119862b012e273c2a286428087285c21884390421003e1fe8a0d021e041c50b8043001e118a06ec759141e1de4292833f0a021b42027c25907ae07fc4c6893080872834085818d142e10740218385141e043c1bd84f5020e22ac2c180dd03320414381804f13e2232c45043858862285a1bdca0d1426042a0d1c62b01e1037606e83fc8323067c0e540dd81ba283420e810b031a284c50784f50daa1d64292418f94261b543ac859481bb0ff45068107083a043c1bd81ef1b260e1446e8c1102ae06346118c2d02aa002c62e8c6908de34b40858c9d04c2283c0c784f51c4e066450b8d41085610d41db804308c612440c8804f1b761584250827b084635f4220858f004a1e640fa82990c521de4632869d04b232041ca81ad0ebe09042f78d350d9a3524342878b1b3e1274261865303a603745088c730636068a06ec9cf01b9013e0c888dd13661a9c4f88a1106fe120404687790e26013c0b982ff03b203bc31d898d0d810dee506818f070a10740c68199141e23744d98a1707be30440ab815500163174634846f1a5a28340858c9d04c2350450b83b70922063c1c2841d09ea06341088a11056631cc63f8c950f1e17bc6a68d63059e066450788dd0c82273416489b3184630b417c8e0b1c4e27c42fb801b09961c0c4478b9306f617d422086290c6e1d7c69a8d490f161a4c24c8d7d0d1a361c02f86251b4237ec15b8db30382112425287370e8a12e46d781d10c5e384470f838b0542067c0e5876b070638747068dff03922e941d843df8e0615d42a083690ef218d202fc18307be017c29d42118332283c46e8641139a26cc20e87750c561acc04b864d142e1c0c2a0836904210e162188a16831f2834509810a81bb066421c8a0f0c56249c06e80f1031e0e143ee87db0122024c09f46af8d5e1ac451246d38eb21492365c07f088116e66b1868483c3079c0f085b88d672374353469d98ba3194223879085d736846d941f398ba10cc39b84bd084107c60f981f105d51a3603b807104210ece1d98c368c4b30dc3598c3884f70dfc13d460f8c1e0fea2c9c7d500de1a3224ac06f0dc61892244c06900da164a0e3c489038d05b60b681c689171224245426182da122a0e1c2610385067e130819e859f0b3c24a4693859e3632342c2cf1b15064e0c9869282ab055434941ad995a06b2314cc430d09187e4ec8487142107de0fb8a108be3060c3b245ed904e187a2d0c69d142111ee23d8a128a9b1b2c50c445388a628620d3c1a7142512d625a8a128a371d2450c451783061b4a278c07b0a3511f61cc847c89c7195c271444f82d61baa123c241048d0fbe47083ee8847108c3a643378a2e28620c7c173031d01860308336871b18a450c40f581ea0cda144c44f0719096e50886dd0a9a1dd412d41f798e6061407a8cab194e06b40fb4271851209c2239c8bd0b4110862f8838c83ff1d843aa828683eb321c64481ff03ea16e21f0c9d307c106d627882ca80c732441c340618e1a03d202fc06108421d340c1806308e6017c2dc823b0369166e12f85f6886f190421b859a80eb01d42f644379386191a0cec43703391e7e6c48d7d09711e766d08d7d1b0d101e2a38406895f0adc223444f889e0acc25744939b6636bc32980390c5e37fc7088e0d1c3e38741c5838309250a2e3178dff1c22383470f8e1d07160a2a170ca1113ae153c3c0862b05c11a4634886848daf358436b472982e61c52386c3f719211596242837f0ac90efe27f85d485170a841c18261077e070c14581a08d971eac43c870c88f700cc23d43f7876a31ca1fac6cb07190dd670c8e1b053a0fdc1fa837483471ca40d1479b85a20b2a3cccb93182228345d285c700b91e5e05581168d871b0c50841a78eee069a3cac6771c211d1e1bf87468d971dc425743ef8d960fba3a2cd2d142e35041db87448b6325042b6409b813616c23c9cd490f151e4619b82b319211e3e65581ac898f02cc0bc84c68e9b0d943a641b581be06d23c6cc410d09131e26386088e2b05e438a445d88ba116a2b2c29702f2159438a43b3876630e2389c3130e251e2e6af86d68f13110415b4787861615820fbc5ef033a07da0d9c1b1149a06ca3c1c2b718cd1dfe01b804f05fd1dee47e88fb06051dc615b84488edb0aac21644ab9b4e36a42a884aa8ed70efc145476589021d2a3b1cd371a9112ae43f84aa8e0f14cc43f830685c70b8c0ec46399abe1b5c6c3445393661c1a19bcc6718e218e463d8452865b0cc4196828f066d1d7e653819c8087010c17782ca8ebb2e4c5d285c7089d1d4e6cf8039093a130c32981d3039d088e35082228e9f0a44138474d847e04e22abc5570dad1d2e1d2853a887710ec1c6464381ae190a3a4c7b1136602e2314cd891b3635f434343ef8c520fba231c46302091d1e1858367015e0d7a25ac77903762ac41ec44b3896612d41db4745896212d22a1c4cf0a85099e133820886af1a3c1ab43e18ef60f82232c35514ea11920a8c1510762364c16484ba8e8727144d2464b831605f43258a108e73139c2ed842c80bf079c0f0868300bd0f0e0bb8a0f022e13fc1e1473594261b441ea4733863e10b2387cc230e1e)) (q (ReplayFast.packedGroup 6 0x11c02482fd068d0a1e3ad857505020f5c275842d0ac622d454880bd06ba0a1c187876f000e100a17dc48306c50b9e3bb810d02320fda168c25b0bf61ad40b5803682971b544dc82c680b30e1430a402d85fe00b40894047821a134c10a84d50dce11341bf850b0c2a26cc46e893b127224d4173847b042a11341a084d502d613041bf811d05a21ad40238059022a052c0bc82fa808f11ec08e82fd06fe10e4023840885cf0e143ad8575063e1ce421684cf09c202f4299867d04be178c45e88b500020c7413f876f0992001c08a860906ad011e21c82af05ce011c26844d5821a0464226875b04b9131617e811d020913061e988ed11d6046401982d688f7043423d44938b0a0b5a0e1c9b3038511ee10a8a110dbe11341e988ed11d6046423d44798eb61a2a22dc95b0c0e239c11c444d887227c408e840906fe04540bc835d057510de36f866a884f252c2b644238aea13320b1c163022510360a7825107ed0ff62c688cb05be19e21a0c81706810fde3ad857504b10fc608981eb00b20b9a0cdca11033605240a5820487bf14341b3835e868f04741a343dd828a16643c6438b9c4e0e2a04ec4e7085a02742e643d789d60a04299863e805b021c01643d188f20d8a09dc17302750ed60b58183098a10320a2c4450f1a0514314439b92be10221bdc11d068d0a2e6c9838d098600e40e8828a85f70bec1bd4395867e0cea1bdc33b00ae0cb219fc05905de18c210ac215067e0dec285839d070a18521bdc215067e160c3ad8439023210240868259083e160c3ad84d90e720dec2de43858b061d6c26c8739099d0cfe10a875b0a160cfc1ce84550aea185439c84cf0cfa158c1bf835c867f046410a875b08720434382857504b2102420f8739067e0dee3bb851714210d1e08a8104867f0dfc2de835d0ac619f210ac367042a012422a83af0a1a0dfc1af42158f0e27c408e84390232102408a82af0b1a0b5c508818309020dfc17e8105008e09cc17380590292052c2d040b9842a02e219cc37f06bd0b561ce840885a320741878560858f2684568899c84bb102c54e83dc84b723741e9423f992206b2117c4e90bb616ca10fc4cf120508465628718837f358c167419797262e943ae85c7019b1cdc1da81f2806306fc0cb86d7006102de3d88800812f28444e78a0f0c5609742138097016e03320ffc53903eb07f41d941cb942e35041db879281e31b7c4cf40cd925e03c406681168387038c25141a183860682092c48103de116a007c00f0872285a007c00f07f900d61c383f70339003e01a800f141a04940e588b9061626cc50787b103320cdc2a48303028e145c46e81b3142e0dbc185857506fe120446e818313661a5c085810f020e0414046877904b218d412087610eaa0c9c195831b02e60d0c300887504fe185a0e5ca13021504962188a16806b00d4092830b0ac2285a092ca11141e003c0cc8a0d039618ac4d988dd139e24bc38087750c0a08cc36f89e713da109c14080b70c6613a404b873f024901d60398074839710c450b41b59b5e074201ac0350872285a0d9c951126a24220cfc6751a9904fe6d881d081f70c5c23140dd941e1dd432b8501027d013e27b83f0806b003c19b80348087135c26a8108806b003c021819f036a066450b842b086a013c1ce803511c6160c50786410ef2232c03a89cd0a32150a01ac30b090226cc50b837f11c6060c50788a70f6228341a384c10172051c22681b303c607940e58183036600d407081af048208fc11786a30b2a0ce44c6861901ed013e50b8583141e2834185848106fe1d3c4d98347098227c446e804f13e22144426839b0cf21f5c2f6404f81ba1de437880fb119a1964085810f020e1ca402741cb899e1804001832c81d703ac08b41b58862285a0cfc043142206364d986b2824b1cc421640dd941e1de43ea87d70a6614b427b84d70212189c10f84ff0216190c4c6831880bf350450b8d371a920edc3c54043941a284c08540318d260e343a9400f941a132c007402b8f5217f2007c37b141a003c0158a170eb214dc4e1841d033210c421c8a0f0086238c2ba8437058e06d42ed85d905a20b541858509022e133c098862103d624bc30f80308087107421c85371386066408584f50e0615d42a082c706d21a3c05d830301e60f4408b87a901b900ae608815702aa002c62e8c6908de003c6dd8b930bea11141bd8e27141a34b450b8d41086210e41db8e0b184635f417c84410c52319464083950916124414c802b001e283420e8a171afa35041db8d2d1822055c0aa800b18ba31a423785f5088a10e461184410c52319464083950916124414c8431141e0dec0cc804311c615d43bc89b308aa15fc31a4043824a0b2450b843105f210746be8439141e382c2118435085607d41db8d4118ba36ec7138d2d021613d464e87030f1e15044d9805f0bde0da43238dfb1a9a1a346b186250d0a010c15b849918e61a7422485030ebe1cdc2528d350e8a12c46a486d70f3a1e7c2494125942e10e450784310332284412d89d70c561b043dc84f7008500ae6c98575021632743c785ef1a9a358c3428d9f093a00ac1ce8dfb174a1e6428185c70d3a12943af8d351a921e2c6c384c31b36194c3178e111c3e0e2c150819f03961dac1c18e1d1c1a37fc01c8daf0d0e1544388874502d207ca015ca1704f6) (q (ReplayFast.packedGroup 6 0x35f40938da9079235040ca8c9d05861d7c612867508023534224848d0b521cdc14c868500be125c6cf8d870986366c3298daf03a600e40e74141863a121c065413b803e15d426640fd800a134a072c0ef1259032e27c802b072900861ba829d057a008205ec33f0e8a12ac1c684b7097600e4700843d0cee384c1328390813b0b7c3784055803e009c02a88e307a6284400282fd073e0d1a02ac027003e1304508800700aa0bf41bd40478ef21412020c0e3133900ee3a284b6804f001401386df0a2e2842013c005003e043423c87770a2e2842002c04711c6007c3ad805b008226cc21c80bd133a2694251816b0dd22844243803b004e103427c8005051e0cfc19d4005808226cc00f804711c602f4251899d02d628443ad805b134a1ba401d8027081a13e41bf800708720274072875b0aea1ce400282e90195033e3d7832e804f27144e585750eb6194401389530cc61db2065c0cb09de0b3416582bd019d032e2ba875b085a032c02440cf883e16f2065c2ab12a600c201dc0411366007c02388e3017a128c508899d0dd226942ba875b00b610e44e580cf029e103426f87a90c2a0a04489841300760a3c19f82ff05a2023c19085d1112a158201dc0bd0082011c47189b3003e267437484a31422033c20684df0f52185449e8001098a00ec52a837f0196078c07e81410e49033e02089b3003e011c47180bd0946284408c82c3133a05ac27c80cb052213141e740cb8082007c05e837f0872033c07240bd8aea1d6c187881d1042158439c80cb04be138421685d9099e02f430a40cb8aea007c26640478aea007c3ad805b0082011c39c80cb063a17ec4e5810d0276138421685d90556254c2de413b8aea1d6c12f81190f52132430a864507ad039612d8a11070a0392065c0470082007c411882109be04ec0b982970196262421140cb91ba1d6c2ba873913660ccc12f84e1085a17642de84cf154224ac08181fb082e032c024413b8082007c12d88231042137c508840d0aea04ec27c837f0872059450881e503ba0524391416580560fc209dc16b02fa0b4a08ac31f0c7d011e020800700aa011c50884c5022903b612f899c81cb0bfc089808b05a1033e21c802a813b01044d9801f133a05ac508837f08721ec44ad82390c2a0cfc391802b01c224f417f82d101160fc427c80e506ad0156184874e808f0d9c00f80470b1a046416b40478cfe011c16b830f0b1e0d6a015c2e90055010602a83ad003e033c07680410eb610e41bf830b027601541d783ad01da03d404e413b9422120408c810d068e0f64046814f067e1cba07ac81d0319027600f827b0c120b5a02ac05501da10e41cd875b0e720dfc185809d0b7903b62c7858304f5033e00f80550eb6016c21c85750e7201041bf830b013a03b447183a7075a133c2de89531542046408684cd068e0f640a78ab50efa13e4508819b040a120404680ef136600dc0fd81e503d2045c0f583fb027619b449580cf085903b602a837f061602743ad85750e7210e41cd85bc819f271c2b6409d8aea1d6c26c82bd06b9016e4ac847280ab01541d683af00a10156003837f06160d9c1af874f01520dea028c37f06160f7a023c2d7092616240e1404183160ed2018c60d12760d22015c28f05c900a646f802a804f15d44d9875b0c9e03b426f401f803e047408a8178803f009c55c89ed13ce27c40f8809d0aea2e4c2fa846702aa002c7138e510872171c067810d073e29ec08e811902060d1c64e83f7181e2e94094814f0eee05141768a1118e631ac07a846f030a06b43af81c70cea19941bf808d06a60d74014802506c20d940b283b7091e35f414c83651b2604346dd83f7029e1ddc27c88211592158c6398a110586309453d83970b8e1d6c00383c70782007c1e083c70a2a13b415a895b00b60014023401f9a5a34d4366801f0a26184429b820303be03bc10a401f9a5a0acc6078b9305da327462e81af008206c4224824703ca1cdc12481eb071e0154165803109de014400f8c3682cb28441de855f0c3e0d8c3bf81db0d460bbc0b240cf8aea1d6c39c85f508ce05540058e271b7639440038dfb0cca0be40818d93181e0dfc0a2835306ba35f46358563057a11bc1eb85bd0c2a256c4a987af023204346968117193a0b0c1fb84c904c2154c61287770726110415b81f71c16197c067424f85960bbc255421589c21a62067c14f0eee17cc06740ed88d61ea4306865d0c260124213842c819f284407686db068d027626984390206033c08681f10aea1d6c4f8809d0b7a0dfc1ae82bc83e327c42b0402793e2009a067c41f0811009e21c8ab906fe0c2c2b0827b06ba163c2b1875b0cfa033c1d683af08ae1144304810d068e0d941ed8027029e1ddc01b83d11422066c0f381f10571033e3ad87391302263c55c8439021a046420483db083e1ddc508851700b102f641b8835049d016e2ba875b019e012202cc4cf120e1b8413740498eb61cca023c439067e18c417f811300b606c404183c8800f011c1e2828706fe011c47182150a1626cc3098007008e0b9c508804905fa0d1a003c75b0aea1ce4197893b126a0164267831f0a6619f415e842d117a22d405e8007061e0d72003c31d04fe1dbc0038402870b004c1f84357828203f2143c047078a27b44f389f106fe011c471850b0c2a26cc14382e71422) (ReplayFast.packedGroup 6 0xaf62d1859d060d0ade3208a0e853f0c7c0ef428b8a660a2a14ec5df118e1742146c77900e9007e0b0801e835f0f041e381ae84bb085c12e425590c60952145c5d910ca101a143c37f06b90a060cc80bc848b1aac5078103021a2832101c4cf11ba240a0eec3a5020a07bc0e8c2770e9d04ae09585c5142d04ae14083670ece158c29b824509c2178c1128a0f0c2226d441086a1040604ac27388230af20af40e8828106ce1d9c2b18537048a13842f18a17000a089450741d1942618240ee866303a217020eec6a10d320fbc0778a1104a205f40ee4281861e20741ae837f142d09ce28584ca804314543b3853715320082138c41505a909be50684ed0acd09ae50784ff0d52082209cc80d0d7204e2003c821000d099618785e11431098600281031419085610a811684bb27343378ab3133509262428714848f040c105c005141907c6120820b04b106e61c081b883db1204196414582e623ac0a240898bea022202ec2ed00ba28320f0c2b30a7228420efc577119609f208dc1090a02046a0c9c193186e05540ab8c11181e297c61c4035806a007a0dec1830ab901860de8060831b06f40c6402b8056285a023c575008d075e3698a12838725a41f0415b80f21a320a5c3110295016e3b4805a828b01a42c94019828a1a4200ac0150026010200bc019002e010200ec2e5003a0f8a061c4cf022e1edc30b40bd94b21022024c93b017a24ba008c88f009222640eb80c3016202cc0ad81c300220c5c2318a1683af142c50c89b30605061e20a840882b7030c05781c30092164405883510696056c1cf8a17062a061a0adc899113a223c31f815b143107461cf84d28387030c05885e8831325644d7825c82b723742ec85db136601644ac88dd0bb2176c4d9831d00b2254c155413992ce1042065c9690ad9030e50b80cb1431029e34381d0814326bc37a40658c1a054a024c89d009201945078a130c921d6c11340898e1e070a032ca170092284c0028a188093012450781188093286403280af0a5a226444e818903ae029c50b80b101660d441a5859100921d2c0c3861f0fae1f5410b89a704ae17c450840498a6614b444c889d03ae051c44a88dd019e156408c80490a021f5c049808904121e040858a110b9a090413c808f0bd202845088209029e107c1cd81ed027210d4215836d0836045c077800303be07c413981e0814301641f680030b860bfc13982708093033c2ac804903da1a5c2f483c300022a34084862708350126067855900b200c4273804902b617ac2f483ed00020a7a032c0af0a5a226444e80c30312075c44a8351069e164405088dd00ca0922050c89d1132062416380a7142e02c444a8351069e0d2c2c8810b030e1f5c3ea84ed05be02841bb8523025626945088609139a121c0068291011e03dc13c827d0a9a09ac18f41d782d6062c1634189936628620c3c415081217a413b867106d5029e06180af016202cc44e889506a222641a7859111c6029c1e483170c9601944d98a18814f164444c8351112a2274057834f11c602cc05883c9062e192c1248a1880cb14040538065094626744d28a11090e27340c48187019e091c2ac8059022e133c550895912a618841fd82ab03d209f42e7808f0b95062603280670a7a10fc0eb86ed031207ec227425d8ed20f9a124c52d0a6619ec4d9831d0682284424389cb138a091c02c84cf12b625644a986150ada1ea413e87db03120e243ef4247800602ac39c814f04f2023c39740c38a6e2862053c5d9014e174a050c0c3014108e63a08a12845709043ad8220809f186c301804e842b18342e041fb8a02162419241f782d61b7c36a831b142107c638d8a1083ab27c44138437159e1722078c9cf01e1073e509857507a9071608586591425070e6118a0f141a303c1e5878883630664384419d942e10c414983e2833709cc146418d80c21d7a0b8c4a5051500e66d8803882d3001450b4023804608aa0b3c057009a15f20b2c10309f6283a0b1ca1309ee0dca0a5c3ad06dd05266328185190214fa0a0c0ef0c56075209dc537115616d207ec57906a5032e50982c3000a283a030c5f508ce30b43c68c67038a018400f40c5922e382a05ec0c5120500d6219803480bf31cc210405594320fe40a388ab060d010661b8c3902d228341e58a0f02ce058a013c6df02e1007e2fa8467185a1e3422082b70d3a3174219819d097a0e1a002c027000a1b543ab801f0296208441184df0082009c002801f0296163c2e2404188160462010c8b909da16ba003c9b300810016086837f004e04ec0b5801f01fa238c1e98a1108721034002848701950016002801f004e0c72002c027003e03f447183d314220acc62e8055172617d4233815518d231cc63f8c9508da11bc02f8d2d09160edc00380050aea1d6c39c8a7b00420e5c70585c71ca210e440e88171b7635f46c98ba502220f7431b81ad0bde123c14c8119193a0b0c3af8c251a6a100436684490d0a1cdc6cf838f093a1e2c261865303a6129405e413b803e009c09d86510c9e178c2fd413b803e1d6c08c825c80bf0434013813b0dce05ac00f80fd11c60f4c5088055172631cc002875b0aea10e436c8ba506fe39442068e2702820acc62e85f508ce05546348c7f192a11b423785c702220f7431b81ad038e051c1cb881d102e178c4198dbb1b26))))) (q (q (q (ReplayFast.packedGroup 6 0x321a129c6ad008109464e68526849712bc0ca423186b6361a0d2cc73034a2842114c21904f508864e187a90c2508063c583908353067c0d440bf9a6a02fa0d2c783034907ae3c184ae817f0e3405f41e7842e0f4a0edc76b1c4e0e0a0eccc9f04323272033c06700d20de20ebc8dd077a096a0e2c3330032269a0dcca1118e60acc1fa41a98b720eda0d2cc7b032b0acc37c411d8246284c08f819513e204741138a0e832b048c509810f0eb628320c0c2c91b26366a0bec8df120505ee50986d503ad05be69b838e82d304645094081830202020a6c5c706f5047e086811f141a071450741419172114a09ac2a91425039e218840881cb0edc50b40d9869e0c3460840bf872a35046a4408383321022023c047141a042a023c083008e13f4090860905220daa023c0d9085602fc02340d9882a020c20440bf8906094c21a81b8808f0dfc27e83530236286405f84650b8a05f402384150106046450780d909fa020c148836a81b317a40948195028e03641008229034a06a420480e5042e160411840e5811a1a0c23a814103b6273c34a83f302de015206cc5e9032a051c094837f09fa0d4c08d8a1908ca05f408c85eb044215dc31f867d0812177c0a78a1908ca17140be8a0f033210c41e180e501e62b4410b89b1135600242808266817f0d9c057811a808f086408d8367010604645078563143208641bf80bf0eb615d427e8353008e0a441b540478bd20654042814701b223ac25f804681b315d43ad87790c9205ec2fc872c81070e7c04181950bd102fe2ba867c81070e841cf8609023605f40a38563017e0dfc1cf83a10c1213f41a985770c7e286433e80d904a217141cb88e301ca051c31f85df0bba286433e8a0f029e06644b38aa50bd617a404180e7063e15640988429029a0a3c15c811305dd039e50c80f301ce26c413f40e58bbe17741288a0f04a6092c0a78563143217ac2f483c3011a03cc07380e51362079c15581350d05039650c80f3069a039c4d8861f139e272c16080e503b1036605f837f073e0e843048563028e28642e2839711c608ac27e83530aee19f42da80470ab603641108a0f0bd617a4046816901ce187c4e781a503b505a65078147063e1dec1f44047828e28642e28005079a283c02387790c920f4418f83cf026205a40cc802f0bd20ae404181ea87a303cc4bd80e781f2039c20243cf941e1de432483c2830f0e5c218818680fb286403e8306869f0d3c3c686290d360b5a1e4c73700821dc21c3c4af0df20e1c1d2c2b307490f1e5d285c708850ad615a82e4878b256c29843c192ce254c20843bd9366006430242a98eb60aa21bcc57b0eb60de209bc13710da21a408b43b59426195c25a426f8ece09ba1d2cc710ee10e66306869e855b24ec35f86f680ff01fc3c686290d361b2a108c211143105861bb878318220f2c0b08c0e84231ec44e18211066d0a8e23682ac82db0e041c2846f030a05b2088c2a302210e566b286848723359434942cf9aca0b3a171c67505c50e3633a8d4e871317bc17141ad992606b21c3cc930ebd064e0c98c6a8017064c005415582aa31a21c2c15518d50e060aa800a80bb0174223437b80ba11221bbc05d18cd0d3e2fa8444867317d4233407f80fe1112184c41f0332102208dc4fd067101864f883fc806700cc08d403580c200d2132c9f10ccd01b61858264800f01b400341bd873206f2169c823069d0b360a7808f0ba9013e473804e83e3163c0f84029902a00a2156c46f055905b63c7816c855b0c240b642a380fe119a0eeca1118e60acc16641718a9e275c35e415782aa002c635846e803305c42f18157003226644c9881d142e09ec10c8469141e040a0b8c1570aea00644cc8993103a285c13d821902e2283c08141718caa06ea0abc0191426042a095c47108b9017e219805e803320744c98823102e285c1bf830f141a03f441089990ac20b4c1ae8d7d181e055c0aa84a1003231ac5c9827b0b8e2e9402e8c67058a002c2378219193e1e3c0e38331053202cc05883b71a82364c6dd82a31a5a17bc6a68d630d0a367c24e8a17181e28344c98817023204842f48a0f184603ec0ee829107960ab46fd82e5031a04ac28184310aae07cc7058e2705f21d140b842a3862e0afc3a785e881e326e4078420b8c4e0a8a066c1030415017e066805e86eb142c3d884ca86df14043bc851e82c3058450743638d9e04ac2f0435b8dae3504258435794260b0c0028a0e86a3232c0a1434f8dca10ba1a5c9d70e150d1e4d981b28413086419c40938ade16da042c147010a16d2048c093012208220f4c72103d2284219fcda710ea36a2198cd41142e12441db432f926a057a181ca190606003a192c4ff07fd09ce50c8453136609ca181c50b06050c863eb84e284e709cc1814053808a10741b3805282c7284c12f8162861b283c61183cb00d50c260a4878e85db257c19442e984be011a044c089089108be3aa87611449034645c87b109b608bc068811682d31a940b4820885cf283427085cc85c712346a08d4c85af17d4220406f8d861d7a02bc8130c79013602680570661010e0b9804280d730b43c6404f80ce01ac03786e7009d00de01b82e285070c7c14142d588060c3413942d18d520ffa166cc7f1929050e3c0814285973174159843a803f30945078a0d1822007a163c3cb1419) (ReplayFast.packedGroup 6 0x350415a409b9426046450b827b06be026c5c983390616284c5d285c700fe055c1c280b101660c5c01b899313020da40ec8d7d1b76364c5078c23079607e41f1878f038e042c0a58c0f1a5a06341c480bf05320e8c0f982f902de1d141578d9b096e382c1bb81e9027e127c3ca84a507da0dac0c881db1c3a152c1d28dfa81af286429b876701f9026e509810b1419002e005806b80d6064a01bc2bf006e285c1238a18806f0afc2ba8a0f006e1d6c3248a17055a1de41ec403797260ce406c8385182200dc1858ba50b8e0b1419982bf142e0ab464e878f038e283c04d8c2305ae05841718c5d073a0be46fd83a71c160d7c2b18d7d14320dfc1db8dbb1b26075c00c89b308a22844639814d002a0acc1c681750b720bbc31c85031b3612941bb86530e760fb41b5819103b638742a58039096e350415a409b873a0d7c2b18a19055a283c2ba8759039e0ed429b850f13861cd404d84cf0f521bcc0be4037857e283c1968a0d0502285c122835f0ac60d941b08a1906fe09ec156841d061615d40eb88dd003226cc508848103061de40dd81f1131a102419480d7003610d4215800f06060c7c35185bb009a14cc18d8117000613fc19d82cd006d0cb63ac85750daa1aac3bc8750857f284c08c8a13142e09ec05880b3062e0d7c2b18d7d14320edc61181f917262e942e3807f06720e14507832d07960f8c1998c9f0f1e071c17c8dbb1b2626cc00c810b181e063417183a303e60e342dc82991a820abc3b18e0b0c72366c1bb865303a612940a581e90f2a0fb41b5819103b638742a58dfb03a217a20a5c2bf029617a21d1c56b029617a2196ca13141a042a0f4cd930a0e00e42a88711096e01041de41c389ce0c920d5c8c90385005600a8017065a06ac1f786248077364c283803903d200ea1a6cc7314220acc1a6435f86160a1a188c58106bd024e3088767120e0fac26784e701250b6616c8a0e846317641e3416f82de08c20e8c3a30622074208ac57702290bbe17786c9059d03f61bf8a190616006414380fd0ac60efe07985e686db176c1df417786da2a340bb422b829e08aa157ca1708620a5c1bf82af05c90fce3b3873880cb28342ac8065022d06ae0d58a1886bb19f41bf835c87e301dc03c837f041e0d761b4835c87df1c1c50c41ab8f5e21e42a4416198ba05840d543078b4a167c1834175806a017c69b8174835f139c0d741a7942627c40d3406b867201ac06c438b9c420e2a150ce1f05410fb670f838a87cf3804706438d9a6e0e3217dce2705f50dae7138458837f06fc1b542cf859e0daa14cc29906d50f960df849885df0b3c24c42c585de0b121f1c78305890ad62598a16832b0ad4509416182c2065200fc01f14190ade21882b68497092c50c416180fe05821f0c07f184a110c0b08a0f095e166402e4169848e05a2107c20f14310c8e50c89c3103614aa15ac5250cb1093614b837f056a0932115c22b0645050e2808142835f13fc0d7435f89c2144a03fc07f01b10ac614b837f04910abe090837f065213f415882af098e0d7a15dc12106fe0ca409184fd0aca0aec1ae42ab9426063c15543df91ba19820cbc19706f72e4c5d285c706f50f762948a1687af0f5c4cd425184ea085c12843db939a23744d9881705350f5e56789a0877328644d983b885a31ec430a41af8bb60bc41684025804a06ba1eac5370e5901be6398b93174a0bbc03743d385de31ea19bca190bc60cda1c1c10b023e18ea155c2ab141d01be63d806e84df09bc50641e180c607841c143d1823e10a21c3ca110dbe144200fcc1105de31740ca801e869f232c28c42b7833210e415b4283981e31745d2837a84872834141860d0485094e18f894504a50c062ba875b0e71094e2d8831e83fb15dc1808a2483573174607834f18ca283402e81ab0df207f462e83870df2078412941a78dbe069a1e6cd7d02650c962ed86a906490f2650886df141e28443ba809681cb03942dc43c78a8e09f21dec1f30e890e5e1cb812106fe13f41a981d10c110e960e885e884ab26ac3a1424b93560952044cb93011107e65c983c683d331742a88711079207a40fc85fe841f083c08b4089974a171c04441ad847e0e940d641cb8bfe07220dccc5d013e0d6c6d38da90aa2366c43f83b30372361a003c0070bf618ec41184f6837306e40e541978496065a1d0c2e702110e561c9850683eb27944f58a24832f308c0cb8a0e804f2374013414d94220acc6398c5d1726053439b4197832e07d439b438398ba308c507806303ea00d2125c1e10e6d07fe7008382832b07fc0ca824b0b0e01720cac19503ff31c463d8a110df207fc1c340d986720362035c06b069d04461b3835e80d71664035407f80fe1664088439185b606421bccdff06f104ce1d88db1026507266d781c8871f19dc25343838cee384a1c0c62f094d0de63178e1286ef36846da436b9b3e126a1adcd9f1b690d361c0847686670e04237400b801611ba186c46d08dd0bee72884ac85b7394416d427f886a0bea0a0c141143101a6306827e80bb0bbc02e400780d2001a0d4c1a9142d0bbe1a78376822304443c642c18532126215cca19103a0cda156c21904f50aae50c82ab000a285a155c10314190aa628580fa84ff188c15642538aa61b141294267866a0cfc357867284b70f9419341cb9a6e072a0f4cc8903d2)) (q (ReplayFast.packedGroup 6 0x350450882b30b8e2e945c9833900fe0e1460882c518e60f4c11f8037141a31741bd81e1033e055c0e38331141e1c7450b83b71b2628646be80e5037e03346fd806f193a05340dc87630ca618e40e98d9b013602f2066cd931a82284415985c7174a2e4c19c807f070a30441628c7307a608fc01b8a0d18ba0dec0f0819f02ae071c1988a17076e1c745078d7d01ca06fc50c8dbb05f2003c28180cd141a042a066cc9d0372194c1c082fb019502f650b800f017a033204dcc23141e304404d8a0c8197107450b800f03220b6c1f6873b1c160ca408780ca81a3011c50b4037806e2834155810a806f2844507803701a201be0238a16806f35f46dd85c7174a2e4c19c807f070a3044162815714220acc63983d3047e071c1988a0d083a285c1db8d41001e364c6fd82f9006e28340854037942632740bd826d0cae01bc04e8337033e06a47058d2d037e15542818639094a366c17d835b006d03a670581871bf5039e0078a1302f6195432b8a1911ba178c07840d194261d6436a8194819b382c03e40cb820e0ea415840bd86fe0a5c14a8485020e043c38a409d86fe0a5c08380e70752043c124406d808e284436f821906fe01b41a94099981e308c50785c7174a2e4c0b786391a5a05d41378c5c811b27c4174404986f20122042c8ab0621012617c8048806f194c01b40678f2a12a417d8067034100de01b81908013272c0044049871e012203ec79509520bec0c8806785b60be41f64037806e0b6a024c2fb07da0e4200ac2f91c39003e50c8a17001e04640668a12801f285c00a839d082a283c007804900c628441328a13010618ac4e78697115623740858409030e1a540d188f911e624ec0a985590a660452031c0490d2e018c1ce846104c60c4c0e885e880c7284c2c1875b13e203a2024c1d1009228341ce846104c60c4c279404994220124506810a809303d45094015943200540c58a130092091c50b4049801e00540c58a130b06060c508816b141e1dd409a8a0d02d627c40b240438b0622ac29980670c7e02ec03e40159432005450b8168802b2864185801500c6003c2bb8a0f0c561e044558a170cfa273c46e89b30086033c228855906fe0124047836d099e18641e84063802a003c07a8062810318e421d876280c71c04506405991ba26cc06788ab0aee19f450784ed12b613742b982df016e034410a865b013101261bf800f115615dc33e8a0f064e043430c826b099d010e2bb88ab11ba26cc0678a0f0cfa1564086841904d60c2402c402b93e20c5419081450a5a058a00aca190056284c00a8043000a285a021c015141a040a00ac02b141e0b0c50c8d9317260ce42e38ba500fe0e140c2802b193a1e3c50882b318e630441e986f91a82067c50b83b7141a308c0fc8a0f001e063c0a68763040205b417182cf0032284c4f8837f18ba26cc46e88ab0ef215dc24082f91bf635f431c81b91b3607042948e0b094a041c08f810f070609640f786e90dce005415a84b7027e1cec1f682a10322076c70e854b079a07246968335067e1ec41a3809d119a08ba018c1b5027e154438884b700820ad2015c11900560e9c70583af075a238c0078049142e02f450c8577115635f450783cb17260ce42e38ba500fe0e140c2834d14220acc6398c5d0a4208fc0e3808900c60b8c1db8c2309020be46fd8d9308aa26cc00c80cf0216303c165838d0b720a64091810d0bd2032c094808d1a8225a44b3832b0ec618e46cd8377038212940218c9f03b21d6c4f880550102062443e803080870f2c1db85c7174a0be46fd8d9317260ad425b813f0e760fb4150819103b638742a583cd1a5a0dfc38a84dd08b6010a018c56d010900ae0078049017a28644d98a17021615dc455867d141e284446e80cf0ab2048c090810d024a117c065819901060c24207803100b2054c08a80030e7209ac07081470482053c0db827f05fe1a8c1be802a819707bc2bb88ab0cfa283c2ac8a11090205dc1e182d9022a045c0a780ef00061ce41ac82050b4209e40b380fa817b2834085409b8a0e00e46d38da90aa212dc43f83b30569012608c8049001e013650786110ece15dc50c88ab13861ce409d83d50cfa133c02688e3040e016418f855912b2254c33186210c1e05dc39380ca809b28642bb88ab0ece270c29b8a0f103a0efc085810d02ee0c241f44049941a042a01bc73b07d9003e50b8a19013608a41238a0f0586285c04d8a19006e091c6118a0f0452279c4f68993132a263c4c0835f06d209ec0ec8d7d06160dfc1db8dbb17262834608852905ae382c007839d08a237ec5d285c7009205ec32c404998ba007c07e80490016017c0cb801518e101265078525023d003e50b8037013628342948a19048e283c4c9898f1302261c1af836906fe0c2c1228281017a0f2421a842b001e0c0c28b81830902142c2cb85bb0a6604ac0268049054e1a0c07c823b022e0c6c00186b703d9002e17c8dfb1b262e4c611806b0b8e0b14005878f038e0b8c1c685b90532140c25287551a821d8c31c8d9b06ee194c39d83ed06d606440ed8e1d0a96141c0f483930f6206ca07ecb931432091c611806b0b8e2e94162800b0f1e071c1718c5d05f2283c6be83b71b262844639814d056600540ba838d040218e414c8d9b0a060ddc25286530e760fb41b5819103b638742a58039096e) (q (ReplayFast.packedGroup 6 0x10c26785590c2a0b9c3d4808c801f0dfc1a984fc8017284c08c800f143226cc46e8007142e283c012800b139e18ac3c0802b0aee22ac33d821b0cfa27ac4f281870036005c2ac8117099e18cc034860d07f6259c37d871f0ada289446285d08057364c6a08d7d0b8e2e945c9833900fe0e1400f8c0f058a327c3c78007141e0f2c611818d0352285c1db800f1432002c1b181f30ec618e46cd835b0f0200940ab81c70662067c0df8a131b76194c1cb81d31c1601f428381e91b4e36a44ad887910fe005c032811e802f09ac08f400b804a364c6a08d7d0b8e2e945c9833900fe0e1400f8c0f058a327c3c78007141e0f2c611818d0352055c0e38331142e0edc0cf81bf001e28644d988dd142231cc15982890132366c1ad8021096e00ac09f85771156074c33e800b13d627940c38e0b00fa07246d38da9066a0cfc44e8879002e286440e8577082a001c50b82b90ece15a41ea83f30096093a00bcc5d002e13b44ad81fd016e090c080893502b20f1432d80648017364c6a08d7d0b8e2e945c9833900fe0e1400f8c0f058a327c3c78007141e0f2c611818d0352285c1db8c7314220a2415980991b360d6c0ab81c70662067c0df8a19004212dc09f81d3001e00ac40e802513662374005837100b6095462e89cb030e382c03381c9002e0cfc4ad81fd126a0f1409c860d05ed00ae6be8d93174a001c00f8c0f193e28646398a110566283c1e58b931846171c1448021096e350419c807f070a0b143c7818d0352285c1db80991b360d6c509802502ae071c198819f037e003c6dd8653072e074c705803900f9008650783cb1846171c6a08b930e8a0ad40108c5c804b364c6a08d7d0b8e2e945c9833900fe0e1400f8c0f058a327c3c78007141e0f2c611818d0352055c0e38331142e0edc0cf81bf1432003c46e82f91bf600941b182d3092a18ac3c081f30ec618e46cd835b038200ac2bb867b00b21d1425b813f07020bec0c882db07da1cec1bc8e0b039210c414b837f112e007405584aa8057364c6a08d7d0b8e2e945c9833900fe0e1400f8c0f058a327c3c78007141e0f2c611818d0352055c0e38331142e0edc0cf81bf1bf6003c50c802506c607cc3b186391b360d6c0e08a130e3a0be46dd8653070200ac17d8c7103220b6c1f6873b06f2382c01d8431049a0eac15740259bf6364c6a08d7d0b8e2e945c9833900fe0e1400f8c0f058a327c3c78007141e0f2c611818d0352055c0e38331142e0edc0cf81bf1432003c46e82f9142231cc15982890132366c1ad81c1006200dc4f589e5004a15dc50c88ab0cfa26cc46e83230ece021409d80930d42177c2ee8953043a2892012cc5d056a12dc09f838105f6064416d83ed06f2072400b8335067e009201bc0311b2635046be85c7174a2e4c19c807f070a007c60782c5193e1e3c0038a0f0796308c0c681a902ae071c1988a17076e067c0df8dfb18e6284415982890132366c1ad81c114320be4007800b06e2317415a84b7027e0e0417d819105b60fb439d8379018a0b4400b40319b2635046be85c7174a2e4c19c807f070a007c60782c5193e1e3c0038a0f0796308c0c681a902ae071c1988a17076e067c0df8dfb18e6284415982890132366c1ad81c114260be46dd8653070200ae6dd8a17001e364c17d819105b60fb439d83791c1600e415d8431096e0eac1268744803f001c50b801f0056001450c402b803e284c08c40258f620d1c0fe400b94322374005401f800e283c161810a80170c8c0428222800f28340818a0f00561e0400789cf0b8e2e945c9833900fe0e1460882c50e3a283420e8157142e0edc6a08d93143235f416980311426327407385750dbe1e3c62e801f000e071c19888dd01ea157c0cf81a913ce27b46dd830f104206fc1bf84f704b21d5401b80311426283c0158781001e286416989cf0dbe039c2af882109ee285c2e281f1141a107404e800b00820a041cf810f09e605fc0124041941e13dc46e86df0c56273c06e892f11f21a62005ca170062284c0078a190056283c07380f5141a10743c086df000e0274705857505a6273c2af882109ee09646c98d410b8e2e945c9833900fe0e1460882c5193a1e3c38e801f033e055c0e38331076e35f40d481bf1b7627b44f389b311ba0be46118dfb0016140c0f984a518720bec133852f019500de6388233032e023c3b186391b360d6c329849f006e382c04b807d12ce0e5201bca17052e096c1944031941a042a015ca0f006e003c46e806f1432207404d8a1313e226cc6c98d7d142e0edc6a08c11174a2e4c2e38c7307a6283462e837b03c232740a687630c72366c6118a1105660ce403f8385058a08fc0cf80e50082055c0e38331037e00c40e986b506fe020408380bd002e00ac19080ed00021c5408e40179846283c6a08d2d0e8a04cc25b80170a6a072a04dc08101a22842040cb931b26350450b83b7174a171c6088c2318e62844159803718ba0f4c506837b03c235f419c807f070a0b1411f819f01ca01040ab81c7066206fc00782f91bf607040408a0d0215020664e803107020bec0654041813e0d6c2a887111b36010404040319726304438e8d4118e6284415985c7174a0ce403f8385058a0f4c11f8037141a283c62e837b03c2067c6be80e51432308c50b83b71b2605340dc87630c72366c018406f9b76) (ReplayFast.packedGroup 6 0x5ac3bc858d13e200f44538003143208f4009812f010e079439585ad011600b407089b706ea0ee41a180a50192175446e84ff043d000e08989b30206285c1bf8037007e000c01c86e70dd20b7c50c88a70dbe284417e823d06ea146c20e804100320a442794019941e00740cc8023003212241e74023825a1bfc011404181c2037c101403d8dbe284436a82fd143205ac20e8367008a0c142d6808b01aa00f409381050d6a003201ec6df14220bf412f800109e500ee01b80390daa08f436f8a110dd21b9c0b58103141e285c3bc858d119601840fd85d104be10741b3804500020c1404385ad0192010201cc039103a286201cc039007627c4568899d1366286201dc9f107ad00e601c80f5143100e60818a0f006e284417e84f30002004408f802906e6097c28087790b5616342d385d4806300440184037806e001c01c801107b6286201cc00700620f6c50c40378216284a01ac10b02320b1c5074033943226cc323400992d20022017c8cb09fe153c2eb402993e2284c0854025869e1e5a00cc4e5006500460088a170e8d004650c8035002202c42bc8007003226cc46e8119141e009403a873900521e143b987690a1617a413b8549065e184a014c011016602c450b812101f500960128011016602c418b8007139a237408c8a17141e00bc014807b007500d60858a0c8053133c08b82b70c1a09c41cd8348804b046450b8a0f003226cc00385d90a8e14cc43281df0d1e0d7a008c0070232285c50780110bb2151c0ef827a802300dc08c8a0f031600440218701006a17aa008c119141e004411b8007139a23740148a17099e00bc01d86210c8218343638083023e048c18b81290d322654012827a806f28340854035941e08ac135402f942e0e9c176847d0b79006e2b8852d000e20643d888b909e2147417a401580e20132008c0310232283c09081230426042c506811f1432001c0088355102e26cc0ad86470ab200543158781092a0b64135809112d2259c35d80650c3a01a44ac815e802b00c40858a0d0232283c0038a19023e285c0908123042600441aa89b3102e056c50886470ab2062c00a889d0312120400d896912ce00bc0ef808f10aa0154154873c8037283c0bb801b053d00be50c88170bba15b40af824b057a167c2e6401584f6285a008c007139a00c40858a0d002236ec09086090016285c0ec85791afa286462e8007172600f4047802f0592042c5068119141e0f2c06c8c0f18460b5c0f5833902aa05240d68333038e2e942e3803505c6017c01b82c1076e176c03a84e7035e09f43c08325050a284463987e51a820acc696802b02a20ec40e6800f007206d40e980150862013a00ace0b002900be017835e807b001c50c82c900163174018810b141a046450783cb172603646078c2305ae07ac19c8155029206b419981c7174a171c01a82e31afa285c0ec805f006e0b0409180b1062e00446dd820d024218242bc83b70426062c02b802f000601d42738781064a284463987e505663504696802b02a20ec40e6800f007206d40e9803d1c16005202bc0310216283450b801106bd013e14982e4807b284423f819b007900be018810b141a15e41b4867d0232283c50b81210246084c05883171366047c0278031021628342bc83690cfa133c1a28119141e048409180b1062e18243158057005e067446e82dc80af04640858a0d023e1a040d883090b79013e50888dd141a001c027807b056e0e6c032404f822e00ec0de80ce8083035428680c68063284c01883dd141a010450c8261142d01061618a0e806301045078a1300860c2c01880571432006446e8a130aea001c4e68041142e283c3bc83f1099e00ec30b804f0c821ee44b389690502047c1d6825909e61d543b0812902be0424183836e80af010450782c3141900c650c89b311ba284c2ba8007139a010450789f1006201340e284cf00761ba430b86410f72259c2cd84f706de08e42ef859f049608ba026ca19000e204c455804b80ee01e41074041942628641238a168017285c08f80410206002c0bd8a0e8087001c2ba828c808328640b4800b02d228341618a0e8077030c00340379a8206a2018c9ef035500ae3b183b70c710096465857700ad007e02480e900f9006e507855907860b640a78358802f35f450c84b906ee194c24f868900f900560ff83e709520e2c1b58191002a076a007c2eb03020dda005ca0f0016003c50c88ab000e204c4dc815b0a6e03cc0038813115614dc2bb8275021628340428559022a18fc128825d0c42182c37789e513d6094c1fd400f800e28640058a0f05c2285c0858a0d00c60132005c007042234b45c980d90016286433286cf0672205c4e6831d0e2e05b4611806b03ba1e3c1c48a1103f231cc3778c891372191c6dd82c91afa283c5d285c7051618940d280bf0582285c1db810b141a303c144809905d6194c0e9800f1c1601f428380210971002e5078017142e042c0054017800e283c28b82e0801728645068767000e237413a8225001624ec352811f04420e82007cdbb000e286410882f9059235f40c38dfb07020bec0c882db07da0de428387450971002e50c89c301ad001e0058007142e28640028357141e003c0238a1104ca01b2007c00b142e001c50c8005141e0d5c10c801f001e237450c89b3019e082c32483010eb6)))) (q (q (ReplayFast.packedGroup 5 0x13f4143400d801231cc2e3800b18ba2e4c1418103011100262e3800b172600345098c9f006a2e940048039181e07cc6118118801300240158013000e153c0178781142e0034509802506da18ac05980b1193e002c62e80190b8e2e4c5d2807f02921e3c0118d411b7600dc46e8a191afa205c4d9803302ba1be40cf87630352009c0188039141a0d742ac84cf022e18341e286c70e8a005c33481190bca1a5c20c40178022382c00b4039801a284c085402f801a284c50781188057002450b802506fe0d4a012c00d142613f2006c011003a2862004c0110012283c00381d514260462004c007119615dc0048143005d002600888dd000e27343158025001215dc015878103aa284c46588270a9e0d2c499896703be0a740a185dd0142086c4d2800d0dfa07d4085813707322832006c011000e209c4e682a5084a03fc0fa800c805f004400387b70aee00ac3dc802f022e05cc46e89cd0c56285c012869503aa284c2a7825707be05c408580d3141a0d440048a17000e04f417881df07820282017c0070aee00ba012c0070aee24e446587811276009201bcba5001631745c985c707c2017403f8c0f18220f2c0f584430206308a018c2ef143100ae2ed802a805f232c118400f801e2862016c005143100ae3c0802e805301c4025401b80362862013c02b142d008e15183308033002c62e833902a900161ab8a17000a283c008801d06ce08240908179024e006200ec3db000d00660088019008e2844152838703ce001c4f8856109f9006610c87790c920014135801104160f6c2f18007003227c42c5401991ba00444d9829b138a272c1ed80070432001407687a90c2a133c49a8915121a09a405c858a8027163c05a8a128023285c0188235143200445098013000228341618a0e802700045068005142d003610b866e800712e405340018002284c0854001800200dc50b89f10026000c04780271422286418e83db0c3e003417e84f28003285c0838019006e007405480ad0a1a000c0518103141e000427b816b0022008c0818a0f002200a400180a3000213dc11380370b1a023c225825f001a169c1b74023862e04940d38a10803b00dc185837f0221006601b8019075a0ebc02840198206283c008877906321aaa009c81d1431000e0818a0f00721b9c001889103f608b2001c03700721b5411e800303ee051c06d816b0dbe28440f182f3136e0b540988a190dd2040c50787790b1a0dd4139888f111a07ec04a85d104be038c05d80eb0825000e50c803700721b7c5088a1700760dfc0018053051e229c1dc833d01ee0eea001c0390dbe284436a8037143200ec0818a0f142e) (ReplayFast.packedGroup 3 0x8425c800303a6004c2ac801500e6070c00b8011141a001c50c8665102e23743d881410036256c3f285fd0a46054c11b80c0802f34b400b80111afa001c50c8d410016002450882b3006e007464f86f9001a1cdc0138c73181e283401084b90032077411f81a9001e000c0cf8c5d061a071c1988a17076e0b241f281d3184600d42e38b931a5a0ec40e4801f097e285a00fcdfb0091005e1d88e0b039201f200ac0111846303c50680071432285c1db88170066350400e8c9f13660b246be80350016002450882b318e6171c62e88dd1726133c08b860d078a34b41d881c9003d004e0038a19142e205c00a80290ac6)) (q (ReplayFast.packedGroup 2 0x2455c8003141e16fa004c00700122862001c00314262864008801c801700441a0400980221992001c119174a004461180091432007464f800b14220acc00687370216303c506801903ba00dc11f80071a8235f437c81a9004e003c0cf8c5d061a071c1988a17076e0b241f28817006600d463985c71726) (q (ReplayFast.packedGroup 1 0xc2b080ad02f2284c016862c800b000400180af0b15000650b80010006284c0578367023500060008a17141a001450c4003800e000c0058a188007) (ReplayFast.packedGroup 0 0xa17000600042c580050002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x804a00000400000000000a000000004000800089024000020080040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x804a00000400000000000a000000004000800089024000020080040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x804a00000400000000000a000000004000800089024000020080040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 43, 53, 74, 77, 84, 87, 91, 107, 122, 157, 159, 206, 229, 231, 234, 243] 0x804a00000400000000000a000000004000800089024000020080040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 21 ≠ false
    have hv : Q7.OrbitH7.ext p d 21 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 37 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
    exact (j14.mp hpred)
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
