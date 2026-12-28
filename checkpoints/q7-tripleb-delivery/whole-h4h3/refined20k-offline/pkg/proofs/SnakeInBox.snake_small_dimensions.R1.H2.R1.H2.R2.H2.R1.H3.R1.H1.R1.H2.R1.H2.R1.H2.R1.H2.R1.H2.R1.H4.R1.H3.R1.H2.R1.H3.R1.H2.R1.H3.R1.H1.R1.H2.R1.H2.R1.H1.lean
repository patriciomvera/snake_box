import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1be36c4f85f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x114621440))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1d22e454889) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x13224444809) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xe35bf37c)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1f23a472869)) (.fork (leaf 0x1e61d439863) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xb613425843) (leaf 0x120810)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x12222408809)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0xfedf625e)) (leaf 0x1aa34c4a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1d61ac2582b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xb8d6a236)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1f63cc758bb)) (.fork (leaf 0x14224446889) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x12b8a6)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1da394668ad)) (.fork (leaf 0x1ee1dc39867) (leaf 0x13d673282))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xd7da8248)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xba15426845)) (.fork (leaf 0x17e27c4b81f) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x109e0c416)) (leaf 0x3e86f0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 14 5 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(inc h 22 4 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 2 4 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 11 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(prev h 25 5 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e6394718c3)) (.fork (leaf 0xde1b43584b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xb0d5a2b2)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x19a2744680d) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x129822)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xba13425845) (leaf 0xd0d9a244)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x13e25c0f817)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x103e00260)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ce38c53867)) (.fork (leaf 0xfe1bc3382f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x11e80c)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x5a034)) (.fork (leaf 0x10e195) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xf7de825a)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1f63cc69873)) (.fork (leaf 0xfe1ec3985b) (leaf 0x1438d6))) (.fork (.fork (leaf 0xe214426811) (leaf 0x12681c)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x2023e440879)) (.fork (leaf 0x15629c51883) (leaf 0x1548f8))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x134838)) (leaf 0x1fa3746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(prev h 0 2 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 23 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(filled h 25 (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 20 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d639c728e3)) (.fork (leaf 0xe21a433829) (leaf 0x11762726c))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x1d62ec5582b) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x15623445883) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xe65c5250)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1de3ac718ab)) (.fork (leaf 0xe618c29833) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x121892)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x1308b0)) (leaf 0x1ee35c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1da1b42682d) (leaf 0x126645274))) (.fork (.fork (leaf 0xce12423843) (leaf 0xbdd742e6)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16a25449815) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xf3de0258)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1021e43a859) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xdbdb024a)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xea1cc2a853)) (.fork (leaf 0x1422744c821) (leaf 0x1528f4))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x10ce12266)) (leaf 0x1c23746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 15 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 3 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 19 3 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 12 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 26 4 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e63ac718a3)) (.fork (leaf 0xf61bc3584b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xb4d62234)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1478de))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12a8a4)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e23b4758ad)) (.fork (leaf 0xf21dc39837) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xd45a1246)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x7e0dc17827)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x107607262)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1021c434831) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xb214424809) (leaf 0x11f80e)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x2402803004003004)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1606b9296))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xfbdf025c)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1021fc3785f) (leaf 0x146685286))) (.fork (.fork (leaf 0xb615429843) (leaf 0xe05b9370)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1ca2d452825) (leaf 0x15687c))) (.fork (.fork (leaf 0x1ce1a433863) (leaf 0x11161b434)) (leaf 0x1c237c6d8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 1 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 10 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 24 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 50 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 21 5 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 13 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 115] (by decide)),(prev h 27 6 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fe37c6789f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x115623444))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1be35c678c7)) (.fork (leaf 0x1d62ec568ab) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x19226444809) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xe45c1380)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1181e9)) (.fork (leaf 0x1e61dc39853) (leaf 0x133e604be))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xcad8e240)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1762744d893) (leaf 0x1646c1580))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xffdf825e)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xda1ac2682d) (leaf 0x124e42274))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xbbd702de)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1aa2644a893) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xf1ddc256)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1e23bc758cf)) (.fork (leaf 0xee19c2b837) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xd9dac248)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xba16c2684b)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x10ae0e41a)) (leaf 0x3e86f0dc1b63486505a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 14 7 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(bitC h 51 1 5 (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 7 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 51 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 22 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 18 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 11 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 25 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1d639c718a3)) (.fork (leaf 0x1d61ec3686b) (leaf 0x138840))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xb2d5e2ba)) (leaf 0x1ea2f45a895))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x10f18d) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xea5cd252)) (leaf 0x1be33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xfa1d439855) (leaf 0x1408d0))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xd259d338)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ba2744d81d) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x105e04262)) (leaf 0x1f23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ee39c63867)) (.fork (leaf 0x1de1bc2782f) (leaf 0x12c651278))) (.fork (.fork (leaf 0xd212423809) (leaf 0xc357f2fc)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x72064)) (.fork (leaf 0x16e27c4c897) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x12e8ac)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1021f43d875) (leaf 0x145683286))) (.fork (.fork (leaf 0xae15429843) (leaf 0xdf5b736c)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x110619430)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 0 6 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 16 5 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 24 4 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 13 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(prev h 27 4 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1d21e434867) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ea3cc728e3)) (leaf 0x1da2b44682d))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x19a2744688b) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xe75c7250)) (leaf 0x1be344678c7)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f63ac7186b)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xa213425845) (leaf 0xced96242)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xba1540e815)) (.fork (leaf 0x1b627c4d893) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x102dfe260)) (leaf 0x1ee35c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xde1ac3384f) (leaf 0x128649276))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xbfd782ee)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xf5de4258)) (leaf 0x1c234467851)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1ea3cc71873)) (.fork (leaf 0xfa1ec3986b) (leaf 0x14267d284))) (.fork (.fork (leaf 0xe214426849) (leaf 0xdcdb224a)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x20238440861)) (.fork (leaf 0x10e1a1) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x10de14266)) (leaf 0x1ba36c6a85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 15 6 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 23 5 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 4 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 19 7 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 12 6 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 26 6 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1d2394718a5)) (.fork (leaf 0x1d61ac3184b) (leaf 0x1398c2))) (.fork (.fork (leaf 0xc611421803) (leaf 0xb6d66234)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x12223c46889) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xee5d5254)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1fa3b4758cd)) (.fork (leaf 0xfe1dc39857) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xd5da4346)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1622b41882d)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x150870))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x108e0a264)) (leaf 0x1be36c6989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1e23a4728c9)) (.fork (leaf 0xf61d439863) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xc758723e)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x11620c05803)) (.fork (leaf 0x1422644b889) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xfcdf23e2)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x18622c41803) (leaf 0x147e88288))) (.fork (.fork (leaf 0xe615429813) (leaf 0xe25bd24e)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x1da394568a5)) (.fork (leaf 0x1622a453889) (leaf 0x15787e))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x11361f26a)) (leaf 0x1be36c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 1 7 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 17 6 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 10 6 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 25 3 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(prev h 21 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 14 3 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 28 3 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1be35c6789f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x114e22442))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1da394668c5)) (.fork (leaf 0x1762b4558a3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x19224444809) (leaf 0x14968b514))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xe3dc037e)) (leaf 0x1da374668c5)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1d239454869)) (.fork (leaf 0x1e61ec3b873) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xc9d8c240)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x15222414809)) (.fork (leaf 0x17627c4e89b) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xff5f725e)) (leaf 0x1ba35462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1d2394628a5)) (.fork (leaf 0xe21b43582d) (leaf 0x13a844))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xb9d6c236)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xf0dda256)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xfe1dc33857) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xd8daa248)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xee19c2b847)) (.fork (leaf 0x17e27c4781f) (leaf 0x1518f2))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x10a60d418)) (leaf 0x3e86f0dc1b63284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 14 6 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 22 5 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 2 6 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 18 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(inc h 11 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 25 6 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1e63ac738e3)) (.fork (leaf 0xf61b43584b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xb1d5c2b6)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xe95cb252)) (leaf 0x1de3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xd1d9c244)) (leaf 0x17a2ec4e83d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x4207c0e81b)) (.fork (leaf 0x1422744d895) (leaf 0x14e86c))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1318b2)) (leaf 0x1c23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1de1bc3382f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xa212423809) (leaf 0xc2d7e23c)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x5d03a)) (.fork (leaf 0x16e2644b893) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xf8dea25a)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xf61cc3585b) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xdedb624c)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x10fe18268)) (leaf 0x1fa3746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(prev h 0 4 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 16 3 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 20 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 13 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 27 3 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ce394718c3)) (.fork (leaf 0xf21a433849) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1d239c728e3)) (leaf 0x17a2b45288d))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f23dc738d7)) (.fork (leaf 0x15623c45883) (leaf 0x14c691520))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xe6dc6250)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1e61cc31833) (leaf 0x13666527e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xcdd94242)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0xde13c1780f)) (.fork (leaf 0x1b62744d81b) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1025fd260)) (leaf 0x1ee37c6b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xe21bc3382f) (leaf 0x13b846))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x11d88a)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x5)) (.fork (leaf 0x1aa2744c895) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xf4de2258)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1021e434859) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xe214427811) (leaf 0xdc5b124a)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xf61cc2d853)) (.fork (leaf 0x1822844e821) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x10d613266)) (leaf 0x1fa3746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 15 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 8 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 23 4 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 19 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 12 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 26 5 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x1d61bc3584b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xb5d64234)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x11018f) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xed5d3254)) (leaf 0x1de37c6784f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1da3ac728cd)) (.fork (leaf 0xf21dc2b837) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xd55a3246)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x620bc1682b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x132834)) (leaf 0x1ba36c6985b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1d239c728a9)) (.fork (leaf 0xee1d439833) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xd216424809) (leaf 0xc658523e)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x160eba572))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xfc5f13e0)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x12622c41803) (leaf 0x144858))) (.fork (.fork (leaf 0xb615429813) (leaf 0xe0dba372)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xde19c31847) (leaf 0x111e1c436)) (leaf 0x1be36c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(inc h 1 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 17 4 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 21 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 13 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(prev h 27 7 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2023846e8d1)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1368bc))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x1d62ec558a3) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ea3545a875)) (.fork (leaf 0x11e23445883) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x1288a0)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1de3b47586b)) (.fork (leaf 0x1e61ec39853) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xcbd9031e)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x13a2340e80d)) (.fork (leaf 0x1762744d88b) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x1005f93f0)) (leaf 0x1be3646b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xe21b42682d) (leaf 0x125643484))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xbcd722e2)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x110a1f)) (.fork (leaf 0x1aa2744a893) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x12c828)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1428d4))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x12589a)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1a233c2884f)) (.fork (leaf 0x14227c4e891) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x1338b6)) (leaf 0x1c23746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 7 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 22 7 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e639c718a3)) (.fork (leaf 0x1d61b43582b) (leaf 0x11de34270))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x11a804)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x2023e47b8e9)) (.fork (leaf 0x19e27c4888f) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xeb5cf252)) (leaf 0x1de33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e23b4758e5)) (.fork (leaf 0xf21dc39867) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x123816)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x14227c1081f)) (.fork (leaf 0x1ba2744a81d) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x106605262)) (leaf 0x1c23646a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1021c437851) (leaf 0x12d653278))) (.fork (.fork (leaf 0xb212422809) (leaf 0xc4581300)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x2102202402803004)) (.fork (leaf 0x16e27c4b893) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xfb5ef25c)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x145e84286))) (.fork (.fork (leaf 0xae15429813) (leaf 0xdfdb836e)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x1ea3545a895)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x110e1a432)) (leaf 0x1ba3344e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 16 7 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 24 5 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 21 4 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 13 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 27 5 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d6394718a3)) (.fork (leaf 0x1d21a433829) (leaf 0x1378be))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ee3cc738e3)) (leaf 0x1822c448831))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x19a2744888d) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xe7dc8250)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1f63ac5586b)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x122814)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1035ff260)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d239c63867)) (.fork (leaf 0xfe1bc3582f) (leaf 0x12964b276))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xc0d7a2f2)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x4e01c)) (.fork (leaf 0x1aa2d44a815) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x12d8aa)) (leaf 0x1e234467851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1f63dc79873)) (.fork (leaf 0xfa1ec3585b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xc214426811) (leaf 0xdd5b324a)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xf61cc35863)) (.fork (leaf 0x14e29451883) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x10e615266)) (leaf 0x1ba36c6689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 88 [96, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 15 7 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 23 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 4 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 12 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 26 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1d61ec3584b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xb7d68236)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x16224447889) (leaf 0x148860))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xeedd63aa)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1e23b4728cd)) (.fork (leaf 0xee1cc33857) (leaf 0x141852))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x124818)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1722dc1c837)) (.fork (leaf 0x17e27c4b88f) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x10960b414)) (leaf 0x1f636c6985b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1e23a472869)) (.fork (leaf 0x1e61ec3a873) (leaf 0x13e84c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xc7d8830e)) (leaf 0x3703e0600b916c2a04c038))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x14620c11803)) (.fork (leaf 0x1722644a889) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x12f8ae)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x18624c41803) (leaf 0x148689510))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xe2dbe37a)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1722a452889) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x113e2043e)) (leaf 0x1be36c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 2 2 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(prev h 17 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 25 4 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 6 6 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 14 4 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 28 4 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x15224444809) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xe3dc024e)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1d239464869)) (.fork (leaf 0x1e61d439833) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x120890)) (leaf 0x1f62f45d8ab))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1322240c809)) (.fork (leaf 0x13e2744d88b) (leaf 0x14c868))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xfedf63ea)) (leaf 0x1ba35462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12363f272))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xb956b236)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1a224446889) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xf05d9256)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1da3946686d)) (.fork (leaf 0xee1cc2b837) (leaf 0x13de74282))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xd85a9248)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xbe15c27847)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x151872))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x10a60d264)) (leaf 0x3e86e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 14 6 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 22 4 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 2 5 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 18 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 11 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 25 6 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e6394718a3)) (.fork (leaf 0x1d61b435863) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xb155b2b4)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xba15422815) (leaf 0x1298a2)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13866927e))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xd159b244)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0xee15c1b817)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x103e003fe)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ee3bc738a7)) (.fork (leaf 0xde19c2782f) (leaf 0x13c848))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x11e88c)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x5b036)) (.fork (leaf 0x13e2644b893) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xf85e925a)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1e638c69873)) (.fork (leaf 0xfe1ec3585b) (leaf 0x144681286))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x12689c)) (leaf 0x19e31c61847))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x2023f44087d)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x1348b8)) (leaf 0x1c23746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 0 3 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 23 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 20 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e639c728e3)) (.fork (leaf 0x1d21c434867) (leaf 0x11762744c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1f63cc6d8d3)) (leaf 0x15a2ac4682d))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f23dc798b7)) (.fork (leaf 0x13623c45883) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xe65c5388)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1e61cc31853) (leaf 0x13f84e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xcd593242)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762744d81b) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x101dfc260)) (leaf 0x1ae34c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xe21bc3582f) (leaf 0x126e46274))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x11d80a)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x2023fc60881)) (.fork (leaf 0x16a2744c895) (leaf 0x159eac556))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xf45e1258)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x114a27)) (.fork (leaf 0x1021e43a839) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xc214427811) (leaf 0xdbdb035e)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xee1cc2b853)) (.fork (leaf 0x14227448821) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x10ce12422)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(prev h 15 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 8 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 23 3 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 19 4 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 12 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(prev h 26 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e63ac71863)) (.fork (leaf 0x1d61ec3786b) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xb5563234)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fa3ec758db)) (.fork (leaf 0x10d18f) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xecdd2254)) (leaf 0x1de37c6788f)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xf21dc33857) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xd4da2246)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0xde19c17827)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x10760740c)) (leaf 0x1ba36c6989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1d239c728c9)) (.fork (leaf 0xf61dc3a873) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x11f88e)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x640a813024043084)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xfbdf03de)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x146685508))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xe0dba24c)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1568fc))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x111e1c268)) (leaf 0x1c237c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 1 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 17 3 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 10 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 24 7 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 21 5 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 13 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 27 7 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2023846f8dd)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x13683c))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1de39c678c7)) (.fork (leaf 0x1762b45582b) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ea3945a875)) (.fork (leaf 0x1922a444809) (leaf 0x14585a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x128820)) (leaf 0x1ba3344684d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1de3b4758ab)) (.fork (leaf 0x1e61ec39863) (leaf 0x13466127c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xcb58f240)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xba1340e80d)) (.fork (leaf 0x1b62744d893) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xffdf83ee)) (leaf 0x1b235c69897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1da1b43584d) (leaf 0x125643274))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xbc5712e0)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x10ea1b)) (.fork (leaf 0x16a2744a893) (leaf 0x149862))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xf25dd256)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13f677282))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x12581a)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xda1ac2684b)) (.fork (leaf 0x14227c4e899) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x133836)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 7 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 22 6 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 18 7 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1e639c718c3)) (.fork (leaf 0x1d61b43584b) (leaf 0x1388c0))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xb355f2bc)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x19e2444788b) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xeadce252)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ea1d439855) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xd2d9e33a)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1422741081d)) (.fork (leaf 0x1ba2744a88d) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x105e04406)) (leaf 0x1b235c4c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ee39c53867)) (.fork (leaf 0x108a0f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xa212422809) (leaf 0xc3d802fe)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x79072)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xfadee25c)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1021f43a83d) (leaf 0x145683504))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xdfdb824c)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x2642c83903a0680cc11012) (leaf 0x17a2d44e895)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x110e1a268)) (leaf 0x1fa3746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(prev h 0 7 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 16 6 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 24 4 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 21 3 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 13 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 29, 17, 9, 57, 89] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 27 5 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1d6394718c3)) (.fork (leaf 0x1d21a433849) (leaf 0x13783e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1de3ac738e3)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x19a2b44688b) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xb215422815) (leaf 0xe75c738c)) (leaf 0x1de344678c7)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d638c5586b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13766727e))) (.fork (.fork (leaf 0xba1442684b) (leaf 0xcf597242)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x13a2540e815)) (.fork (leaf 0x17627c4d88b) (leaf 0x1686c9590))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x102dfe3fa)) (leaf 0x3d86f0d81ae34863096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ee3a473867)) (.fork (leaf 0xde1ac3382f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xc05792f0)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x87)) (.fork (leaf 0x16a2744a815) (leaf 0x14a864))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x12d82a)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ea3cc69873)) (.fork (leaf 0xfa1ec3985b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xdcdb2362)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xee1cc33863)) (.fork (leaf 0x1141a1) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x10de14426)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 15 6 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 23 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 4 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 12 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 26 6 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40880d) (leaf 0x1ea394718c5)) (.fork (leaf 0xf61ac2582b) (leaf 0x12163b272))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x11b806)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x14224447889) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xee5d53a8)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1da3ac668ad)) (.fork (leaf 0xfe1dc39837) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xd65a5348)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0xee1cc1b833)) (.fork (leaf 0x17e2844f88f) (leaf 0x1508f0))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x10960b264)) (leaf 0x1be36c6985b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e23a4728a9)) (.fork (leaf 0xf61d439833) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xc758730c)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x12620c09803)) (.fork (leaf 0x1722644b889) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x12f82e)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x14624c41803) (leaf 0x148689288))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xe2dbe24e)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1d22a453889) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x113e2026a)) (leaf 0x1fe37c6d8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 70] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(prev h 17 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 10 7 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 25 4 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 14 4 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 28 4 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x398370680ce18823026) (leaf 0x11562326a))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1762b45588b) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x15226444809) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xe45c124e)) (leaf 0x1ba3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0xee1cc31833) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xca58d240)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x19222424809)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1646c1298))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xff5f73ec)) (leaf 0x1ba3544a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1da394628a5)) (.fork (leaf 0xfa1b43582d) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x18a15422843) (leaf 0xba56d236)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x16a2644a893) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xf15db256)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1e23bc758e7)) (.fork (leaf 0xfe1dc33837) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xd95ab248)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xa213c2684b)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x10ae0e264)) (leaf 0x3786e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 14 7 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 7 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 22 5 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(inc h 2 7 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 18 5 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 11 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 25 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1d639c718c3)) (.fork (leaf 0xf61b43582b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xb255d2b8)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x10e18d) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xea15422815) (leaf 0xe9dcc252)) (leaf 0x1de37c678c7)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xf21d439855) (leaf 0x140850))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xd1d9c336)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x13a26c0e81b)) (.fork (leaf 0x13a26c4681d) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x105603262)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ee39c638a7)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12be50278))) (.fork (.fork (leaf 0xb212423809) (leaf 0xc357f23c)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x6604c)) (.fork (leaf 0x1ae2644b893) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xf95eb25a)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x102a03) (leaf 0x144e82502))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xdf5b724c)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ba3344e88d)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15587a))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x110619268)) (leaf 0x1ba3546689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 0 5 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 16 4 (by decide))⟩,(up h 103 [99, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 24 3 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 20 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 13 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 27 4 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ce394718a3)) (.fork (leaf 0xf21a433829) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1da3ac728e3)) (leaf 0x1da2b45288d))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xe6dc638a)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1e61cc29833) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xce595242)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x420740c815)) (.fork (leaf 0x17627c4d893) (leaf 0x14d86a))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1025fd3f8)) (leaf 0x1ee37c6b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1de3a473867)) (.fork (leaf 0xfe1bc35867) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xbf57723a)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x85)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xf55e3258)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1ee3d479873)) (.fork (leaf 0x1021e42c839) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xc214426849) (leaf 0xdc5b1360)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1b23542c855)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x153876))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x10d613424)) (leaf 0x1ba36c6a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 15 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 23 4 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 4 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 19 6 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 12 5 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 26 5 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1d2394718c5)) (.fork (leaf 0x1d61ec35863) (leaf 0x139842))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xb6565234)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fe3ec798db)) (.fork (leaf 0x11318f) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xeddd4254)) (leaf 0x1be33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1da3ac728ad)) (.fork (leaf 0xfe1dc39867) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xd5da4246)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xde1ac1782b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1328b4)) (leaf 0x1ba36c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1d239c72869)) (.fork (leaf 0x1e61dc3a873) (leaf 0x13065927a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xc6d8623e)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x110197) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xfcdf225c)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x14622c41803) (leaf 0x1448d8))) (.fork (.fork (leaf 0xe615429843) (leaf 0x12789e)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x13583a)) (leaf 0x1fe37c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 1 6 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 17 5 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 21 7 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xe21a433849) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x1d62ec5588b) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x13623445883) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xe5dc4250)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1e61ec39833) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x121812)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0xda1341680d)) (.fork (leaf 0x1b62744d88b) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x130830)) (leaf 0x1ae34c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfa1b42682d) (leaf 0x125e44274))) (.fork (.fork (leaf 0xae12423843) (leaf 0xbd5732e4)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x12c8a8)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1021e43a869) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xdb5af24a)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xb215c2a853)) (.fork (leaf 0x14227c4e821) (leaf 0x152874))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x10c611266)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 15 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 12 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 26 3 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1d61bc35863) (leaf 0x11e635270))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xb4561234)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x2023e4748b9)) (.fork (leaf 0x19e27c4788b) (leaf 0x14785e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12a824)) (leaf 0x1de33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e23b4758cd)) (.fork (leaf 0xf21dc39857) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x123896)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x15a29416825)) (.fork (leaf 0x1ba2744681d) (leaf 0x14f86e))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x106e06262)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021c434851) (leaf 0x12de54278))) (.fork (.fork (leaf 0xd212422809) (leaf 0xc4d82302)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x610a212422843084)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xfb5ef3dc)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1021fc3d86f) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xe05b924c)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x101133) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x185703604))) (.fork (.fork (leaf 0xde1a433863) (leaf 0x11161b268)) (leaf 0x1c237c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 1 2 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 24 6 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 21 4 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 13 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 0 (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 27 6 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d639471863)) (.fork (leaf 0xf61bc3686b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f63cc758e3)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x19a2b44888d) (leaf 0x14685c))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xe7dc838e)) (leaf 0x1de37c688cf)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x122894)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0xbe15c0f817)) (.fork (leaf 0x1b62ec4d893) (leaf 0x168eca592))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1035ff3fc)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d239c53867)) (.fork (leaf 0xde1ac2782f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xc157b2f4)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x5702e)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xf75e725a)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ee3cc69873)) (.fork (leaf 0xfe1ec3986b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xdd5b3364)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x2023c440871)) (.fork (leaf 0x15629451883) (leaf 0x154878))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x10e615428)) (leaf 0x1ba36c6685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 15 7 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 23 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 4 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 20 3 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 12 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 26 7 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1d61ec3582b) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb8569236)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1f63cc758db)) (.fork (leaf 0x1a224447889) (leaf 0x1488e0))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x12b826)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xee1cc33837) (leaf 0x1418d2))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x124898)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x20230440841)) (.fork (leaf 0x13e25c4781f) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x109e0c264)) (leaf 0x1b634c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1f23a4728a9)) (.fork (leaf 0xea1cc31833) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xc8589310)) (leaf 0x1171b9))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x18620c21803)) (.fork (leaf 0x1722844c889) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xfe5f525e)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1f23d4728b5)) (.fork (leaf 0x18628c41803) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xe35bf24e)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1d22a452889) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x11462126a)) (leaf 0x1fe37c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 2 3 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 25 5 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 6 7 (by decide))⟩,(bitC h 27 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 14 5 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 28 5 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19644b1447192ca16444a1868c849f093c6f2446f849e378a236c87110de25da234c95f07f60fdc0e2424f9bbe093c6f04467923a25da0e4c1c912bd117632c896288af244448d897688a71b7c39d444b880e271420444458eee1fd43e444418efa08c221fc49d12d509fe13f8279042510ee4af816508b606fa1ecc28907b110de0b28400886b0d741ac82328387070c4af442d8e7a282c3a0442591f623f41974423905620b41184421919a1cea1f9c4bf09310c2e3ea87cd12ed0c26184830b04250f66141821287af258c25f808d04050f5625f84c10ca90f4e090812304650f463b1876704610ef624c8303860a0c0c10942f592ce0e9c1d58213048a0ac2178c2f505e2084a1d3c3ab073701ec06f43958756020406f438b85f20bdc10943898ec20a9a1b7c2c9059e08ca1a3ce011c210a3e1478c42868b0a3c6204343851e30fa1a0c28f18790cfe1478c3a8337066c5ac433d83362d5a19dc19b16a90c8e0cd8b52863f066c5a8426584ca2d2a18ec26516910c6e1328b46862f09945a2431584ca2d0a133c26716590c4e1338b2a8623099c594430f84ce2c9a186c26716490c1e0058b1c86030a5456342ff852a2b12170c29515850b1614a8ac0858309bc552427584ea2a5215ec27515250a361468a86852f0a34542426b94ee0a5c1358a6885770a5c53242ad92b614c2155c9570a45053e4aa814e85531ddc153c7f50f810a9617f8212854708e42a7876d0a890a3e61b8001187106fe0df895e84e7044c014811884e301ec03a426d905e20c411842698ab62582133cb2104762c8a132cb3f1682059e0b3895e84c72cbc4d78b3083372d341218b4e81f72c3458589ab15c503ae0758af68017002c5838af70336002c1498295160e03ec55b8ac715b2002c14a826f160e03ec5848aef15e22b8c56a8ac505462ad20cdcacb13522b3207dcaf7155a2684557400b854a03ec14a8ac905262aec1478aab04ea2a6c0cd826504ce09a413682630016383c7068a2a8017002c51c426384c6291a136c27114a109a61368a5e84cf09a4537426584ca29fa0cdc273151903ee14a829304de09d41468add15be2b2c5668ac7156e2ae45568aa7152a2a1c07d826b04ce299c5348a6314ae066c52a40fb94ee03ec53842a5852a0a4c1378af315ea2b8c14f8ad9158e2ae4151caa5153a266c54f429f95c62b2c4d38acc852f0a5c529823714a90a5e1338a56852b2af411e8abe852709bc1478aa884df0a4c14a826f04d6099c53c8a7b14e6299c5348a6314ae065c52a4295851a2a22149c275152d0a3e147828d04e62a2a147c27515310a365408003150509d65478239152109ce132826f14f90996134826514d909a6136826914b909b6138826d149d09c613882731c1a382c5144273801628da138c263148909be132826b14d50996134826514b509a61368269149909b6136826f1c163824513426f801628d2136c263148509ae132826714b109961348265149509a6134826b1c12381c512426b801628ca134c2631481099e1328a4904ce09a47028e03144109a60058a2e84cf098c51e426584ca099c7038e051445099e0058a3084cb28fc131c9591475002e4aa8a2c801300244f2800a84b300244f1800a849f00244f0800a849b00244ef800a848f00244ec800a800f00244df800a800b00144c38006848700144c28006847b00144c18006800700144c08006800300044bf8002847700044be8002847300044bd8002846f00044bc8002846b256c4ab8972846725644aa89708463255c4ad896e842725544ac896c842324bc005420d901a002a0ffc80b001507f637a800683f31bc400341f78dde001a0fac6ed000d07ce374800683d71aec00541df8c02001a0eec5ff000d07662fe800683af15f400341b58a7e001a0d9c53d000d06c629d8006834714e400341a18a2a000a0cfc5130005066e2878002832f1434001418f800e142c0024189800e1424002417d800e141c002417b800e14140024179800e140c0024177800e14040024175800613fc0004173800613f40004171800613e4000416f800613d4000416d89d600220b5c4e9001105a626b8008828f1354004414589a600220a1c4cf001105061eb8008827f0f54004413d84ea001209dc273000904e61388004826f09bc002413184da0012096c26b000904ae13480048223099c002410384ca001207fc263000903f611e800081e308ec00040ed8472000206dc237000103661198008819705ec00240c982f20012062c177000902fe0ba8004815305cc00240a782e20012052c16f0009028e0b58004814305a4002409f828e000204ec1430001026e0a08000813304fc0004097827a000203ec13b000101e609c800080e702a40024071814e0012037c0a5000901b6051800480d702840024069813e0012032c09d0009018e04d800480c30264002405f812e001202ec0730001016e037800080b301ac000405780d2000202ac0650009014e0318004808f0184002404180ba001201dc059000900ae02b800480530154002402780a60012012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x2f942efcbcf0bbb2ee42a4cba70a6f2e4c28ecb7f063f0c345b5431596220aea186c5250a3a0c7c18a8b33161e0c3228ec51d16bd149657c8521959e2b9214bca63052d0d1e530829686030d1c18085211bed0c061808dfe868f0d1c29285211be914961808dfc895712ac6db85251b5912ae2558dc08a3f147c6da85251b55147e2558dbe8a1f143c6d985251b51143e2558dbc8a0f141c2948d3a8a0f11e46a44345868a14a469c434588f2351a1a1c3430a5234d21a1c4791a850d061a083430a3631821a1c53118dd0d066388c7a86770cec1a0851b18bd0d062988c6c867731c463c432386460cec28d8c5c867714c4635432398e231da18dc31b0646146c62d43238a6231a218dcc7118e90a3e147831b0a72309a18dc53518690c5e1a283170a72309218bc53518650c3e1a1830f0a72308a187c53518610b161a082c50a723082162c535185d0af615e833b051a2cdc18d42bd8a3a2d8a15dc2bb06460c5c1878b34857714745b04297858a143c28f82bd052e0aec29b45058be22582280c65b0cbe198432e85050dba08d4296873d0a02141a1dec96b097a0ef20a4c23b0316057c0a4454580021b84360408d847215242a24075847202b4046807485db08e403d82ed00e9176e14282a88bb30d3c4e283508baf167c15145d586a6267c1a645d392c218cc4f68630890f121c08d40ab847a02aa24cc49912d5128e251896a8ba3195c4b145cd8ca6258a2e5c62f12c116ee31689608b6f18cc4b045b58caa258a003c0070d7916ce00086c0849b093446a44ed909a25a212cc25909d916c634689648b0308f42c0423f800208fa2d7c247101d16ae11d814887b7091c1ed45a98486180a2d3c23900e90ac615889668b4b08dc01641c5838a257a157c2af12cd09de0028276838307044af40678006019a103c20712c508261048962840b08144b1420b8416258a15cc2b912cd0ade15b896685670acc4b3459b909e25a22cac85112d1164e42989688b1f09644a7458d91d225aa2c1c8ed12d5002600489508aff23944b5457d8c5625822bdc84912d115e6475896a89e7239c4b5449b893625aa207c2390a890c4600484f285c3103c20a8974851b0c441468b15161a2c2c094428d8af60b842bc828d15d22b3c162850f0a3e0af414b8537057629844c68a628af70b845718ae7051a15e656580b31599131e67a84c719ed15de3eb85910f850996264816504c902e605d80b9042515d64af8159039a07222b0c2270092044a2afc0b1024e038229bc53714e9148e2918dd48abb148c6e942e185c22c0228fc51f1541143e2878ab08ab7258c0498227040515564b085570aa3258432f862e8a8722b445984668a83329c1688ca88a7f2f843318be28a7b33d43d18cf68a7708bc1e785c7022904b64b382b1025a0aca29ccc1d045e306a293cbef17e22f845f18bd5137a2f3215ac2b512cd13de06f89a501b90fce0b28408860f01f403c81be85ff1fc43e041c7838e257a160c16112bd0a7e1f9896a852b1324101429388be060c221426f9296149a117c22f12bd099e306860f0461099623184f684c7258431989fb0c5d03f604f80fd0425066e3b68769046103ae08b899f023903a61ad835712e902f63e28a0d0f81002e13185390336099413a8b3d04ce0bfc160800b04de0a4c14a8b1d16162c7c565829f01d22b2c5858a9d017903a65528ab901d62b2c58580e9155903ae5638ab5158a2b6c57780eb16050b061608ad5060e03ec57542ff860e03ec17f8aef160a002c58f45398a3a2d9a131cb7916ee14e41318b688a7309d459c831d067a0c4e28e8b6484eb0c4c29c82e1160a09d417f8af08a732c6c1708aff15ee2c6458689ad16150b8613a8aed15d60a7c146c26b15a109d613582c115ad09ae17085390a7609d4146853704d514ee28f8aa28a73143c559453794e2014453945359852001c615453198c6001463245299a620f3c697452592ce36942288da68a4725a46e884f11b9d14866f882591be50c066fc80091bf50bfe1608adb0602143c1498ab685830bfc290851f058114862878ab48a3f2a7454f80808a3b2d6c4b286108a37315c1308c548407080c4b1451988821f0228bc96111f217bc315451592be116c28884350a27056c0e681c68a23257c0e880450385143e5568095155d14366508cb5196e329c6548c9b139a324a285c2e9048a0cda284c235047a08ca283c75b12ed141639d87430a5a140411a875312ed14063a885008a0718c44b045018eae08d20fbc96903fa07dc42642e385c6259a27fcd830826361227ec969109e281c42844fb85ca0b6c11942fb811608ca152c2fb0549127e24f896a89f30d24088834e89ef097c20044f59036207411844f192162582277c3d3006e03821f6c69b0d3e00f4070405180a2257a1f5c3ed07d6084a275c84b12d113a66c188771b09138e3d787b1046913763e389f50f91135e20589b3080913563f887fb12ed134e4a1877f0b3e1f02244c963092e122410144418efe1102268c9230876258a267c9650d621a32263c7ab0f4e08d2260c9b1038912de5ca8ba8896b1ff43e544679226119a256c95f039226cc0e144ab9b7209346dd44a199ea0d7c67b449d844e0472249c2eb093d121e4ce811688f7332c66e44799a7a091c69f446f9bb611ba23bc3dd093111d64e884a088e7)) (q (ReplayFast.packedGroup 6 0x141459847038e06257a385c70b12cd1e466f783008f1f16642b6840e88b31164221478d910a220c11a478b92422094477446588ca116c454478784ae0d642ea476f961a04a4585475d873a0e4a3adc25f077e0d4a37cc6f912c51d6649f881911dd1d5e01785a48b1b25ac491858c84d309a42ac83348ea71d3c4f586aa8ea3116c22146ab92c21974355474f92c219742f685028e9b1b9c436474b92be05943a0874300a211940df41d98afa07642e5474984b608fa1d6c3ad12cd1d1e01985a4819310042048257019208ca384ccdb19da1c2239bc097035d1cd625f84a4810b021438641e1971e07845c8466b97c219ac5f142bb99aa33a467f426b92c216ec4fb85ca81f709ac07d82ba868f23e44b0429780fe19ca01fc347007e0a5a397c89d113613ca393cd83110a3612392cb8f03aa2e421b5ccf506d633da390c4cb097a163238fcbb7177d1c761e1811b09f20f4a337cbe10cde2f8a271ccf509c633da38dc46512bd0a2e148828b04251c6604380aa8e2f1cf4504873e8e2b347c1d88d208b1b15e450f858c8e1318dc329863b1a2e18fc1a287088e1f196c38746cf92c6197436747138a9e08c2388c0810ab2037a0eec1dd0a051c3e33089768e1b01dc2d3470b988a092c623404d809a1a4236dc6db0e851c263238d570e02359c383cd7b1b1d1c1637388cd0e850dce1b982328e0736bc2328db08e03180c300824f0c0a0c4c237833c8dff197c11a46fd8252001a37dc54f081d1be632f856b0b691bde2a5840e8deb15bc20746f38a9e16ea378c963099205942ad41d78afa075c28146ef8eba1d644bb4265885a09922b4c56912c502d605a80b704251bb64b1808b040a1bae037806b01c91b2e46488ad1151151636585448dd3259c224803d0561082610389b104111b5605a80b70cf11b4e11181c68d9f17d42e8445d88020d240b3809508b91b36130879906911b1e0e684e68d8b04b433981a88d8327fc2d846bf8d861b5c2d946bd878602c41c943e990660fa44b546bb82c216aa35cc17f0b5509960b284c904ca1d0439e826108ca100235bc08b040d07e62ca81f909d51aae2f685ba8ad315a432f847313fa16d2350c8150d41133626184cd0afd1aa64398875046902362b1808c87c70f8c1ee89690d4b23e4279448189021a92353c22f0b6113064af84c103851a9627884f28d431b242a24223844608a44ba4693848a08fa348c02f016e06042d2468f84ba08fa04cc099012e1262346c96b09861264345c1e903ce084a344c6af0d2a16c2343c1cd03a210d2342c2210b6119fe0af85aa8cf30f9c1f28212834b06944da81a68ce707340e8823289e313c44b4466d92d623dc40c84f28cd300c40c685a48ccf165c20746659042208c11846599042195e36f85b28cab0eb44b346538942340a073c0e713320382308cd870a1d17f66af8d788bf7357c6b943439aa234941a145f999f6343a2fbc51b19d517ce6688cea8be3334467245e9995a330a162c2c5192d179e6418c968a6b320c64e45318a6a14c22f2cbe717f5178e5f38c008bc313bc5e845df97762f422eecbbb17ad0e2e1c58ba8861b0c345c3454996da2e1a29cc30d170114de5b68b808a5314a46c485fd1ae114a629485fd1ae914a629485370bf6354a294c5291ac114de29283430bf2349a292c5250bee3442292c5230be633f2291c51b0be2339a28dc51b0bd2334a28dc33f0bce331219fc31b0bca32ba18dc2c50a723262162c51b058a0c6c19f8c4c8a37146c64242c58a420b142f18c128a4314742f08bfc8a3b14242ef8be88a1313bc2ee8bd289df13bc2a48bbc89df0e2c29b8baa87170c7c28e8b96863f0c3418f8b8284e308e4009838b04e10c3618a830d16dd012e00e801b016213ba016c00f001a08dc025827f0059139e17287550ebe0b6c284446b8d7219fa0a9c46b02a50546273815084d709ac30842bb84d62bec15d852516250c5613583150a422bf2255c4ab0a45181e25586068c07180c30346519b023652326cd7f1b2919266c08d928c8f35fc6c946459ab235b231fcd591ad518ee68d85068c6f33cc684463599e23422319ccf31a0d18c66788d068c5f332c66f462d994632e2315cca5197118a66518cba8c4f329465d46258682323a147cc07051d188e604828e8c432f7c5f9461f97ba2fca30dcbdf17e918665d88bc68c2f2ecc5e4400b80162e8a30ac00b1741184657d831484d718441358ad28c232b3c57443019bd20c0219ecde706010c766f48dec8627379c6f6427584ea2e2a15ec2751711002e13a800b17190a3615e8b7084eb1844189833d063a0a3413a8b3a8c230af45ba460b857a2dca180cdeb0601093e6ee824e8a47373429146079b96148a2aecdc90ab918166e3855c8957368c25546039b4212aa28fcd9f0a3d18066ce851e8a1f366c28745ff9b32143a2fecd5d0a5317ec6a745079a5a141a1a2cd2b068911e669484790a5234da23cc4791a8917ee2fc85fb1a4614a469945fb88f235022fccd0d0bef33e42f9cce30be3333c2f4ccc10bcf32ac2f2cc950a73146c640434198a60d0219dcc5106750c8e62783228a63312c18d451b867e14e42988c490a363162298c53118cd14e66388c72851f30641474317982e0c5a187cc15061d14d660882c4867f178c19f8535181e14e460f45358a6a30b22f1cbf90bc3) (q (ReplayFast.packedGroup 6 0x257a3c0c7c913e21f0238cc3d30e311d26200812b081119be3ba877904610bde3bc8571081d09e617b824504f21d22335c0f701cd149e092812705c20f4a20fcbf10a4e2f2c5ea43478cd619bc11a42b5883225d205fc7d70f8502b65f0867717c501f64b382b513820aca03cc08f0b4d00de05680af0425009e4b48967017e009c11d8965129211f42458485091e123442a807900fa202401b407d903212342478485091611f44b28949004e02fc4b3885500f200dc11d85a10b3e213c371823080f3285403e834700f2107c4af407d8a0a01f41a389650ed61e0c1d582490f0211244b0857d029600f4119882103a2257a42bc7bf1acd2156247848b060e257a34fc25f0ba9061e34c869f030e2102415c9c1066520a622d84008d83116c20440bf817e259a2edc5a10b3e08c22bdc113134a0452183c18b0d750b064b485050af502fe2ed89651292122c24282c112ca02fc2d0859f0cca25a205fc037102625a201bc95f00f201f44b2845b0812100405f812b046600dc41486c1045e20ac183482980fa2594339844912c2208441442c18582062c4af42c18916123c16045db804e08ec4b2847d090a12342ed88090b42167c118884f0dc5214e49188ee90a309842ea46e38b661b7c37185d4909f168411d859f0462092c3c186c912d121361a789c30699092e1258966829b05342764783866e266419845db8bb6258447c8968868f0d1c4b445db804e13944b2894908fa122c242848f091a25840c38783109a052c0a684ed12ce1124125803d109e20843b587c30caa1ba415785db00aa21441194783830e214c0c3876b109a1f0c0a68783104d214e426814d104e13b404087db0661214608185d4909f0eac19b47838f0613b2426c5ab02c2257a425c6550f8520de41b89689093024c1a748418892168a41fc78d000608ca41ec8fb11dd20de27689f90b251bd649088ee86cf000c1b3823285830b042d545a3807a069a214c1610801035605f8404804f035401344278dca16ca20fc8ef1242156a0ccc8f911dd035622d895e804f066406a89651292136426f848b091e009a0f2c95f038a26440e341e39042075a04dc96707561ba2020c03707560392013c0270316257a013c41f004e16ac41b89610082078c0f280e88083259421485b1006a2082013c961084e259404d807906b2010434f85b1045e257c33981550356009c0e1442792ca182220fc41f00f2026c37a441f883e062c4af441f92ca16442d183590b56052c1e987730756259a020c09b00f201040d680a308690666245848f084e107c0cc4027804e10d2214c22f038d0666214819902c2257a0ccc5ab0332257c02281c4885320dc2d5843502aa257a06ac42901a920ee11381be81ab122c247883b12ca136426f80d5030e258401a882103c6079407440d58102061c41389690a2e010406a81ab03a2257a41dc187106e16ac21a815512bd20de0a584349067204c48f88ee906316c411781c8904f25840a68826905b1a7c01a80e0905700ac0e348298b62257c11781d1035601e40e348278afa23e44b44823901606aa410c6990d3e06a240fc471045e070a40bc157030e16aa407c2450425203608b80610225202e28289688f031e0404083328deb003c00986f50cf216aa404c5a108812006400827309f208ca401cc93196631fc2f346f582c2257a2ccc5990de920060908089023101a606f806901c11fde04983488fe723e44b440a7834e029c0d447ef824a049c4ba42e985d2097434947ed827a08ca3f5c09105d91fa61ce83b109b91f9e3b783148fcb259c15789cb056d1f8e3fe859d0f810dde32a83cf06ee1f223efc95f02b607340e247dd848608d23edc24b12cd1c064b487031afa19443d18700851b1e4c5be895f16d21c941468b8517311c2638187150f2a1c223ecc7030e0118ee38a863a86871e5438a83428c231c0c30845ff8e0617fa23cc71508f1182e3c9860a8a631c2c29843238e160c8a28ec793007e1474600433b8e160cea312c70b0c490af63c982bc8fa71e4c146430d807e1e4c18642758f2609d228dc03f0e161e4c28d8ce486371e4c385803f06350b1601f87930e160b122f0c793007e1782284c793007e1422291c03f0e161e4c291433f807e1e4c385833f198514e601f87930a7114863c9803f0a411f3e01f87930a3a2fea1c5c793007e0e2a18fc793007e0c7a18ac793007e0c5207dc793007e03ea277c793007e13bc5eb46198016186230bc00b0c2d17de3c9870b007e17da301c7030c0512ae38184aa8c0f1c0c303451f8e06147a300c7030c0119163ca86448c7f1e5431f43458e2a0d12283c7151a3a141a3e3c7951aa91efe3ca8d568f7b058c2d547bb84260a9412e83488083069c02081ac8f73059410547b78a4e2ed45df47b5915a22cc4bb46778cf619dc11a47b392c2197c131477381ca262407147718ee21dcc11847b188b605840df47af816204623d5cca709ce32a21b1c36306d225d23d4c281050e084a3d3c96b124615fa2e7cb0d0b9e2c2a15dcccd09420aea3d2c9630992059410247a39b1e36442748d6f1aed1e7e6c1878d1b090b3601f879316fa0e2a165c2cb059a25d23cec7f50f951e6e0b281c68f2f093c302846f0f2118561df82e70691002e3c9861500161c945bd400b857a002a3cacd4b07d235323c9cb2f12d2) (ReplayFast.packedGroup 6 0x2e94284452387422e94493858b0a4514e649385388a43249c5d285208f9f249c5d287ce8717249c5d2838a81f7249c07d44b7974a12da277cba5124e13ba30ccba50c31002e5d2800b17622f222fbc3a1174a249c2c585f6849f2534127446f929a11ba4bcc3a1198d25ce5d28bae92e32e945d6496f874233224b6c8050a5e1cea4aec96b094626ec24d46ff8cba1bfa05dc7d7128a16443e14033806602ea2bbc9450aed1e763eb89450b221e7219fc967073e1ba218dcba50742249c18d85e9129e0cfa3cbc94d0c0e1e5a3c6c41b047a1e32160c80b09da285c16045a392ce240445b85a292b725ac3b5866c9053132441449598ffa1f12262cba5124e14e439284b6896712cc262854c8bc7178c187495792d623e42794955920216524a9c9c7055d00a6014804709592546038805310b1055e0ab814b0b55253e4358c92929b375c2658dd88c2f2e945d78616883f2f6c20f494b845e16c24a4c96b128220942c141dd83be077210dc6630436258a4a3c18512bd1ede4b18bcd17b21eda49cc039059e01f249bc5e50a6124d61a889a306a524ce21a82eb06711ade26186b692632f8410b8be2925f01fc1d58772863f249c57b876f063d24b6118866f0b6524a6261855a862b249c18a87e6924f2b2c0598acc91b32f045ea88d88927130c24947458ffa1d122e7c7c7193d10a610983db81220d2218ac31501f6173c57b42dd8cf2097c214412f825e0b741ed48eb824623aa3fbc4c90fed247e1ae80890bb1246e65384fb19512466049890c922f32d42868ca7195223846438755015a24561878beb17fd2446653856519510df6059865506fa1f0a062c0c50465243e17588aa921b0d244e7834a915710d43c3834f011208ca363c5350d8d0afe02882bf0e7507662a881d886830cbc0368336861f162c18743178b160d02147c58b0c362f6c1478bef0c4a300c316831708f61f1c3188c9f0c7632d43238cc911561f62298c58b0a61242e2c583168c47162c31148658b160a3a18dc58b06350b162c582c4867f162c19f45878b0e219219ac233086a092419a490785b61cf2482c4c91207022c1a6490188a2259a47ec2d1056523d641288f1919a22a22d2c34f069a0f3c1308742817702ec02485a4852f0cdc1998249052d23b625384a90a990966254825891d700d407348e983f2077c11a48538eee214a473c35300ca0d22472c4bd0996160a471c39905ce0e4a38fcbef083e14fc38f441b8836107411946778cee2582470cca70ebe32a246ccbed176a177a41fc41d107d235e4b0854f0af9235604085ba91a7195437442a992861684154483f883620fa467c0a508151bd64a186f49053059441448c98e36233421b40d582ba0352462c59f04cd111649f84449187118c21b48c185de15fa45fc09307860d22310c96b103224fc310458b981a0884605427584ea2df45c243a1997e0bbc65e42a38b160a8a1cbc39307420e5c4ba411181fe044419a439b827a04dc19a4251842602d41cd423f84a208fa45ec07f01ba01c419a48bb84c2096c39d4437897e10da45cc3ab007a13da138c03704e122d64af8183037d15360e981cf12e9103e2a6840e8cc325dc33089010b9522c6009800f0cf212fc0b18404915f22a45004273878609ca455ccd91b1e33b46bd8d03112a215a453cb690a922e645cd872516f614da05fc19b017d229649380089123248447c875883b3076411a488d816611043e0453d99fe340429e8ce10be11efe3b8882c8da7362c28f46218ed61882363ccb10a82200a310c8f709e5186e310861b17c22f8c5ec8bcd137a2f2a322c96111f2075a282c5ef0a0a17b436381aa8c7f257c1ad83570d0e1b4a292c96908da25dc47f84ec8a0f141c29243238a0e18fa187c30f06450af615e8b9c84eb09d45cf45258f7e191223cc7bf1ad10d0e23c8cfb1a290d061a1870b007e1e4c292433b86761c2c1a08c9090e30cec64647c78676322a23cc4790f8d0d1668c8344905f05e4448482d82e621c23edc82f0fb616ca38cc0210e310396091803701c91d963b2888c902f1a6c41647b18296205a3bdc18b0f611d4e3a989608d9b132c3664545902a1512344c68912c919663bd86589147153c3334669851219a21f9c4bf07e509c600682708eaf01243ab427987ca09e23eec28307be0ba22ccc7790b3115963aa84fb0ebe1f7215acd831b0a13fc15a430787c20c1a2a3c5470aca103a450c1030276100a2b1c5630a8e199a350c7690d4115263058548913f08ec109489d924615e244cc23f0425225668b8344912322444b44893889e09622c6c96b0eca23ec2c648918d5217b4276488d91f6214a442c54f05ed220e1e28392910304644c8811a8c7718ec31f4757815e06043ab487f85be0b8c4ba47919ab625a42fe8d910c0e093c3c8846f0c0a147c6c58d8d09d235bc2fd487b8f8e344c23c42098412258a3d1c9691ab6358c6be86510c06093c3c8846f0c0a1e8c30048779206163a439c24b0b650b8e65382e3195121c627a886f8d9216ca16fcca9194e0b7c4b3486b994e273465445f98bf20d0a36dc7f50db521a64b286ad0d2e16c2433c94912c921963fe87d70f951086373842090c706bc4c781ac90c319bc3e0485f8ae21bda42ec58b0a960bda42cc139046521564b18bcb0a7e213e5ea8bea8fcf2b8c3f345138a26)))) (q (q (ReplayFast.packedGroup 6 0x52c4d187ba893b099c27a882d1152098448082af014e26fc0d444898c1a258413385db0a9e175c2d8863904c50df6231895e85f712f417e88bf04ba0f0c049892903ce07a405c85610f7506f64b0869b0ab2098c2c481b78c1e20b413340cf819e25a209cc0810ee5033e63f8bf716d21f4c13a8973176a2f0c4b089650aee1c0c4538971177e107c601890b0f8e185c30d88650c4a2b8c0db89451a1633846cb850d19261f8c64f8af70c4e1dbc4af8b7d10d61c942ee8509122e2fb44b78bff0c5e0c3c64382fb179a1f3c29886c70bce25e466d8ced0c6e194c44a8507093a034443d85e90e36259428689450fc619b40db895f1366324c17d892903d2079c11380930c1e18344a3896712c215dc01e84c910321224454890106fa033c15781bd079e22343e086ed0bb6000436482130dc6012409c85e48bd311e46e287008bcb19cc256449d976a25842f4831b194e32a4470875501590bee63f8bf7176a25842bb8703114e25c45df886b0bba25143f18af70ede2da45718b7d12be1c942848bed17fe0c3c64387d304ea185c4b98bc30c362194312841f1806242c3e38c9f0c4e245c4b7862f0126251c3e68967007a14fc2f285310d8e179c4bc82fb12c21c6c4af89471212251440c87591152193c321864b0a8624042eb869504ce1d3c2aa85030b621afc11a8823016618740dc80070252127217dcdc51a16338466d8ced0ca622546ad88570c6e141c4b0871b12be183c30689450fc624246cb870110f603442f48ca7195223843aa86ff0dfa342c6cb8811103613d46b785db0a8e1e7c17d46fd915224041be85050a051436231895e836f2da43e9827512e62ed45e18bcb17b225844b1853f17de25942bb8703114e25c45df8855180a242c5fb8bff061e21c430b861b0c460cec6708c7f190e1434650896f0c4e18bc4b489610aee259c01e8c7f17ee1c0c571853f128a342c5da8b690e3624244af8b7d10d61c942ef85e50fc61f342988af7128e1b1c3b7831b12f2034466b8cdb10f633a46768d050c6e22542838479140a371440c875911521b2c48e89011166150c38786ad0d2a174c2d88823016606e40ea81b70dfa03aa502c9451b2e1c02501cc87139928064f28bea90fb257c5be87250635216642c8352849b21f412649ff842627f63d4874693f3095c2ea455d84ae08ca13bc2770ce514a61e1810d069111be25585ff049e157418e846f06010bee67082fb10ce14a24fbc3cb0609275e3eb855912121b243c482eb13ad27d61da89748f9b1f343f887c88d5f1abc4f649f38246074403349f18b2227aa2b6c56d114527b650185b093d7271450149e792d625044be46cf8ad21b3c11a46618cc225824f2c53f1799278e03d807893af275c1a9479d89d624244b444eb835e202c27541bd92c6089c0498961131a00ec0dc81bd0356208c24482050ba613e4054879c86fb089c3408821017a06e41e7898c819f258c113809306fa0ddc067898d037a12224c0c6dd130127865f08be3042f085c3ce49df8d1a07a407e49d98126089c2bd49d180b2037a4c9c1cf13250ab602882ac8b13162420786390b611c2e6538ca911c21c2a363cc7f0d8e259a4e7c261121926de4af8b7d0e4a1422435cb6912be2df439289b6900725e44358802939b326c4dd49af878626ba4e5c2e701d217620fec2e701d20d4a0fac1fd03e9270e1e189c2938f300c485441b9b06106c6c249c58d3616c24e1c4bd07ea0c1433c49c192ce00f44bf49bf8baa2166473805580aa21624decb9912e110a620e87aa854b0a942144305860a26ba1edc30507b51e3e2a7878e937732c44bc484b92fe212c15849b78a6e12da4d8c3cf070613724d7c08f069126b650188a89357057c2ad45a98bea21d42f6865d0b5126a625b8bc0934f12dc2ef425385ce10d4129498f8aba11ba17dcce119b6263a129c353069e094c17d49a597fe0c3a3f6c35311ce1fb24c7cced0c6e194c31d88950c8e215c6bd8d8f0c021e5a257c0930ac10ae615c8966828f12bc0a3835285730ae44c782b68a43148429847078e0e143a4d1c7a90065268622d895e933b360c3c68d849337176c1c449998caa262a4cbc5550469034666b8ce9094233fa067c093044e130c440880101a2033c0534993843a06a24c8c089110119a602480af0cd11e2e47d878a8063023c109402d806200b24c6c0930af5262e3fa84dc930f260c2f84985846215be2b788a29307179c2f449818eaa1c524bfc967073e0ac24bec96b11f613ca4bdc30b0f2525365f0821b17c51bbe65386ef1951249e17e839f0d79201e04a86fa8fcf259430446578d92206c32b47d98d92195a369c64710ae1b4a3d1c51f0f2d1e7610d82328013201c00447958ec21e723c9c4d50f951b4e6bd8d631b1e35dc369879686cf33d467b836b06ce138a3c8c6c90dc216ca0fac1f50e290b1616285e88e2b1cfc4f487428e171d5411a4709894217e2302c60508dd1c0e49387e6874325343c843178742249c5d28316851f0e844a6828e8e0325343d1458b929a1c02166cba5124e0b32294c94d0e11143e4a687d8807f0e845d289270b161c0c3c987950e2a1c2c01f85290a1d17a61d085e88a3b249c5d2851c8c5f0e84317447b874211ea186c9270619146e1d08927174a162c28d42c5924e2e9416245e1924e2e942f04509924e) (q (ReplayFast.packedGroup 6 0xe8243bc7d510ed21966b78d651aee364430383130c0a147c4328d8c93e312fc21f429592c6059414a49e5845e27924f7c0911385252e3b5894a93db08b418849eb80061e7a4f3c25505920b1a491c183039719cc0e5489d92d623ec2bc44d19246134411389628d8322744b5441982ca1b020edc1db0465104e20c841312e902d605a839f07252616113843a910b167c442418d87a226120c5c18d031527960b381be93af258c11389c2938b1c944de498d809e089c4c6486d99ae356c0688ce910f6341444a83230c3911b6236886c9387258c25f816504051ee64b184bf0f71213e5df884f13490a4e224829285bb12f416e498d87962632146cce101a2194c43d83450519062e0c58212905f2ed45df882f12c126fe2ce89588af315e450e84f2925302c4113809307862002314c92912c10d1e649862d0c52329c65488e1193e1d543e3834713572fac3d841bd920206f44d649a381f60c5457b813915c526862c28762808f259402389498ed21db41334807807a0e7c070457184fe201a023c0470ae225a2023c96312c2011c22d895e8b1b25ac4908948863f2b8c18f404792d616343b58046931332d43174979926e14fc4b047098a361c224b8c9610bc225c24b9c01900fe24ca4b8c53f126d0fbe1f78d8292df0a14493493d800a1bfa3c4cbbf10a90c063c482e706010d7e19085d486030d7c2ec424f849e0c0237ac0890235108e21186f48bc70bf449e430f8bc62794187496d8d36098a49ec3c3109112d62ce84b4910702c444148a590e2327a03ac1e900e9096610f82588fff24f43ff88a488e727bc239494b91ee2132424c4c3109115c64d085709273258c26181e71355174e37f85d29253156434d857c905f177424e46ab8e9e1aac110808109ed0cfe2aa882e867b259c142833e86270c4c19e4917904615f2485c85513490ff61fe83f70931126e4ed849a8e33206c38c4191832212b2473c12907d90c96254832491b303ec29b48b1996a1f3a44cc2fd1161185e6b28d771b221804255831311320cf22c3c03d073e037a2b8c58712ca259c02381730c2e011c4b2882d0ae2175c4b0461792c625844af89b3044e185c493458792ca011c2c3859f105922c625e8498886726ec0a088e10bce02b449b4173886605ca453cd651aee364430084ab049e0c0444cc98f0bfe3634432cd5b0bf515762ae85d4909b204c37a482f8e9e08d2192c325065a129c3f78772900f1d5c44c471784c2135a32bc093110114364b1803304260f5e0f483d682e725a443380470e362594306895f08c6195c4b3839f136625844168173008e25944b0882d0ae2175a0b9c963044e185c15c856f02e602c41c185db0bae143404a88810226048402885650e2d185e4b184bf105a153c4a385890c2e080c34088068caf266c32b89688c2f16241438909105a08e43d486790c2e15f2416c65704cd0f5e4b1822707ad20566c1883f1b091efe49187588c4711e4380429787560a5a16ec013001e0b72138c013002a09c20bac17102ea1efa19dc62306751896432833a863b2194312424f849e0c72189c24f062518be4b7862e8fb325bc66d47cf92de336215ec2bd12e509d613a89728f6330144854791973625c23c7c9f112c9169642685a48ef727144b2476393d625923a3c8150f211c663b187d88e0f24e44b347039252258a35bc6b712c5124e249896a82fb05f441746fd82e220b2376c01f0e3112061f48480827304e44b246c78eda1e3a33fc9ed12c900b6057802c85830b044b4466d8166252a1f0c3e10f61192e3bd895e829f202c0a7461d90ae1c0230bc80b0f7917a601a853182460744022806685f70bec2984033850e00ca2c4c1e703d21ea22c3c945071115de0c0817f0425159e3e7853080670604019456197ee269228ec20300c6082a286c5670df512de5f585e2893b280446c430f8a3a0c3a244c7f50e0911be373896c880b1fd43c043db8c8e1c1a1bec4b70bb90bee5da87ce851b215c6b18d7b1aee363c6c5860108dd06f64088968835b06b44c481aa835f0a344b8414d914e25c20a0ccb312f104e62c286b11389011e4b2894512ca258409c804712d104e64b589e7103225a2067c3d3110102de1e981388133202c2dd4047819e06f44b2895f028226cc4a3896706fa0bf438d80b7008e0e0c1bf89c1120226b41f488190d1e1a340248746808f02dc4af82fb0ffa16742c3860f128e259c01e839f05fa12f44b08047103213d411c85d70ac602541a484f904c21c5439d85bd0d0a01a42b28673056e06bc1c680990f51011e05b895f05f61674307894712ce00f41cf896112120bf425e88a912022704157838d050e0a040a6822107da208405380470d3608841c7837f07da01a44a88233020624d20a6c4050d9220b4350826111ce0f6c152867903ce19fc04c814d1162202c322883e880b099c11c85d70d4e1ea404a81e7040502de17e86d5072202dc1c789c10d1e24043468819135906f64b1814192c225940678967007a0e7c17e84bd0e36183c4af84551366118405883c3028225842ac869b037a098c130858913ae099a0a0c49d0442087410f848910361b2441686a111521b8c130890113820abc1438141138625d40a38404893b0f0c4af860f128e0bf425e8967009601a424e83c305fa12f411c85d7012a13e4119867310c6) (ReplayFast.packedGroup 6 0xa1c140868d071e19e43f540998992259c09e80fd12be0dfc1bc8387071e25944b487eb0f52024c4b0859d127e026434d86a7099e0a5204cc93f0c1205fc11d896111f220642ce803d04da1ac442986850c1e13e42c38069088219cc040819910c6190c04c426d82ca156a09ec965071e0dfc07e8a23070e25a4264893f0c1220644af827304da257c04986570e3623340b2810500de04f40ca894684db22a44a3890112be024c32b8273020a01bc152802304ae09b2152c95f046619cc05481ac827b095c201813d06a903f607e828712cd03f607e828112cd09b61398093086a287a07ec387071a09b402c821301fa079c11d896512c228644b4426d92ca0e1c1c689df12c20dfc1bc8829002608e40f48a3104da25143068267088207842bf84cd084a092c2d982610f320a92518c9650c1d20a64b28961042603f430781e704760e341c3882912d1277e4ef896a84e7089c1394a23850a259a50cc60f1051282e21a893480ef048403b877284e7024c139482992d620a440c81e0936b20644ab42438486131a062c1c7005603122bcc57912d50dce035805f04090196039806504090dae67b836b06e526c647c85828c9b1bd46bd864c80f300f403c49a1878a013c406446f919a11ba4b9c44900f925764d08964926701cc032820e915f2094457402b838e00ac0df48f78b3a1ff405e41c1936a0702468c35d06651e9e01e89668b9304a42e440558682015419b46c192d6250c3bb86c114321e9a322c8f7141517be4b085ef0d32191203ac07b00e91ffe35888d10ffd1816321850284ab0954461460399de18dc31d86470c06093c302860111b7363c6bd8857112a233e2508d02915f24fc46688ae916b005c008830309860d22414c4f111f22572400c3cf07861f123f4c8cf08011bd66b784791af62802093c2610dce0d3208cc127077604622bec43b038e00ac0644485848208fa229c49d134909c61e787f5069d0556323828c810702042be406d8fea114a020c245049200dc11983d30081009e01b8213009203aa00ac01512c100964af818308b61e1c2888194802b00542248966802b09c40aa848d090a257c0c1845b002a048c09081950262200200ac48f12ca00942ce895f0de216440598015091a11f42428867004e020c3cb83cf0dea164405980830b421dac4b38669042608ec4b4837700d91bd61ae807f14420ccc33187e911b6202411d8213005e039c11089690bd6140a013c48f002a009c37a895f087a1d5a37aca33042506564af86730466056c0f2410582ca089c1074079814e20a2012c4e510ce01e44af818304e20054246847d090a123c4b284e510ce009434d822112be116c09081950ed61f0c32a8967007a0fb406e80371056058408081051169065637a8966804b009c519878713c6084c3398025104101e64b9865512be219c2d88271091e0054246847d090a24cc3eb8967007a19a403c895f08b6060c1838161104e0794040819509ed01e601b821300f601e2499c95f0306116c11785110a261e1c5048933046525ce4b287c30efa1dfc133493380fe0cca469c0510e75227e3f1860d0c1e1102414c3d301cd200607f85d48e1b19543b942a980d6288a138c15509ca2594433848f002a0aa44af870d0496060c13889688cb3073433983d309a301fc3b942718b3e257c3bb84450cb2134413885db0092227a386c7f50eee1f0237ac183089200f441086e38d0e0a5a28bc1cd0a2d199622088908a2f05640e3408381061c32222c8f90cca23ba211c1210de901b6090876b0166167c2ed87730cca1b2403686e284e3023c138415592ce1394433896514621dac0aa895f11a61f0c2ce87570b3e02cc2d088fb030600542468485091e2774224803d088a200421189b10f2e009c21882130a2e01e2400c4e512ca257c518876b02aa219c46987c3088a1674059848d090a123c4d888008a2f020428b4431839a0744414867282ab05541d5896682ab123c519895f08fa05540e681d1126601fc01383d912cd0556218895f030611f40f28a35004e05544b94a35891e28cc1ec89669053095c41445178a2e25a2519c08f04e128c621e895f002a123423e848f0f060d7401389e3806e1d5c4f18212941308bc28a4517904215f428b8822906723e43bb8832903f259434d881e8d1f259434a86ad0b6100564b38245091a005c00a89dd12ce0f64347480192c6024c1138a09100128be0eb81dd046927c64f8896a945b088434d88b89457086c37643a580fe0e9409a80dc905701b402f834e80e301c4030834e866320ac1984a2380e620ac51149c58c16257c5be8b85138928a65df87b717b61c7a513c01f0032022421a834e944b1fd4373873a944701cc035833094430d7404481210155287e26483549437259c01e80690d89285e04485d900e2045250ac99312e920a63f684d6893b0c543058b85137a2f04277849d12c10f7e12e83df10511fde12e87f69427363c2e0c6010b81282e4b589430ed613ca4c8c95f038e1d24339403583a200d427547138bd61c4a187c509061d1e5e09089908acf2f342b3460795ee1dbc29c45c18c0e1e5c3028867062507864b58441127e13ca0edcb8f1722257c0f081da822702542e08112814b032c05282049413258c0ac855a940f10d43c14a05869e0f3c39d48058dce201439d4a019aca))) (q (ReplayFast.packedGroup 6 0x8cc12b83528cef063c33b46a587d2125435246f3838206fa372c85711c5047e022811e845708ac188462b92ce00f4224839f050a04b2313ca29138d13f647484fc893f0264493443f844e21520b8c49f13ba10fa0b7c17102de099a2e3c68b053d0ef61e787fd0af5005e41b895e8023005c008896b07ca0ef221bc6f312c109ce372892c8487090c139412b92be0fcc21b812b018915861e783770f021dca29bc6270c56253c64f41f3897a243a0a6cbb51451035e25384a912e90036006895f030902b618a8536801b25844b3814d01f62bdc3fe80ad062a2b8c3bd896312ca1a6c2c281e701ae00344af87570cfe158418185c511761a4a056c14d0ef6258c18a8ae312ca1a6c3c480fb15ee16140f381e901ae1ff44b387a90cfe25142e281af0c1a183c3f1873d0e76171c33781f3129a21bc056478983ce07a413f89668ef7053418a8ae301f62bdc4b286b112b905360a6886b105d1c7625e82fd0e39034e06980ea8683136c2708974846f0a0c14482a081db16443bd40d781ae258c4b084bf0e3600344af81af02ca089c2e3894d119a264206bc965035e20bc43580fb15ee0c5457185850d621d8c4b0406792be059441d400d87d2027c248847f01da08dc0d78965105e21ac07d8af7062a2b8c4b3895f0eae00bc2c28049030200341ec87a9128a256447b86550f060d0419780cd0f121a1c06b8901053a22a4033871b03291e26011801d140d171e5e68bb517ee213a06bc341065e19cc06b81a8846f0f942b040ed81da15842e38961046e259a2e3c1af105d15860d782a0846f15844b289450d36164433f894712be21ac07d89a315ee258c2e3804902ca08dc418456195c60c5443542a18ac21a2c3c442378eae08dc23f849100660a844a287810c1a288c12486729447066c4684a2197ee271a2cdc59b12d1215642a8560905f20bc5fb89a4943f371424a8dc2926303a43c147b581321af236cc6b30e1d1b0e2cf85a1113104de119843504ae0cdc09b84d6819300ac06481c68c53208c4b089090c5119d6208888085eb286c0bf818105e90a366708ccd19aa33bc467832305760d1442b86490519020e40b80830ee519c64b286b10cfd0b7623182dc8b2b09e410940738a6a01ca0efc9690bda077c33a86710f6a1652219c6d90d8624b21dccbd917dd01ce498843280c7018c039834e86af0ee41ab893487d70fac1494a0b85ce282a50cc2450dd125b63eb85b98ab216e2481c43512060cd24a9c96d12c10fee1fb83fa825f0eec097489f919a26b223bc47712d5160e4b584bd06a9132e26584c30b0520de0ac81cd113d069640581a48f731e9c480895312cd03164b1816500561ee44e18063018900e601c81d10351164e16088370b2624040d24405928a1012508c1b50e85283e34d855293f7257c0b08463037d254e4a986a28b6f02042db48f392d612fc1aa42b785920ada351c9010f4e0ac22c7c94311661a8c3f088f30b1d166e2c989fb0b3527d63e28a0f0f8524965da830e8407080c10580630ce5015647680549197092415c4009924a1ad4465800885f30be44b54253877e094a4f7c4350661277e2a585988fdf251447b46238496164a22cc3dd08b1149e44a887b082f141c31144118a4e104420b87ee9373259c224827d0e0d26564b2860891a301fc468453b93de258a018c6e3035100a6117895f008a00a432580310a751c0e4b1815f0e0505760ae84088e5f2594397877f0efa099a498c94f13751cbe498896112d223e4397498599361a364dd868d195117765da896117aa17745e6897d934621aa49fc94d015924c64b381e703d20f6424a848f12ce257c224856e91c735ec3248a129143259c12488a10fc90ade12482b691b70dec32a87c88afb257c0b2845b07be022c0c5857c918302c405987c088ef12f423b40ad8a7e02b44b18003126208ca44fc95f038e26540e4478992c22ed43c4489984621b7c49642f990320be20b6c121125d0516263800304e5036606c814502da25d21a6c25706b20d32062c0c502b608ca22cc44904fa1162437c4bd05d61e1a414c2eb09e50be647c82f88f7f0e7426847bd808a03aa3d9c44907b215ba2a9c9610aa61eca3cdc02704261d441e9479992ce112401e812c8ecf13c423e85828ea70bf4460475192be060411380490ae9076e0ed87aa8a1f335467786370c76191c46d850e80c3018410446ab82e205bc13343fb87f606fa346c9bb08661d546534657894233fa24dc96b0936127a321c7c10f021f24059865509a104562618093044e13e408a80710465174e02887de89a30f4c26882328ba3257c22d879a8b0f01144af457f92d61dc44be456f83061d422adc5b112be08bc0278185037d0af61e188e285570af45c782750fa62da44dc8b908087259c02182aa861f0c3c4b0449d8ea61aaa1c5c38b0939114e1c584528a2f099c4b244cd8ba6258224cc7770f7d11d63bb82ef144d11ce4c2895e884b145c4af43af9282227a149c27d052506f622481bc84b30ebc12c4379913225aa1b5c3e703ce1ef21aac96b08ea126217cc96b0b062844279407585f201d2152c07f14410a464b184730ba1044e1178112809b0a4402642958ece15ba139c36b19e909b64fa81fc83b7008c00f81da827b183c133860d033621ba07ec22f0d62080a04cc099071a0e1c07e896b12ce) (q (ReplayFast.packedGroup 6 0x452254c4a9045e01444b481a10c1a061434d84ad0d0e175412582630a9613d444c4803830a12b2254c967034218344b4880d12d2061434d8263010208bc02884ad03a2073419a89ef0952129c2e28802901b25ac22087f89007285c1e683bb0a991fce1e6870d877623b2310c7f30a05175634d878304d213c42e5440f9b8a009c6e14121881e099a08ec08702420472205c4bd0cf2102a07fc0ef07a603d42ea82af01fe04c41a545d592a2040c1a545a7816602f4058426b810e24cc107862100de01ac13582eb04e109ae4b28621010e0084135876105de1da450685e30baa1f1405985db0b4e08ec12e879a84d709ac2f1879511821ebc1bb877284d702ec05e84dd01661c320d2c9611212098c13581a50b751f264e48998859b25cc4b341db859a24dc63f89671306076c18d46e58ed623ba01dc80d007504a6094896c8bbb2f5415545798be6101c682834506461b9220bcd0519fe0d0c1a2841689f32fdc4af8725035e26a42ee82aa8897009c2bc411f886a0f4c08f41bb842619e42d581bb089510364668a2485b30f3c3fa809309f10b5e4d780330cf1035e011801d135a259c48087a704920eac4c982af05ae0b6409d8103081a118406b88028e87183c0108023128a1fd433787c90f8219542cf85db09ea226436f89ad0496259c3a189010f4e20ea030c06f00c11d1e1e7837f0f8116e634d85b886a3283c4b0434b8696274c1a840e3810216b407140cf8786033a29ec75706350526007868b0291110e3b58746880f14f432b40a38806276c20340a1814602840d542b7856e259a1e2c4f108850bc6231804f078a279a11fc21305e208fa142c4490509239e67080d08f9f246c4b346af9312173431746978b0a1a5c35747bd84be13241e589188c0735bc301479191621f3c2e6c94f193516d62da89e50b991bce09187bc862b0c543c88b7d015915a6110882112021e7225dc6f312bd0aae5da82ab12c10e6e4b0855511ce15a2155c915055614fc5e689a686db208448b41118736044420141bf92be06fc260822906da19ca0d2c221034912c625884bb0595253639289bc86cb1c944d3425383a2073412943618ce627e4339836106ca1532440c037110124ee4b1868b13ad13de41584f68d6f258c34586b6926312f412f89f6921f234433943ff912a195c487422b879a08aa182c16107fe0c14109492d89ca219c05e4925879e1fd40f941c390ae0dc20adc95f038e070c0ad804508691de63fa87790f81243e42b887b06e123a64b2859d099d238e5ea89aa91bf209c1b548db80b62742313c94511bd03ee07d879116fa236230cc6190c4d220e2e385df0c360ee44414083810625823cdc79b12bd1f3e65b87ce8fb332dc3ec462f996e18ba438ccb50fb114de43885368f8f21c465047b18f8e14da305cbed0f610aae5f689a480170aac005427584ea2f0a2efc2751789171e13a800a859b0b342ef4549859a2f0218ac3150a9115f618a860a81f703ec2a44433886608c2095c12b12c50316062895e87170e2c4924091812215f20aec5c712d502964b180a502b9232643388da861f0e2c187422d879a08b23c4c27b0f1103b60768964895f0b9c25746458c8a25aa427c9b112d51fe6464896a8f6b18244b245698ad615a23bdc77b12bd002649d80088cef05e433b46258ff219bc3e544c597ee0c543058275138a1ed431289c7098a213a46fc99510d52376272896e8e3f19cc26044c596fa257c57b876f09891c0e5fb8b7d0556258c5e58703134618944e2871e9187230c4b2894110d523264a089b490d72df415581af0f6a2fdc31289c710d625f442748c38c122592449c3c313b11bb603286ec8c4f186c3134883938e1892313c6270c491c7e38f89c690d72f143db431d863a2df4155431d80162ed45e1861b17ee0c7242ac0fb0c15213e5e28bc1083d1f6e1ee856e8773258c5e5853f07711ed60058bc50c351c7e5e28bd90e3d0c3657b876f06191d46358895c8e072f2c4b1800b0c3e186c29f8bb7178500ee01d82328acf125429d867887630a1c1d843118a120c4225ccc931936014a1d8c39d050200f4128419192be134432c822711d601140c840e38762038a213c4270bb50c464bc8566845b08b425c84e106211b860408916888b08941168930804f167c2d0894312c2009c4b484450c1a202229ec5f30a7912be1ce87b4804f12bc4908963004e2484381895e804f01d430685db0002009c109895f0cd2259a257c92112c6009c30685db00021a2c4af866912cd009e306892112c6167446f88dd143a02cc42781e703d2176c000868b12be12bc4c68227004e0f3c1bb88cd02421b8447887db0e8624044b38751005e20ea427c9210de2257a41dc4fb055d20de17e8928905f23244af41c192be118c0b2858b044e013c0e0480385d6281a3d0cce105751bd623c8d6f1af61bd443388648caf33342f9865683c7258441181e28bcf1c644cd458194221cea2b4c5570cbe1e842c0448792c61ac42b44053900626ea01dc03b00a6121a038c08900e222020b8c171002a0f742524141937605044a785e68f130e7c44143b38766087c449458b92be013c231806684b7096c461444391f2126a1b8cd5b1ac61c04433858a86db0dc41b6854c850b0a1427284428ef7060c011801f0036116c0ca4757961a2c2c094473d886a) (ReplayFast.packedGroup 6 0x18244808967007a16741d580990d221f6c351812d02ce09140af822f05d612f44b3803d128a0eac0c2868514361b14128838500c6003c4b181630d6d091e1238183044e10ea123cd97199a189c571857d0c1206bc2ef8b7d16d202b439289a9083e2fdc4e387b108f618c4685863b1ade0a446858bf702ca182412c81af15c62df45b480ad0e4a26a42be85df007a16744a28d6f199a171c29f86b1030a19c43428993075e208401c8dc50936074c4ce828f094e0b7c43f8223048d0a46287853319da340c44a8857052235bc1d78dc511e60fbc1ed4291830a13040e883af133a0a421a3c901094233844b387250b3a25146b78ccd0c4e31fc4b18bcb0a7e1ac40c28bd50d0a26ac1a3803908f626743188bb5134e12dc2998ced1a060c8c4478d9702ce342c44a885707b637141d743c9897a2004028894508ca0f240b2822709750f264a280a3097a200423282eb15c615f430481af0bbe2df45b480ad0e4a26a420f85c70c3614bc4b389630a7e06142e983c9128a119425984770fc6110430643c99b2e22a43918ca90792028c4b389450b3a1ac434283ab10de02c402584d08793342c1d783fe852337141ed424788c212ea0afc4bd0a76057a0b3c9450b3a0614480803d0d621a140d482eb014e00e421a8297097a20043f982470e3611844d988ed01ae059a123c4bd06aa25142ce82eb078a1a3c30684410eb2150c123822d11d9059e1d2867282771afc13340a380a20d4c304894508ae240405180850fc61de43ba82668147259c01e859d128a0eac4b186b10ae6126442983c9000a092437f82af07aa0a44081813b06aa059c05187f30e3618343a14457928a014422b859d128a27a4297896700a212642c187f3109d115e4b184bf02ca20042328227097502164b380510c12059425f890104b222b4459803d0b3a251417983c508ae0bcc0b2890112ce00f42ce894507560f941f380990daa1a4409682f5042608840428673030a20c222bc355094a1ddc3ac8689094e115c12382270976118422a8185142918b60c2882089670f7414243c98ae61ac4304803d07ba11241aa8853127a0f521a9c967075601441a9846312ce0eac02889450b3a0f2448088b70f721e9c124885312c612fc259822f030a1304339807f00c21a1406e43c9907616e21a9c4bd04be25142ce83c9120222dc3dc87a704920d4c1ab89628793259c3168945097a200439c435385d61ac40c28685014e00e40d4843504660d4c14b83a5079223b21abc2eb04be118c25983570452061426088ed0dc51ce639c88a890a716744a286b1030a1a140d4867300fe22e22dcc9450fc61de42dc484f8f821834337483b92ce18b439c89ad07d220641bc462d87ba0a4a146c2c5051916d62fc887d0be115ae4b1856b0cbe16d229ccbcb134e2df429c45478cde151a1ffc739192601443928ae316fa02b42508ce1199a37145da837d13560cec316847b0c620ffc4d3806717950ffe39c8c930942338466684b7114a22c46768d030a4e1e841ff8c8917ee24da003c6950d5a196c00347798b3e1de2406c8f91286214a400c3e910320d523b2c94110321d920e1c3230385063638c818c850b060c14247f3807a1ac436a83e7030a1a141d389fd0cf11e46028871b0975072e28e81ca8f171644021869b0cfd1da63d086530a4d1bbe33784048d7b1644021869b0cfd1a4e49b80728cfb010c2c8869b0cfd192e4b5882512821834355857e8a8f151c118461386fa0aaa129c4c304a6130217cc94105f1143e5e6850e84df09bc49b43ff8e461ce41ff460b888223e442645dd928620ca29ec2030a7e26aa101c9a90a790476058811c82bf258c109857702be080c0e441eb92c607ac10b867c817319cc05c89a08b870a0434945b98eea099a1ffcca907fd04a65da8bbf1216321c64d869b025226ec3a788ff0ddd16ce6cb8ccd19aa33a467f887b08f20dc22a9c095127514f65e68bd504de182a24cc8f9093114ce64382ac831b14bc0c6450f93521772259c16508c612ea1ffcc9313990cde4c385f8819b0744343833713de09240668672875b356c46c8c93199a2ed41be82ab190e0ab4319863b0a7a269c4c28cd519de233c1ff43a9895a07440f943a392821dac3c542ad8f8e1e42151c96b0ee22272137cbb5134d068e666850e832f0f3c1e1878082531a6c5da8553177e1c2c4858a02818f12f401240c3886212b2021c04305de030c17380ba8087259c0618043018e170c1cf87d70b2225143e240c780a208bc06380438186010c2e185bd05460ea2021c59101861f5c0d1822f00a20eb41d1838f01d604a40cb82ad0a6609bc0218612874725141d180c2875b030c3eb8591128a200402883ad0d7a0e440d081130c1a066c151812112d21f2c27a86c90e5216ca1d6c0c3128a0e8a1d4c9450fae16443e5876904cd04a62c8869b0251068e0d881a30b710e8e3eb85910f862522069c64b07b1030e06182eb05de1fe44b440c38186034c1cc896681a72514061896707520e8c3f983ad0b2227d43e283cf039a074425988aa818f031c06947f380a208bc4a384ac8bab25ac25e83dd0945152e4b58813109d12a64c9821f01d103364b184c306e5030e4b3822f00a212a406180cd0b8a03aa254c5d5039a0744254854a8bab08bc02881850959152e19a821b054904560e681d10fe6))))) (q (q (q (ReplayFast.packedGroup 6 0x18340c286fd0462175c363809512c6130c12982c30c29037e06f84c3013220040b188cd0c1205f20b1c0510d22130c4008967007a0bcc1d5800f0146068c39a83290d4606140b140df92c616744a286b10d0a00f43f782f3075612f43f984a5065a02c406f41a38cf21b543f5408584fe278a007c1a3010a06d4001800f00a22334113823d0bba09ca11ec2eb0986024c2d284350aea06120d1c08503662e440d88b0d036a05ec0078ccd12ce189c63f8ae30afa258c5e5853f047a365c306860916d20c542ef83b904ee26a45ea89ab0f6211ec295852d16fa199457b85e11b8a12dc5da8bf7190e14cc43e869319ae195c67788cf068a18dc28381a319c212842f8834308f20dc20d1c1a30911070e66a865719de233c1a2887b0c6e070a13bcae316fa02b211ec08512c6003c306852b0cca0bac23b417d92ce06f40c282b1056604b4125817c84770b3c4f9417d82fa260411a823d0ce6078a114c183087210bc3cc871e810b003c028808504e61bc4306816f0cc90216666862718fe02145fb8ae30afa1c9418689bd0bbe2ed451489c70f6211ec5df876f15ee25140078963179614e4485853f0c1a24dc64385330a6a050466a8cef119e18dc11d8967001e18344a283ab00a217743fa81a30e0a05bc0c2866f118205b41758963125600f41e283fd093a15ac11a8565000a08a211dcce10f4212841a28d5b0c12141c42b8b690476365c0b7887d0cca17c46e283430e0109ce113816511e60fdc25d423b85d6183423b8665034108a64f981948347251440883ab068e1ce409f816f0f721de4125827304cd04fe1798788810b003c4088967075601440d1823b097e04fc11d800f0346251440881a10c1a19bc44f80850fc504fe17583c506ae227c3048185052202641d788f309260ff41f883f907f611a42e9822903a21a1c4768903126a2414193813f04ed0a4648088cd1022259c01e86a3025a0acc125898102fa08d411e867303c508ee4b3800f034616744a28811007a0eac4b184870d6218240c286a90d0a0bac1e28593049622f444f88cd13d21ffc48088b30f72211c05380390a02235419a41a380a20f740c1852f0346089c21d41a392c618343328582801f33344b3862718fe068c5fb8ae30afa0c3457b894d0bbe2ed451489c70f6211ec5df800f03662e440d88b0d02f205dc38581b5000605ec6b78051128a356c11d89450346259c0078051055612fc0b2822700ea20043c8828f05220f9433c8577005a1de43fa82670dbe1602155c1a31ab6251466689670c4e31fc5fb8ae30afa0c3457b894d0bbe2ed451489c70f6211ec5df803d001e06cc5c881b1161a05e40bb870b1ade0eac4b18bcb121614e429f8499190e14cc49b8dc50a6a050466a8cef119e18dc29582ab0fea25144b38bb51ade333463f8ae3068e365c304860d16d219bc43e88c10af205b440a42ab9926260c32b82ab07ba160a155cd970af2149c40a8d0b054a02c4375423b99c221bc25e82eb094224fc318852b16fa181c1be82ab190e14cc6768d0306460d4c51982eb0756116c22484b30fb61dec1ec8477124a134411d888c86a7365c3048b6906a6059411380930f22200c34385a486a72df42508ce117ee259c5da8ccd18fe2b8c5e585390d261e841a288571af6194443e85f10686229c2fc83171a161e24649434787ba0a4a0d1c52d001f356c0078967075601444a2834715c615f4007830d15ee25342ef8967176a28a45fb89c7177e31fc02881a3097e0594113807510021e44147829107ba0f941f386790aee00dc016816d0c1a0d4a0d1cccd0c4e1ec423d8bf7176a1c943b78ae312c6242c29c853f0932321c29989370a6a05040d180330b0628cc33c41a39a160bac4b184991b8a356c01e8d6f078a160c1ee83e507ce365c0d1899d0f3e28cc4f181d113e615dc304829d03c50d1e43782eb068e089c4018115121d0d1e4b386f10a7e33343138c7f15c615f41868af7129a177c5da8a2917ee271c3d8847b19c212843188a33177e1c943b78d6f1796242c29c8c870a6624dc67685350282194c3d08323068a215c6bd8651068e0f741f286791b2e18242bb803316d200b46858c9302cd0d1e66689670c4e31fc571857d061a2bdc4a685df176a28a45fb89c70f6211ec67084a10c622efc4858c870de214fc3b787250a7224dc29a81410a6633b432983230f420d1442b8d6f1af619445e583ab007a0bac1e2849d146612f44378355094a01c4685887b1ac635dc6c8831919260d1c6b7818308921ecc1f087ab130617c42fc85fb1b1a147c2558313131e18444ce879f03a217bc0f143479b2e18245b4816686330bac25e869f04be0b7418c857080e312f405883c3124e01c414087a90aee058435c8157101608cc1e98082852312fc400816512ce00f41d58355101a14741a38165097e118c13c825505210d1e1a3860d030a0d4e3a185e4868f116c4508922852315dc0e5428f80ea089c0b284bf014600cc08e86090cf2061425680d70ce5091e5718b7d015a269c0b3c4a119c2333463f8ae3130a1e8443d88a70bf217c43b7887c82c7059425f8051115211943c88749038a08bc11486730d0a0e9447640a388b612ca007c35316fa14bc6498d5b12ce31fc571857d00a218245b481af0e4a02b42ef89a9083e028c67082eb09420f244808347048e) (q (ReplayFast.packedGroup 6 0x11e46bd8651038a3714432870919c21de438c826682e3342c007853f15c615f4186894d0bbe0534510862702361824006853718fe321c3e386af16d223840bd89451b2e080440e8819103637144cd8bb502e10806007811b036206cc0038ae30afa0c344a685df029a28843138609001a14dc63f8c870f8e1abc5b488e102f604ec6e28d971a1614fc4a28bb502e21de438c826683f3251434e88b310ed05c63b78ae315ee26dc5be872517ee05c20e2c1b10366001c0da89090ed61d64126854f0bae19040d2417199c21dbc57b8ae3126e1a4c29a87d919da18dc329852711ce0c6c4c18bcb131a324a09dc9450ed603fc3e682728237046c4938c7f0c12003c01e811b073e242424e84e304f6324c0198af715c615f4186894d05020a846438c9b0a7e177c0a68a21114a1c944a280a316fa181c5da85891796269c5fb89850fb209dc49b898319ae33bc68186270f621abc3198d970ede2da409d85f7103233fc6e28345082e141c28d817119c104ee007803d02360e7c484849d09c6189c29f8ae30afa2bdc186894d0bbe053451087b104f6324c01982810542229464386af19361c944a280a316fa181c5da85891796269c5fb89850fb218cc13b89371306335c6778d030ede2da42fb8cff068a141c6cb817119c204ec28d8a1f082d04ee1bf80b10f2e12f44a280a316d22fdc13d8c93007a09dc1c38b7d12120e7c24e84e3176a365c3b78af70a7e1c94571805119c210c428d84171b8a1dac09d871b0e5a061409e81c5047205843d4419f9b8a35bc66b8cef1a06239c1a2850707b6356c42b41718162028c6cb8909073e35bc24c839b1b8a1e7c1ed8d5b10ad04ee48489ad030a2404410882311ae04ec266411b98fe003c08d83dd02e1046e0cf811b08921f6a08dc627001e14fc571857d061a25342ef814d14421ec4685803d121225146cb811b0c1208046e28b69001a2f2c5da8c870f8e1abc0fc87790e32099a0fccce10ede2bdc3928ae316fa148429a81410fb233b431b86530a4e239c5fb831a833f18240078171112e0d1c01e8909128a07e43b087f50ef20e2438c87c91182067c4cd849d073613d42f5823503ee1b6a0fccb6915ee2b8c2be830d129a003c0b88237190e0d1c6498c9b0a7e177c0a68a210f8e19a41418bf70e4a1a2c3b78bb50a7226143ec86270f621abc49b803d04ee260c66b8cef0c6e194c68588950a0e2f2c4a28d6f19c2239c44d887b16fa0a440078183085612f44848945092e1dac3ac891d0f9a223c0d0860d046221dc2aa874f046a1b4435f81f90b36176c38988790d1e1982148c4790e12371432642779212329c038829b093908c601e82210d0220841d5874709ee10c20b8c03d121225143048201179605c43bc871904cd05c608d8dc50a7e342c6cb894516fa05c2100c94500a207ec10089d9077a252405e8377034218342cf85db0d02127427a86bf132d05c63138ae30afa2bdc186894d0bbe053451087b1001a321c3e386af16d233843b78725176a148429a81410fb233b431b86530a4e239c5fb831a823724244a2876b10321d6448e87cd0d9603fc45982730e1e1a540d085030b9615543a787130d7e08d207fc819128a22a4396873309a604f206fc2210aa901c63d5801f194e244414e85570cbe0692008c5f50e99003e06f852d00e2037c007801104ee259c35081708023259c038800f0522037c038800f0c1a252c4088609128a259c01e890900a214ac46686a1113e1b2c0cd81bd0462176c45981850a9e22142eb836d012a07340088967073e0f0c058857b01fe046a008c0bd0f860f3c1de865500220a5407f83e711010a561bc87cd017a1fec38781a485231a840b8427792ce112401e860d036206cc0038811128a14ac46686a1033608c42ed854f0bae23743e687c3017a06943ea87290ff618f4320846c80e31bc400782770e3201c213bc27704cd09364a287cd107a24741398913027a098439484d709ba09341854277801e221403842738a8620f2135ca2f09d905c64b1894500a2276424f817084a71d84416423d8e4a2ed4188408d849620442ce803d128a24243b685d7011a16f435486850b25058e363826682bf259c05189450c1201444b180990d220bf41cf84bd007a0614133813d00021b24130872d135a2404096815f045e1a9c3428569014e058c50d41a392ce1fbc1cf852f0b3a00f44a286c70d62061430484f50d0a099c09e86d704c21cb437f89ad120206a405381630e2206920b1c38f070a216415940df81be003c0d1800f0e32058c4eb80950bae099a0d1c07105d61bc425e894b0b06126c1fc835e82e30f3c05e85db0c1901c651984a105d6259c3138c7f17ee2b8c2be830d15ee25342ef8bb51452271c3d88bbf007a1c943b783ab128a003c48480511ade21bc37884bd0a7e12746ad8085192601c468581a3097a0bac484847707ba05c43d98321065a0c1c4288a2d101605d446b85168347365c3048b7d16d2068c113816504d619cc40141a399c22fdc5e58539121624dc643853502821f1c31787d90c6233b43298323112a215c6bd8651063603440aa887b1b06361430b841d0f561c22038c0330cf201c2042ca3305d60b7413c808482c71c64442826681bf003c3f7859d12ce0eac4a2890900a200f406f8719052a099a06fc0df0fde14bc02887311292) (ReplayFast.packedGroup 6 0x1a1446d811d1081027600780070a5e18340c2809d0229039e1d8869105d2084a04ec2f30b3a0eac01e89450b7e171408980b10d0a19bc073839511b6199c07c80f709ea0e4c3d4809d012e1e442d189ac822b06143068945000e167429787e30cde044e02885c50d0a00fa083c9010b46029c04b814f03da05440f7403f807a21bc45c807f0ce612b4083866a800f001c1d58945001e2b8c2be805115ee0c344a68bb50bbe28a4510803f07d2206440d8113007e226c08a8007128a00fc40c800f00a218240bd411392c607a40f38165044e1ecc6cb818502260724019850d016216240b88658822b2b8c2be830d15ee25340038bb5128a365c01f881b10320fa400785df14522884089cd0b16fa37145da876f0c4e33343928ae30c12099c5b4800d04721de429b8ce108f612f417584a1094618c45fb83190622322415684b919da1da201fc007001e014408a803f022618240198007001e01440c288c500022fdc3458bcb001a3334571857d061a2bdc4a685df176a28a45108b7d16d21c943b7831119120ab4313853708f604fc25c8cd519de18dc4678c93193602c40b6853f128a31fc09b8407068a141c08d849902f5046e5be813f1926028c6cb80b105e62ed43b78af7075633346b7872515c6338443784a1057a046c2f8865909060d0c25683b308f235ec3288617062e329c1718299088904564b181e903ce05941138791100604541478962822b03341ee87b2819b258c0b282270f22251402881c1034218340e881cd124a258c0b283ab019a02cc32c874310dd03360e68963044e0bac3e0866f022a0332089c945007e1824003800f00a20614089849902f704fc649800d15ee2df45da8b690e4a2b8c3b78bf70622322464d8ccd0afa0c344a685df1452288415686270a6e11ec29f8c7f023505c6122823e826f2df4188831b13062f2c3e781fb0ae9046e6e28b7d027e324c0518d97176a1dbc57b8d6f0e4a2b8c44984a1179618cc6ad852102822fdc66a887d19de17cc2bc84171b06361439384290a45044e0588033075600f443782bd0cb20a04256822f0d0a1cdc128403f8342342c0078ae30afa0c3457b894d000e2ed43b78ccd0e4a31fc08980b302da046c1a3866908920f74649856f17ee08dc1418c870d16326c29c868d19aa003c571857d061a2bdc4a685df000e2ed45148a21199a0f74224856f046e14cc31387b108f633bc31b88cf112a141c33482830d162f2c5fb8347192600fa08dc00f0c120034571857d061a2bdc4a685df000e2ed45148a21190e33342998b691b2e02cc0b686270f6211ec1d58051097a0bac25086330ede1c945718bb516fa1424059853f199a251430681850d022fdc49b85350282335467788cf112a141c08d84990d8637146ad86031b0a2054421884503ad046e3b78ccd1ade2b8c67087870f42196443d84ad08f207ec6bd8bcb0ca216d430b41138a7e001c5da8ae30afa0c3457b894d0ede3334392800f02260d1c334844907ba324c2b782370506321c3458c9b0a722fdc3468cd515c615f41868af7129a177c5da8a291442333411b85330c4e1ec423d8cef0c6e233c68588950a0e19a41418bf70d162f2c3b789451ade18243068b691ab621f442b84071af621ec328811b0c1a128417584bd0ef619a414183dd0306112468583ab199a251467085f10bf21bd46e28483088208c446881370f8200a433f4113801e001c571857d061a2bdc4a685df176a28a45108ccd128a182400685330c4e1ec423d84a10c66321c30681130fea2182089c9450c122da45be8d971a161dbc3928ae319c233b46818bf70d1e0c4429a81410f42149c6e288f908821d640898518823b025c3d9403f894214fc3b78ccd1ade1c94571860916fa1dec5b48d5b0f9e21f442b8523080e35ec1a185f90ca2358c2fd85fd10ca36346c88dc50a3e12642558ce1062600fc4c7411b8fea2182089c2ff0e66150c454400792ce003c0038963022607a402887ef01321a4433c82e90d15044e4b181e703d201444b1822702ca200c0e681d101d600cc08e83090132143433c8485046503ae4a28227100607344ec83cf017a169c2cf80eb07a6094c437402d830200b2003c007022614bc36384f48227001c40d881d0bb60fa40b88945001e014408d80b10a56182427a82fd124e12f41e182390bae221414087a90f2e15dc089809708621a14431400782e205ec0b88927001e05c40518609001a31fc643827b1926326c29f8ae30afa1c945be8b85137a177c0a68a210f8e2da43b78af7176a16245e5852109721f6431385370d5e046c470898319ae33bc31b838706fe06c40d98007036a05dc0588d970f2e20540c684bd128a1b2c0fc89090ed612643ac891d1226119c18584d50b5e1e4c3d6859f10a205d4133418d831a1c644428266831b14844c184a1033d05ee29680a305fa12f40d1860d031905c63f7800f0a7e2b8c2be8af7061a25342ef814d1442189c08d8609001a14dc63f8c870f8e1abc5b48b7d11c21dbc01e872500a205c41a38183192611cc64d8bb5179626ec29087d917ee260c66b8cef0c6e226c028818308e62f2c1a38c93176a342c3048b6916fa238429f87250bee341444a850700a2060c2398bcb068e324c3bd83dd08922ed4685860916d22df447081790a7e25146b78725097a225c1b38cff10f6))) (q (ReplayFast.packedGroup 6 0x259a042c0ef094233846668af716d203ec18f872510aa177c3b78ae30a92107c02889d917962f5429e85c70c360cec072894112d220644ab848d091623e43908423086212b421f853708f618c46ad848f0de214fc5fb8077055a33b468183231ade342c44a88571af619444b3805113b22f2c378853f0e4a2da46b78af71b2e02145da8c93048d02de0b085ab02ae02dc41340ef81ca25044b4881912ae123424588f90e4201442118431020e01442568819128206644ab848f0de2244c48e848d11f20dec0fc89670d9600f4089859f0d0204f4366872d01de22a43b984510dc1041e072894112d220644ab848d091623e43908431091e1bc408e859f118a04f4364826109ae259c01e80ff08a2041a08ec81912821a3c09d411b8472153c10988270d75044e347897a820f06b40f1883f05810396055869b008611c2069cbe30cee2f82066c02300421f3a05ec17702f21c2a057c189031e1c2a00dc01900361f3a055c969013d028e63f8532813f001c04f40a1800e027e4b587f90efa1dfc133409797962f544b1853f096e2ed44d3408d85f225aa02dc00700b501de1378c8880c725ac40c864480b725ac3fc877d0efe099a009c82b00c602aa007c6830d021f2a003c097000e004c00781e900b601341f5896680b7016c04b80070026003c028896705260eac248847f11a208a202ec54d11da19cc03f83750665016e04b80130fde2632003c097001e004c0f381e912ce09fc00388110756016c026868b048a1a8c44f405b812e0174009805b00a216e44b3835680bb003c009800700b6259c04b81e703d209fc046405b812e004c4c640599aca37141d040138026259a020c59d0ce1004e4b180130d6200f404b800f128a18242ce81850d0a010422482931082029c04f814f02a607c41d588db03d90106007896300262514358859d0d0a00f400383ab11b625144b186b10b3a1a140c28609007a2044083889e8027025c009827b124d004e6858ae30afa003c4b18725061a26f408e8097005a1dbc57b803d000e2334304813f037a0eac5da80a303060fac149845f0026017402d805900ee11fc198832f0262010432c80a103c9028e3138609001a14dc666847b16d215044b1860d0a7e2f2c5718d9702de31fc3328b7d190e14cc6ad8dc50a4214d45fb89bb10fa070a04bc967001e025c00388cd00a200f40de80a301321a44345824512fd028e4a280a30a5e1f8c057866f0c1902be051859d128a061408940a3812e014444983ab001e025c0f381e9014619a41ec868b048a1ba2051c097044e00f44a28007119a01440b7860d030a15d405187f5091219bc3a1864305ca27ca051c0a3001e025c5fb8ae3176a001c3b78af71a1602bc1138051019a200a057c60916d226dc63f8c93001a321c4c28ccd0afa09d418a8a29138e14cc30c853708f63354677863702f5028e4b38007012e028c3f780990119028e003809700a2224c051408d8fde14b446681bd0d42099c04689c081471a844a2805113b20f3c05e88c4812f259c0a88097073a001c304894512c620440078051007a02bc2ce86b1030a1a1405188db020e227a057c0b102da1dbc57b8609119a2ed41ce8ccd001a2b8c2be89630a7e2da418a811d0b8e2f2c30f85df029a0cec29b847b128a183464987250146365c0b78c7f0cca06145be8c870a6637142908bf71936014c0848cd50cae33bc4678637068a141c05787f50dce24ac2c0811b1ab6215c38083430a461f3c48881cd0df208bc25640af9b8a333467084a10be2356c1a1861c812f259c0038609128a05444b188cd102200f40de80970b3a14b43588487030a0bac34281a9034e0754343880b0b520a5c11a84f10dba07dc38a4097801e001c3048bb502a233340068ae30afa258c29f8b69062a04742e38bcb0c3e177c0a6833b0a6e11ec3928051063e269c07280af17ee24dc64482ad097233546778637128a02cc02d88cd037a342c3068679026e016c3ed87b301a6025c0c3866c826f05bc0bd866f054d03960a8816d001e00f40038609119a0eac6858ccd001a2b8c2be89630a7e2da418a811d0b8e2f2c30f85df029a0cec29b847b128a1c9402880e50fea1b9c4958833091216046e28c7f0236058c0c1845b0ad615943f289f30ef605c2072c15102da1c945e5800f007a001c30488cd037a2ed45b4831f134e1dbc57b83ab199a0034571857d12c614fc18a811d0b8e187c2ef814d067614dc23d805119c221bc25086590c622fdc49b8c8909720ab46768137030619a422d87dd0356025c072819482f7233c44a87a110f611e428389450c1a365c0b786651b8a1c020b8c24909a1058e57b860916d20c545da8bbf1a16365c5be8bf707590396109805901c904de3048b69128a183429f8c930e4a365c0b78c7f0cca061409b8dc510d905464b1813f000e259c4b18051119a06f401e86a10c1224241338163030a153c2eb888506da025405881cd0e3904fe003860d119a20444a281f912ce1a840de803d0bb602f439487f10ff604f42a785d7034a190431e865b08d904762ef814d1441046e12184c7024617b432e8773102e16da08ac44f04b10426571876f10f903e625681d1039a21bc1d4810909a1001e0038966813b148c20b4007875600f44a2800f000e16743048185013a11241ee856f05060a2434589630d62) (q (ReplayFast.packedGroup 6 0x1e6c000825d05d222d44628746811f25a43fc802f0126250447d88190dca13240b2808f05ce224c1e188370fee0124366868b020a032c05481bb047206da047c94111f625a440c86e5123a00bc32789130ff213242eb81f90d961f344bb81130d2a02cc13381b70002098404782eb06b22142047c093044e023c1f3849505da1e6a047c96912ce00f44a088190dca13240b2882f080222a4480860501d606e4411402f8c1200bc0478941030a25a447c881901c22394231804f0796247c3c38673103d023e4b1808f12d21834332860e811f25044b4881911f22394017808f05ce1d6c343825f077e0d2423180c3021a056c0c240c3805e250440c88f911ca0b9c02680c30ff21dfc3be82668187097c4d780b1009e0efc23182dd045a19e4205828b0fd2051c3f682c70de60b4c16a822506820e5a047c94112d2206447c88e51ab62da43e98ae3062a177c1dc8bf7138e220c017825f1ade1c945e589631b2e338468583af15ee2df402783cb0ede25c42298c890a6e1f1c35780c3199a128448682ad0c6202240478ced0c76340c44a88571af6194407282dd005a259a072cdc30b82363c4b3841b007a08ea016c02d0b2903861778828818700bc1e5894110321b2c47c88e504be118c4b1895b03f21b943b5896705ba27dc48e87cd005a1c3c233867906061ab422e40c195c60c5405689a91216258c29f8bcb15ee1dbc03b8971097102160b7860d088100be4b1802f12d201e6306816f0c1500be017881912d100be4b4896300f200ba03dc8f903c101e647c80538c1e18344a085910b1e110443486cb0eb2244c23387d10f2500be017881912d100be4b3818512c600bc4b4800f8c1e18344a088f911ca0ebc17380050b3a1ff447481e108821a24365800f0d3a1d64233820d0e8202c40b683c304c21b3429482d70216030a017c02f12cd00fe6448c9b00a500be4b4802f12c60614304839f01620b9c4a088f9103223943c3865900660f0c3cb80790442087410f803f103223e44a080030de6048c11787730c1a16c404088090bb61afc0ec403f85ce1e1c1e18195006a118422a846503fa272c480825d011e06b40a58212805f25a42508ae30afa0c3457b894d0bbe0ee45fb89c71a16230c3b78d6f1926258c29f8bcb1282365c670860916d22df4392831f0bc2114c4b88077176a14dc45284b90d5e326c31887d919da340c44a8507005e12846708ae30afa0c3457b894d0bbe0ee45fb89c711861dbc5be86090e4a2da42298537192622944b1853f17960c7c03b86af0c6225c425c8c9b0fb233b46818d0b112a141c5da88f9075600f424e894110321b2c6b78d970ed607e437287cd08ce1a54347855501661c2c0b682c5102a356c0aa402f857621ec23c8d7b0ca2059a002c941005e0014021869b0b0a16c201ac2e7078622aa002c035115e259c307860d006a20944b488f903c200fc01780c1006a25a404f8085030a0014028807a818300bc4a0803f0c1e183401a877101c2099c2218968807f02140c2803f12d2027c01a88f90c1e183441281e105ce209423e80311202227a018c03d006100fe30689410c1e00d4151808512d2027c26d84e1005e001441288fb05fa132c0c2803d073e00fc04c81a903a6264c3628a1b01160d8c1c0834e807f23340de40059282258c49086b1090e14b43678005007e0884474403f874624840c2882512821d4c01e839f12d223e404f86a90ece234433988630352202c4aa40358c12259c01a803f0442021430781850c1a25a440c88f9013e00bc02880c100f60782060c94111d2258a05bc39f048a094203dc165043e0874110839d05ce11f427088d1016e115407483330a16020403d80c111be27fa05bc4c1037e0a5a01fc967005e014430781850c1a25a440c894111f2110401f40ab8c1e18340f0403f807e13ca01ac60f0c1a25044b48819013e0214017857f0ee2123c055803501c216740af403592ce183c306808512d2027c40c80ab0ee2258c017852d128215fc24781650916061447c88e500a200d44518563012a081c11c82fd01ce0d341b5880b086e13f405b8216806b061401a826681c3165c45185bd0d0902de4808038815725a404f860f1282183440c857f09161dc447c818511ca00bc2b6826712ce00d429682210d7e0cfa01ac9690d92206401e8593015600e44808034815714b43c6871702e90216042877d0efe099a042c02f12821f8a03cc819128223ac0ca846512ce240403c402f805e1df43bf8266805f00bc021869b08e100be01780ab12d220944a089571122123c378402f8c1200bc021869b08e100be0c28af710aa2da407d85df0ede2b8c2a4841f0b8e186c18f872512d203944a0881912ae123c37880ef010a0f0c1e58b7d09de14f419d83cf06ee1f046858c9307760f3429f848b11f21c846ad8d6f00a2365c6708681118a2fdc00086bf122a14dc017881911f203fc44589010f4e1d3c2aa81c5046900be66684a110de28cc32c847b014618c405b84ad0426089c11280f5005e2f2c2b080e1047a01dc040821f176a1d3c25c8551056a1c2c14640ef903225040cc80b101661a3c46087c303fe150c39988a8810b25044b4881912ae03942478a3310de123424588f90e4201442118431095a08bc042839d01de088434280b7071a231400089e281df23ac119815701ce) (ReplayFast.packedGroup 6 0x37146cb80ed045e356c37983230836191c2e08d8f1af6215c1a282bb007e24dc5da89a6805f065402384650496206c18080950241008e4a2896712d2000c0028b690fa62b8c18a85df0772258c29f8bcb0e4a2df405689a917aa26ac2e3861f0676025c29b84a11b8a365c6708023199a028c23d8ced0c6212846818ccd16d22b8c0568725176a269c1ce8d6f19263384058876f02da2fdc49b803f057633541a28ce90a0e105c2f88d5b10ae35ec32885c11b1e1c9c20d802f00962bdc110804080472fdc307860d0336000c4b180051212356c6498b690fa62b8c18a85df077214fc5e5872516fa02b44d48bd51356025c45285c70c3e0cec29b803d073a12840c28d6f1b8a25ac6cb8ce101621dbc0b6886f00ee19645da849d19361abc4d38631126e00fc3ec8ced1a060c8c02986470b82363c6bd8857068a03440178af700821b1c25a822109ea1e14011879c80a7106c40a80df009500be64981da800b365c0018725000a183c30689450b2202fc5b487d3035e177c1dc8d0b12c614fc5e58dc50c4e04e40d78b7d0e4a2da46cb8af711b226a45ea89ab17ee333425087251926338448a8537014611ec67686311a06149c15d803f126e2ed44d340279a1612844a28c7f003b18ec6498ccd1ade33840518c8719da326c6818527112a0aec42b89bb001f35ec00d80bd0ca2267450940059b8a259c5b487d3035e177c1dc8bcb12c614fc2e3861f16fa2b8c05689a917aa26ac19d89451a1600141d5803d15c612845be8d5b12d225146858d6f12c614fc5e58c9319c21fbc4848af70ede17845da849d096e148429b88a5191200fc3578c9b0fb218c4676863b0ca621b444a88571af619442e08d8f1b06361420e87ab17ee0b12002cbf716d2333457180ad0942324c67089150a6e028c23d8ced0c62340c29382bb007e24dc5da89a68007000c3de802e8007003c45781851282003c412896911f2038401784c9119a001400e896900f2000c00788cd12d2259c0de89410d56183441288f901c200f401784c9000a192c3b880270886099c2a786fb06da025434380688007003c41289410d56183447a88f9005e001400181e0803b022c1ae8068800725a447c8941099220940708053119a259c0de83ab007a009c0018159039a06b441080a902961a9c267809904161a8c24783c3048a02d2001c967037a0eac01e800303a219cc12482af05b6040c00e842c8007259c0de83ab12d223e4070803d06da020419a8003013205f2029c8cd12ce06f401e8929044e024c0ac81cd00a606b40f180a90aca0814107807d0b12163203cc941001e1aac30688f5104a259c1d588f901c200bc26483af010a01e40f0844b044e024c49c80750f820f3c16c890d0f36036c07886a280d3049c5024053885a1cfc1e789ce801f259c304800e804700f41d38399120206a40c0817f016e1ea4351401d879e282a007c02f01ca13240078019003e00d2007c053001e161401789410d361a9c0c280e5003a2404226844f12d2206423284c902ca071c0158513039e19cc12b840300d2282a00ec03d00a6003c2c2802f12821a6c353818501ca0e6417384c902ca0014055871b08c21154073801d0046095c1248a0b055e0f3c48340e792d2206447c803d0b0a1a6c4a08673035606a441181e306da04e42d884a90c4209a412586cb0582077441f81f5145e0844001888703d611ac44440ab8056144c01a400f801e02c40724069882a0f04136400f807a06140728399005e0594007890100d225a440c894108c901a60558069033a089c0e340ab805e039400780ab089e0b9c264816501ce07440e681cf0ce61cf412b83c101d5039e0178165001e11340c2844f0c7e24040738969103223e401e860f0c1a039417380531282071c117859d08821a1425a848109d61e143c140eb876a0b8420140ab82ca06141248673044e071a007c0e712d2206447c818501ca0b9c029802f01d600841ae890507ea02ac24a800f044e0312075c0e701ca0b9c01784c901d60fd445f40eb81ca0e6401780eb030a00bc0b282490ce6089c0e340eb807a026415840e792d220644a080e712021194073844f089a24044b4881911f20614072839905ce00bc2648165081218fc075808b125e01fc2ec8133026a0f044ba84130286188c19c40eb805e05940c284c9044e0322073c005005e03940298969103223e401e818507321ff404c826505620bd403e824b04421d7c3aa850504d5039602983ae811f043c45540538c12014c3be877f04cd014e01784c9012625040478197121a09740c2822712d223e440c87f901c2212434384ad0092014c49d408f811e1df43bf8266818705b40808474811f259c0178093044e13240c2808f05ce12bc1e180b112521ebc2ec8119084a04944b4835b08aa0d043fc408f894233840478ccd15ee2da407d831f0e4a21542ef89a9083e2ed41be853d15c61dbc5be830f014633b468188c30a6e11ec31883ab005e024c1138d6f1282365c68588950a0e25a46ad87f910ae21bc5fb8d7b0622194464484b9057621ec6b18d771b221804255824f131e17fc6c58d831b0a10740618d0b0ede2df418789411b2e33844608bf7079e0ef41888587191212e40f982bb1b86149a061c6f309a1023e3b58967005e024c1138941030a25a404787f90de201d443789390d4a)))) (q (q (ReplayFast.packedGroup 6 0xc21e84d909be116c12f804f07960b1c16482cf05961dec119836901120d2a016c00309b2137c0c1845b0cd212f4016892d079e0c140f281d306c202241b18270814311e4324886712c614fc5e58dc517ee358c6be8d8f0f46362c2fe85f9021217c204bcaf716fa2362045cae312c614fc5e58b6917ee33840688b7d058902161e689ec80f3111c12c40538d621a12023c67d014100be03a83ab07b22864109402d8c1a1a842ed40298006060c22d869b08e208bc2898943089216441ee8015050a1f6c306860f05120a0c22087c100522492013c22f05d612f40138a09133e01a2013c2eb123e031a011cce10ca6007c676402199c21284318401f90e217343ec40198042007c00c80b10f7d006e00d8194803b0b3c2f4400585e20652001c005000625ac4b382eb08c612f4498802d02c21a7c0bf868703c900360b4821504321572002c609128a259c001896b000a003417e84c3044e024c1e185e3016201d443780330fee1eec08f85770cf21a2c0ab400f9926260c08480af127d0036007801d0ea2000c4b58023001a1bc2011c00312d625a4007801d0ea2001411387ef10de024c6858d5b09423384666886b18fe2fdc5b487d3035e177c3db89c70f6211ec318863b0d3626fc6498dc51b2e028c6438ced1936340c44a885706e221ec15d89bb00361e9410b85ad04c500766858d5b001e1fbc2508ce1199a21ac00e8c7f17ee2da43e981af0bbe1c945be8ae3015a26a420f89c70f6211ec318863b12ce00f446681bd030a26fc32a87e305de000c4b580050986324c6e28d97044e2ed427c80a3190e33b464d8d03112a215c1b8887b057626ec4c2801b134e2f3407c8079039a023a00ec00f0fde12846668b690fa625a40d785df10d6342c6ad8bf7000637144b58d9719c2008c3a88c7f0f6e271c3d8847b0c62007400686f080472fdc5b487d312d206bc2ef872516fa2b8c05689a9083e271c00787ef10d6342c6ad80031b8a365c5b48b7d15c602b42508ccd19c231fc3d884f908f618c400e400f9a16356c4b4886b17ee2da43e98af701f6177c3928b7d11b226a420f89c7001e31fc3d88005000625ac261802305d618340178ccd08f6338425086310c7623344b38093192637146cb8053190e028c64d8ced1a06225442b837110f60aec4dd868d176a269c5e680ed06a2010c488835d00d1008e5fb8b690fa62bdc07d85df0e4a25a45be88d91352107c4e38c93001e31fc2e7886b0f62259c6858d5b000a000c6e2896b1b2e3384571876f008e321c64d86af094218c45da863b10de26dc18889850fb233b4681886d112a260c42b801b06e2278443d887d0576008c5e6400f97ee2da43e98af701f6177c392896916fa23644d4841f138e21ac6ad80031b8a365c670800f0c1a00bc66684a100a614dc23d8631004d003e6b78bf716d21f4c57b80fb0bbe1c945be88d91352107c4e3886b1a16000c6e28d9715c61dbc2298537001d014e5b48af716fa236427c400f8942324c3e98af701f6177c5be88d91352107c4e3876f15c6114c4528d5b12d2338463f8c87176a326c35789b7062218c44c2863b0fb233b4329886d112a260c42b800e808f2fdc5be8452806b183401740058c12259c4b180031b8a2f2c4b5804705fa1c945fb80350ea20f0c0028b6915ee2df446c8c7f01f626a44858c87094233843e985df0772271c66680a319da340c44187b108f618c46ad832312d231fc6ad8ccd094214fc6498d9719c22ed41a889a7126e261415d834510ae0dc41a185f11306247c488400592c600d400289690ab21a6c13185910f1e1a844a48639024100d60018dc512c62f2c0028b690e4a12840238bb500a633845fb87d315c60c542ef83b9138e2efc4858ccd014633b468186270a6e11ec31a8d5b064631fc6438085007a233429f8c9312d6365c5be80ad134e24dc4c282bb068a215c1b883430be201044c181bd0442061400d80a7097a00d2042cc7f1ab633345718bf70a7e324c6cb8ce115ee0c7c3b789a7130a0aec1a2885706e20d0c43e85f080f301043164053800a25a446681bd008e02c4484803d0732000c4b581850d42099c437854f0cb20db2025cbcb12c6324c01f875712e1011e304896712d200145fb8b690fa6258c0d785df0772271c00184a1128a1c0c5be87251a16371467088110046227c63f8ccd0f6211ec31880470ea203b457b86ad0d6623644d4890b014633b468188950a0e342c2508ce10fa6177c1dc89c7199a23644d4890b014633b468188951166258c64981290b65011e2508ce112c600140118ccd128a1c0c5fb8b690fa606bc2ef83b9138e31fc3d8847b0c621c945be8ae3015a26a448580a319da340c68588950a0e321c0018bcb192637145da89a7130a16ca017c0bb0c1e066a011c8cd037a251430688110d4225240fc86cb04ce176c3e6854f0f821fec01e870f03490016304896712d212845fb8b690fa6258c0118005128a06bc2ef83b9138e1c9409c8af716fa23644d4890b192633840238023000a000c4b5894510de00f4484855912c602c409c83c30f2e19cc0c2859101da1f5c314860d0c1e08bc480819b0de600ba023cccd014633b468184a119c22fdc5b487d312c6000c4a281af0bbe0ee44e386270e4a04e457b8b7d11b226a44858537199a11ec31880b107861e5c6b7853f1796) (q (ReplayFast.packedGroup 6 0x59425f822704aa096c34581ca805300a44a280030ef21fd421e889b04ce183430788990eea232412586e88063259c1d58171013500a64a280030ef21fd4014878b000d00be6ad8cd50c06106c1e584228023000c2ee896b0022204401781c1002100be4b1860d12ce060c2248945007a013c13e845f000626e41d58279013600ac15b824b008200b42ad867f0ef606543078161045e0f4c03f866f006e158408b402d8b4219bc213402b8d3208844b383ab145a01fc3624011800617744b589670fea00f4408802d005624ac3bd88cd087a1c1416684e710ea0042015c9670cd20eac01e81830dce1fd44b18075005e079c1f08963097e0594113851d12ce11cc01580510fca13ec3a0402d80061fd402384208057116c122824903160312014c8970e761b7c133402592c62f2c29f88e280471614312402192c612fc0b2868b138604ac062867900ae044200fc9670732232a00acb7d10fa0bec5f08be301a6260c33d870a80271b9c466860d0e8a05bc168866f057215144ef8266801f1a6c001827b08c60bc42c889450ab605944b1885d08c6013c34d87630ab608bc0c2826702c212b400080b8801b17b40ef85028007007c4a0801f0006003c006872f12ce060c0b284c908b6089c015843b0a26004c1f182ef011d004e2ce803d0006060c009800f02ca132422d8091019203f4107806f00d603b434283ab01b90036001800d0306008c4b48967002a018c00f881911f213cc177800f09921e1c22d822b0126089c0b280670ef614440f281950a2a0f4c45581d3054a086c06182a904e20eec080859112a6036407187c4802b259c01180030cd2003c04982270306004c1ef81650992116c00f83dd00521a2c20c820f019613243a480670a22032449280c30c850036001801f002a003c113896703060594264845b0ef614440f281d3005a0bbc3b583ab004a0a9445588d1001a0eec1e6816b004100b63fc89688047003c04982270006060c22d862b0162109406740218306088c2a685d08027004c010801f075d0086007898d0006116c113801f1286060c4b4881311f2038404984c9119a019c28a805100d1004e00f8941002612bc00740138006007c4b4881311f200542a5885b067a188c447400f8f6a007c4a08003003e259c007803508b600c2007c01f12d2206400789570efa1dfc133400f97ee2da43e98af701f6177c1dc89c712ce189c392801f000600e404b89a9121614dc0c18449007a264c0168d6f08b6258c29f8bcb19c20d1c25e84b30052324c0428d0b114a2ed402c8bf70e4a2da457b80fb003e000c01c8967012e26a4485802d030612f41ee845b096611243ed8c7f190e1f4c2ef83b9138e0d1c64988a500522b8c4b4876b12c62df402580230c4e14dc35780211a162254283876f179625c447d8085007a264c6b7853f19c212841d5807905d621bc24e8bb500e208c400787090a361554068834308f235946bd8d770ca236446ad85fb1b1a147c2558313131e18444f5801280b3269c6668937094201e4175886f00ee11ec01f86310576008c1a2887b0a0e11e46bd865118fe356c6b18d771b2201646c5851f09560c4c4c786110bf617e400785f080b30eac27f82b5002603a409740398006007c00a80359136183c306807b12d100c625983ae805b007c4b1896911f221343bf877d04cd007e00f87e6804f181c1b2401f803e05944b3800312d60f7425e8227012619a417587dd00ea1a2c49d8213041e27c40a4866309e2202c28185bb010228b200fc96b0006259c22d84bd12c6007c01684df0109007e4b1853f179625ac001818312ce112422d84b3128a00f44c98d0b0c4e12f45b487d30e4a37145fb8ce115ee025c07d8d5b1352177c20f890b138e14dc5da89a7126e32243e386af004e11643ed8085192612e4011801f112a33b442b86350c7631fc0188bb51ab625a43b789630a7e2f2c685803d0e4a2da45fb8ce1006a09dc571898301a221ec6b18d7d0ca20e845be87088063333415d84a105d601e443d85d51ac6129c6be887f0ca20cdc02c402d800625142ce8053007a11240c181a9014e00e422d84b3128a12f43f188f705de00c438688aa8027360c27f82b5083610441dd808906c6004a013c96b0006136426f8bf716d21f4c57b80fb0bbe1c9422d89670966258c0c18449128a025c4d4841f138e189c48585370a7e2f2c25e8bb5134e24dc64487c70d5e356c01e89931a163714670843d18fe14d401081410c76008c44a802d199a1284175807d19aa33a40548c93011625ac25e89670006060c01e84491326137c26c802d05d610f403e80a908b612cc6858c7f17ee258c29f8b69012e1c945e58bb5134e24dc57b80fb1352242c64485350282338415d887b094233343e985df083e271c3e38023112a356c31385370d5e008431d896909d2233405085910ec6010c01340a98d3e0d6c165408b90ae35bc6bd865119fe21ec3698a01056a17e416f8986805b25ac4b38003030600f4224899312c625a40548c931212116c25980351a162fdc3928b6915ee03ec4a280971352242c29f8bcb07ba2ed44d3893719121f4c2ef841f138e1f1c63f85350282008c44a8d5b0c4e14dc35780210c7610f426c84df0ede371417582e90756026c016849d065635bc51685550e16022c43d86d3056a20541dd891e8153) (ReplayFast.packedGroup 6 0x204400188cd12ce06f401e800b0c1e0e34337848905620acc12585450aca00b42a3400b8006000437388cd011a001c3fa873a8003002c00087950005003603086eb0ee6017c104400b92ce2514001808d0022002c00684bf02ca02c4113839f007a00740108033003619e4000871912120614304860d0c1e099c4c883d10a9e05cc00a8819091e007c4eb8901012a0db437d86730d02090408d40218016000c046849f002100761b986eb0dd900360058011000602340008765001a005627089d509b600cc05880750cf2005422a83250c12183430789f107a2079c0178172802b00cc03a86790032089c0588165097e26441f9817f08220264017880703262702006c0110006023424f800b8002000c4b18719110a099a000c003011a00441ce82f300020134231800b001a258c01b8963030a089c010400d80221d440078966801700440008019128e259c002c46304f60074002400192ce005400180250002206c4ef8266800300a44a286cb00060234008800b004a183400a87510d3616743fa82f3073a061434b89df044e19fc30782670d6a010c011889900021b7c03687d10fc2092c3a5871b12ee144c01088ff001a0a1c27382b8804b00f400a859d001605940018029011a12fc00889450fea0e74058822700ea00cc00c86790062206c012802b007a14bc2e28026805700ac38d846104ce1cec2cc826101020e5426b8773043e1042015c4bb0e92011408580a509a1009e27a8685072a1662012c03d0b3a2514307805309ea0e5417b4015800602340058165044e251400a896700ea004401986790b221834012869b097e1fd433f860f008619bc3e585ad04c6009c38d802b00fe019451540278b22000c3fa82f300da1cec13382610dee170c2a94015802a259a00fc465030a12ec4c880490cf100560018029011a00440058bf715ee2154392894516fa2e144de85df15c6181c4d4841f138e131400c80b10fea324c1ce8ccd1ade00cc5da8613014614dc23d8015003e206c40e85db00220e740588019003e011c014881d1036000c5fb8af710aa1c945be8b85137a177c57186071352107c4e38ccd176a184c05184c50a6e11ec649876f0c122da4188803f19aa33bc31b84991b8a35bc6cb8c7f1ab615e44c189110a8e183a00acbcd004e00c46ad8c7f190e261466a8cef0c6e20646e28ae30ede2fdc6cb8609008e2da400a403180ea19e41138165097e1824015871b128e119406b89010cb206b4018819104c20352015c0750cf2089c0b284bf128e264200fc00300520234008800b0c1201d401986790162059425f8945073a007c26d84e1071a00d438d894708ca035c48086a30cb200bc0d681e702ae064200fc003093202340058075002200cc33c80b10fea0bcc14f802b02ba04542c485c30eba22ec1e3871b0069002e4b1800b0ea2002c4b380110162258c30689450c1e01042ce818500a6000c2b986b10fea0234179839d007a0fb42af839501e603dc2e48599095a016c27a8899039a1964270838d0496015400f400b92c6002c012c00310ba164434d80290fea2514306878f0c1e099c021866f09ea1b7c3e586cb0e8208342d687e10db2098a005caf710aa1c94014894516fa2e144de85df07722b8c30389a9004a33345fb890b0146002c5e589630a7e187c19d853708f618245b480c119aa33bc31b876f000612646e28c931b2e356c63f803912cd011e6c2841b106a20e4091808280732b8c5be8ccd1ade1c945da81090af217cc6c18d850e4e10740a287ab013900de1f2825a806b251c0b28003011a12fc00882f3073a02c4113807500ce0794024867907e61d244c8865900ba0edc04387510ce900a60088029000613940464015802a15e2015c78b013d00a601484af002100a64b3801112c6000c46e86c0800f19f4003401b92c605941eb4011803600440e089628023006c008860916d21f4c0d785df0f6e0614392860f000618343378b7d179a258c4a2808d18fe259c18e8c930fea10143bc87e30052262c3e08ae304ce2bdc18f8ccd0caa02cc36f876f044e080c0b68bf707162ed43d88311190e028c00a847b0972335c32b8cef119e18dc0158dc5081e13240b280310cb21d0c38d84bb132201242b3403183ca072438d88d2805f01d4407401b8c1e183400186ef0c1a000c01480110c122da43e981af0bbe1c945be8ae3015a26a420f818512ce000c24c8dc50a7e31fc6668bb506fa14f400d84630b16013c5e587df002218240d78b690fa6177c3928b7d15c602b44d4841f12ce2ed41be853d18fe14fc4d384b70a66321c027831d0f6211ec1d5876f0c1a000c307866f007a12646e289451b2e342c3fa87790fc6230427a843315ee05b444c852106de2fdc12580730a621ee444f802e8037333418e87b108f62ed43b78ae30c1a183c337860916d206145be8725128a324c3fa87790fc623041338af702da1b7c4db830f17ee24dc299803f19aa33bc46786370056195c4c1887d194e1f3c00d8bcb0e36089c15f85748057342c4a28d970a4d00a64a285e68037033400d4011800602344b386690022116c1ee81830052013c01a8967005209f42248945007a000c44d860d0c1e19bc015859110be1e0442582670e5621ca015c029128a1dec027896704fa112401e8183137209e401580310cda27ec01b403592c6))) (q (ReplayFast.packedGroup 3 0x9ec0028391000e23343738745037a23f2002c00900220e740028003011a002c0268967007a09ec15b89450c12167400a89010f721c1c15982f5048a088410e821f00a61a2c258800d046606143538016802b00a40008811128a23c2004c0010052000c005800900220e7400a808d102211bc46686e712ce20144d68715037a00f400388b310ce0614306859d0c4a19bc1c6820d10960acc12585050d121492005c005131a0014113801101620e740008003001623344b381bd007a06142068383071a014409682b30aea00ea00ac811115a231c4d640058022006400a8967000a251a00ac01100320e7400089630c1a) (q (ReplayFast.packedGroup 1 0xc008800704f60e7400086bd002500260028011001e001e4a28001000a1a6c001840d0b22010c2d84005800602340088001073a002c0048967007a) (ReplayFast.packedGroup 0 0x4b0895f12ca25a44b38009000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8000800940000044800000000000000009000a0000004102000a0000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8000800940000044800000000000000009000a0000004102000a0000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8000800940000044800000000000000009000a0000004102000a0000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 31, 45, 52, 58, 85, 87, 100, 103, 171, 174, 178, 202, 204, 207, 219, 235] 0x8000800940000044800000000000000009000a0000004102000a0000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j3.mp hpred)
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 85 ≠ false
    have hv : Q7.OrbitH7.ext p d 85 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
  · change Q7.OrbitH7.ext p d 89 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 101 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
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
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
