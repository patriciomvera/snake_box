import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1c23746689d)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12de54278))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x11f88e)) (leaf 0x14227448821))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x87)) (.fork (leaf 0x19226444809) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xfb5ef3dc)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1de3ac5786f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x145683286))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xe0dba24c)) (leaf 0x1de2fc5782f))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x2023fc4087f)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x11161b268)) (leaf 0x1d63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1de3ac718cb)) (.fork (leaf 0xda1ac2682d) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0xd4da2246)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0xda19416825)) (.fork (leaf 0x340580a012223846010) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x109151) (leaf 0x106605262)) (leaf 0x17e2bc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xce12423843) (leaf 0xecdd2254)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xb5563234)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x11e635270)) (leaf 0x1ae34c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(prev h 21 4 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 13 7 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 27 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(inc h 10 4 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(inc h 24 5 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 17 3 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 1 4 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 31 4 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d6394718a3)) (.fork (leaf 0x1d21e434867) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xcd593242)) (leaf 0x16e2bc538a3))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x12222408809)) (.fork (leaf 0x19a2744680d) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x130830)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ea1d42a835) (leaf 0x1458da))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xe65c5388)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1ea3cc5a8b3)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x116e2626c)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e23b4758e5)) (.fork (leaf 0xde19c2782f) (leaf 0x13f677282))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xdbdb024a)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xba15426845)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x10c611266)) (leaf 0x10f1c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1021fc3783f) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x12c8a8)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x11d80a)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xd619431843) (leaf 0x125e44274)) (leaf 0x1f63746d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 8 3 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 58 [42, 26, 122] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(prev h 15 4 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 29 3 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 12 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 26 3 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 33 5 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1be36c4f85f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x13e84c))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x120890)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x2402803004003004)) (.fork (leaf 0x19a2444688b) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xfe5f525e)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1f63cc69873)) (.fork (leaf 0xf21d432835) (leaf 0x148689288))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xe35bf37c)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x14227c4e89b)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x11462126a)) (leaf 0x1da3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03803405004) (leaf 0x1f63ac5586b)) (.fork (leaf 0x10a16d) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x124898)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1622bc1882f)) (.fork (leaf 0x16a2644a893) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x10960b414)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x102a03) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xb212422809) (leaf 0x12b826)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xb956b236)) (leaf 0x17e27c4d897)) (.fork (.fork (leaf 0x1021842f821) (leaf 0x12263d272)) (leaf 0x1c23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 22 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 14 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 28 5 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 2, 14, 22, 38, 70] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 25 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(inc h 2 5 (by decide))⟩,(up h 79 [77, 75, 95] (by decide))⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 32 5 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1d239462865)) (.fork (leaf 0x1d61ac2582b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xd159b244)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x7a0d40e815)) (.fork (leaf 0x14224447889) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1035ff3fc)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1fa3d479875)) (.fork (leaf 0x1021e42c839) (leaf 0x14685c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1298a2)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xb155b2b4)) (leaf 0x17a2844e895)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x11a62d26e)) (leaf 0x1e636c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1e61dc39833) (leaf 0x14267d284))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x12689c)) (leaf 0x1de2c45782f))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xea1cc2a853)) (.fork (leaf 0x1422644b889) (leaf 0x2b5))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x10e615428)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x18622c41803) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xf75e725a)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x11e88c)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x129e4c276)) (leaf 0x1b632c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 9 4 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 23 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 122 [121, 126, 58] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(prev h 0 3 (by decide))⟩,(up h 78 [80, 74, 94] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 30 3 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 26 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 20 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 34 6 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1c237c6d89f)) (.fork (leaf 0xee19c23827) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xc758730c)) (leaf 0x15629c51883))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x6a054)) (.fork (leaf 0x19623c45883) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xfc5f13e0)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ea3cc71873)) (.fork (leaf 0xea1cc32855) (leaf 0x146685286))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xe25bd24e)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x17e2bc4f88f)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x1358ba)) (leaf 0x1ba344668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1d638c6586b)) (.fork (leaf 0xfa1b43282d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xd5da4246)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1a625449883) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x10760740c)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1f61ec3985b) (leaf 0x148860))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xeddd43a6)) (leaf 0x1722d452835))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x11b806)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x139842)) (leaf 0x3d86f0d81ae3484b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(prev h 6 5 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 21 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 14 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 10 6 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 24 7 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 17 5 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1d61b43582b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xcf597242)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x240280300400420780e010) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15e27c4888f) (leaf 0x150870))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1025fd3f8)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1f23d4798e5)) (.fork (leaf 0xee1cc33837) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xe75c738c)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee3cc6b8d3)) (leaf 0x13a26c4681d)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x11862926c)) (leaf 0x1e234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1021c436831) (leaf 0x14167b284))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xdcdb224a)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xa213c2684b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x10d613424)) (leaf 0x1101c7)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1f63cc7587b)) (.fork (leaf 0x2022043e879) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xf55e3258)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xc05792f0)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x13b8c6)) (leaf 0x1b634c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 8 7 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(low h 16 [15, 14, 8, 32, 48, 80] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 23 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(prev h 15 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 78 [77, 70, 14] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 29 6 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 12 6 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 26 5 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 19 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(prev h 4 5 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x202384688a1)) (.fork (leaf 0xd219c32849) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xcb58f240)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x11620c05803)) (.fork (leaf 0x15a2744888d) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xff5f73ec)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e638c59873)) (.fork (leaf 0xfa1d42a835) (leaf 0x14968b288))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x128820)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1622bc568ab)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x11562326a)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xde1ac3384f) (leaf 0x13e675282))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xd95ab248)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0xf61cc1d833)) (.fork (leaf 0x13e2644b893) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x10a60d418)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1fa3ec758db)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x159eac292))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xf15db256)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xbc5712e0)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x13a8c4)) (leaf 0x1f23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(inc h 7 6 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 22 5 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 28 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 11 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 25 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 18 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(prev h 3 4 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1e23a472869)) (.fork (leaf 0xfa1b435865) (leaf 0x140850))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0xd2d9e33a)) (leaf 0x15e2b45582b))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1a224446889) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1318b2)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1111f5)) (.fork (leaf 0xfa1ec3583b) (leaf 0x15069928c))) (.fork (.fork (leaf 0xca15424845) (leaf 0xeadce252)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xb355f2bc)) (leaf 0x17a2844e81d)) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x11c63126e)) (leaf 0x1e635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x143856))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xdfdb824c)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xee1cc33863)) (.fork (leaf 0x1722644a889) (leaf 0x2bd))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x110619268)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x13224444809) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xf95eb25a)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0xc3d802fe)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12be50278)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(prev h 9 7 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(bitC h 57 1 2 (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 16 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(prev h 0 7 (by decide))⟩,(up h 78 [80, 94, 14] (by decide))⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 30 7 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 13 5 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 27 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 20 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(prev h 5 5 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 35 3 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0xc6d8623e)) (leaf 0x16629451883))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x4f01e)) (.fork (leaf 0x11e23445883) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xfbdf03de)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x145e84286))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x12781e)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ba3344e88d)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x111e1c268)) (leaf 0x1d636c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1f63bc7586b)) (.fork (leaf 0xe21b43282d) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xd55a3246)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xea1941a825)) (.fork (leaf 0x13625449883) (leaf 0x153876))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x106e0640a)) (leaf 0x2023045e8b1)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0xf61cc3583b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xed5d33a4)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xb6565234)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x11f637270)) (leaf 0x3d86f0d81ae3184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(inc h 6 4 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 21 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 27 7 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(inc h 10 5 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 24 6 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 17 4 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 1 6 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 31 6 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e6394718a3)) (.fork (leaf 0x1d21a433829) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xce595242)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x15222414809)) (.fork (leaf 0x13e2444788b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x101dfc260)) (leaf 0x3783f0600bd1742d04e03c)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xf21dc33837) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xe6dc638a)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ee3cc5b8b3)) (leaf 0x17a2744d895)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x11762744c)) (leaf 0x1c234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x108a0f) (leaf 0x1428d4))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xdc5b124a)) (leaf 0x1de2c4578a7))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xea1942a845)) (.fork (leaf 0x1ae27c4b893) (leaf 0x15787e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x10ce12422)) (leaf 0x1ae32463847)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f63cc758db)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xf45e1258)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0xbf57723a)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xe619431823) (leaf 0x126e46274)) (leaf 0x1f637c6d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 8 5 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 23 3 (by decide))⟩,(low h 94 [93, 96, 90, 78, 126, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 15 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 78 [77, 74, 94] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 29 4 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 12 5 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 26 4 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 19 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(inc h 4 3 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 33 7 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1be35c4f85f)) (.fork (leaf 0xe21a433865) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xca58d240)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x19a2744688b) (leaf 0x14e86c))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xfedf63ea)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1e638c698b3)) (.fork (leaf 0xfa1d432855) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xe45c124e)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1da394568a5)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x114e2226a)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xe21bc3584f) (leaf 0x13de74282))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xd85a9248)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x7a0ec1a833)) (.fork (leaf 0x16a25449815) (leaf 0x15587a))) (.fork (.fork (leaf 0xb215429845) (leaf 0x109e0c416)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1021f43d86d) (leaf 0x149862))) (.fork (.fork (leaf 0xb214424809) (leaf 0xf05d9256)) (leaf 0x1722dc59837))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xba56d236)) (leaf 0x1be27c4d81f)) (.fork (.fork (leaf 0x10218428821) (leaf 0x12363f272)) (leaf 0x1f23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 7 4 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(prev h 22 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 14 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 28 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 11 4 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(prev h 25 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 18 3 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 2 7 (by decide))⟩,(up h 79 [77, 111, 15] (by decide))⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 32 7 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ea39452865)) (.fork (leaf 0xe21b435865) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xd1d9c336)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x13a2540e815)) (.fork (leaf 0x1a224447889) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xc214427811) (leaf 0x103e003fe)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1ea3cc5a875)) (.fork (leaf 0xfa1ec3985b) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xca15422843) (leaf 0xe9dcc252)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xb255d2b8)) (leaf 0x17a2844e88d)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x11b62f26e)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1e61cc31833) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xdf5b724c)) (leaf 0x1de2fc578ab))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x20238440861)) (.fork (leaf 0x1b22644b889) (leaf 0x2b9))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1348b8)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x2023f47a8bd)) (.fork (leaf 0x18624c41803) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xf85e925a)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xc357f23c)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x13c848)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 9 5 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 23 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 16 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(prev h 0 5 (by decide))⟩,(up h 78 [80, 70, 94] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 30 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 13 4 (by decide))⟩,(up h 87 [85, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 20 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 5 4 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xc8589310)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x2102202402803004)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xfcdf23e2)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ee3cc718b3)) (.fork (leaf 0xea1cc2a835) (leaf 0x144858))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xe2dbe37a)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1be35c4f897)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x113e2026a)) (leaf 0x1ba3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1f63ac658ab)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xd65a5348)) (leaf 0x1d62bc5588b))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xf61ac1d82b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x154878))) (.fork (.fork (leaf 0xe615429813) (leaf 0x108e0a264)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1f61ec3583b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xb212423809) (leaf 0xee5d53a8)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0xb8569236)) (leaf 0x17e2844f897)) (.fork (.fork (leaf 0x10415f) (leaf 0x12163b272)) (leaf 0x3d86f0d81ae34863056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(prev h 6 7 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(prev h 21 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 14 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 28 4 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(prev h 10 7 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 25 3 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 17 6 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(inc h 2 3 (by decide))⟩,(up h 79 [80, 75, 95] (by decide))⟩,⟨⟨(bitC h 46 0 1 (by decide)),(inc h 32 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1da39471865)) (.fork (leaf 0x1d61ac3182b) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x122894)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0x102121) (leaf 0x13a2340e80d)) (.fork (leaf 0x15e27c4780f) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x102dfe3fa)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ee1dc33837) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xe7dc838e)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f63cc758e3)) (leaf 0x17a2744d81d)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x13783e)) (leaf 0x1a233448851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1e61ec3a873) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xdd5b324a)) (leaf 0x1de2c45788f))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xbe16c2784b)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x10de14426)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x12622c41803) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x12d82a)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xc157b2f4)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x128e4a276)) (leaf 0x1b634c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(bitC h 15 0 0 (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 23 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 15 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 78 [77, 94, 14] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 12 7 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 26 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 4 7 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 34 4 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1d21a433865) (leaf 0x13466127c))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x121812)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x14620c11803)) (.fork (leaf 0x19a2b44888d) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xffdf83ee)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ea1d432855) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x10613f) (leaf 0xe5dc4250)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1de3ac578ab)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0xc21742d855) (leaf 0x13683c)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xde1ac2782f) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x12581a)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x820fc1e83b)) (.fork (leaf 0x1ae2644b893) (leaf 0x15687c))) (.fork (.fork (leaf 0xb215422815) (leaf 0x10ae0e41a)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1021fc3b85f) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xf25dd256)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xbd5732e4)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xce19431823) (leaf 0x125643274)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 22 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(inc h 15 3 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [29, 30, 31, 32] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 25 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 18 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(prev h 3 6 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 33 4 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1de3b4758e3)) (.fork (leaf 0xda1ac3282d) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x123896)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1422741081d)) (.fork (leaf 0x1a228448889) (leaf 0x152874))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x105e04262)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f23dc798b7)) (.fork (leaf 0xfe1ec3985b) (leaf 0x14785e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x12a824)) (leaf 0x1e62cc49833))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xb4561234)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1388c0)) (leaf 0x1e636c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1e23bc758af)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x144e82286))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xe05b924c)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x2023e440879)) (.fork (leaf 0x1722844c889) (leaf 0x63e))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x110e1a268)) (leaf 0x1d636c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x85)) (.fork (leaf 0x19224444809) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xfadee25c)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xc4d82302)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12ce52278)) (leaf 0x1ba36c6685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 24 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 89 [73, 121, 25] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(inc h 1 2 (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 13 6 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(finish h)⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 27 5 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 21 3 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(prev h 5 7 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 35 5 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fa3746689d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x13d84a))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0xc658523e)) (leaf 0x14e29451883))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x4e01c)) (.fork (leaf 0x1922a444809) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xfbdf025c)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x145683504))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xe0dba372)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x17a2b44e88d)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x11161b434)) (leaf 0x1d63346584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1de3ac7186b)) (.fork (leaf 0xe21b43284d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xd4da2342)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x15a29416825)) (.fork (leaf 0x12e25449883) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xb615429843) (leaf 0x106e06262)) (leaf 0x2023045e8b9)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fe3dc798b7)) (.fork (leaf 0xf61cc3585b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xed5d3254)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xb5d64234)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x11ee36270)) (leaf 0x3d86f0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(inc h 6 3 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 21 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(prev h 13 7 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(prev h 27 6 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(prev h 10 4 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 24 6 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 17 4 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 1 5 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 31 5 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e6394718c3)) (.fork (leaf 0x1d21a433849) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xcdd94242)) (leaf 0x16e2bc53827))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1322240c809)) (.fork (leaf 0x19a2b44680d) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1308b0)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xf21dc39867) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xe6dc6250)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x17e2ec5b8b3)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x11762726c)) (leaf 0x1a233464851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1de1bc3384f) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xdbdb035e)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xda19426845)) (.fork (leaf 0x16e27c4b893) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x10ce12266)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1021fc2f83f) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xb613425843) (leaf 0xf3de0258)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x11d88a)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xd619431823) (leaf 0x126645274)) (leaf 0x1ba36c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 8 4 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 15 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 29 4 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(prev h 12 4 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 26 4 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 19 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 33 6 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xc9d8c240)) (leaf 0x15a29451825))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x640a813024043084)) (.fork (leaf 0x15a2744688b) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xfedf625e)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f63cc59873)) (.fork (leaf 0xf21d42a835) (leaf 0x148689510))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xe3dc037e)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x17a2d4568a5)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x114621440)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xe21bc35867) (leaf 0x13d673282))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xd7da8248)) (leaf 0x17a2c4568a5))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x720dc1a833)) (.fork (leaf 0x16a2744a893) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x109e0c264)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x104a07) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xd212422809) (leaf 0x12b8a6)) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xb9d6c236)) (leaf 0x17e27c4d81f)) (.fork (.fork (leaf 0x1021842c821) (leaf 0x122e3e272)) (leaf 0x1c23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(inc h 7 3 (by decide))⟩,(up h 82 [81, 86, 18] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 22 4 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 14 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 28 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 11 3 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 25 5 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(inc h 2 6 (by decide))⟩,(up h 79 [77, 95, 15] (by decide))⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 32 6 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ea39462865)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xd1d9c244)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0xba1540e815)) (.fork (leaf 0x16224447889) (leaf 0x151872))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x103e00260)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1468dc))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xe95cb252)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xb1d5c2b6)) (leaf 0x1ba2844e895)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x11ae2e26e)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1e61ec39853) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xdedb624c)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xf61cc2d853)) (.fork (leaf 0x1722644b889) (leaf 0x2b7))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x134838)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x110a1f)) (.fork (leaf 0x14624c41803) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xf7de825a)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xc2d7e23c)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x12a64d276)) (leaf 0x1f636c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 9 5 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 23 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 16 3 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(prev h 0 4 (by decide))⟩,(up h 78 [80, 74, 110] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 30 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(inc h 13 3 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 20 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 5 3 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 34 7 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x13065927a))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xc7d8830e)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x79072)) (.fork (leaf 0x19626c45883) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xa213c25847) (leaf 0xfcdf225c)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f63dc79873)) (.fork (leaf 0xea1cc32835) (leaf 0x146685508))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xe2dbe24e)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x17a2d44e895)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x11361f26a)) (leaf 0x1ba334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1d638c5586b)) (.fork (leaf 0xda1942682d) (leaf 0x13be70280))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xd5da4346)) (leaf 0x1d62ec578ab))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1a626c49883) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1328b4)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x112a23)) (.fork (leaf 0xf61ac2d83b) (leaf 0x1488e0))) (.fork (.fork (leaf 0xa212423809) (leaf 0xee5d5254)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xb7d68236)) (leaf 0x14227c4b88f)) (.fork (.fork (leaf 0x10115f) (leaf 0x1398c2)) (leaf 0x3786c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(prev h 6 6 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(inc h 21 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 14 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 28 3 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(prev h 10 6 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 17 6 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 2 2 (by decide))⟩,(up h 79 [80, 75, 71] (by decide))⟩,⟨⟨(bitC h 46 0 0 (by decide)),(pinD h 32 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e63ac71863)) (.fork (leaf 0x1d61bc3584b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x122814)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x240280300400420780e018) (leaf 0xba1340e80d)) (.fork (leaf 0x15e27c4788b) (leaf 0x1508f0))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x102dfe260)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1f23d4798b5)) (.fork (leaf 0xfe1dc33837) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x10210418821) (leaf 0xe7dc8250)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ea3cc728e3)) (leaf 0x1ba2f44e89b)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x118e2a26c)) (leaf 0x1e234466851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xdcdb2362)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xba16c2684b)) (.fork (leaf 0x1ae27c4b817) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x10de14266)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x2022043c861) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xf5de4258)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xc0d7a2f2)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x128649276)) (leaf 0x1f636c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(low h 16 [15, 14, 12, 32, 48, 80] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 23 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(inc h 15 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 78 [77, 94, 110] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 29 7 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(prev h 12 6 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 26 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 19 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 4 6 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 34 3 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xd219c32829) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xcbd9031e)) (leaf 0x15a2a452825))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x12620c09803)) (.fork (leaf 0x19a2744888d) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xffdf825e)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xea1942a835) (leaf 0x14968b514))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1288a0)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x17a2ec568ab)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x115623444)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xde1ac3382f) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xd9dac248)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1722dc1c837)) (.fork (leaf 0x16e2644b893) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xea15429815) (leaf 0x10ae0e264)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1021fc3d85f) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xf1ddc256)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xbcd722e2)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0xce19431843) (leaf 0x124e42274)) (leaf 0x1f23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 7 7 (by decide))⟩,(up h 82 [84, 86, 18] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 22 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 28 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 11 7 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 25 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 18 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(prev h 3 5 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 33 3 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1f23a472869)) (.fork (leaf 0xda1ac3284d) (leaf 0x1408d0))) (.fork (.fork (leaf 0x102139) (leaf 0x123816)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x13e25c0f817)) (.fork (leaf 0x16228448889) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x105603262)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1f23dc798d7)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xca15426845) (leaf 0xeb5cf252)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x11a804)) (leaf 0x17a2744a81d)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x138840)) (leaf 0x1e636c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1da3345686d)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x144681286))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xdfdb836e)) (leaf 0x1de2bc5388f))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x2023c440871)) (.fork (leaf 0x1b22644a889) (leaf 0x2bf))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x110619430)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x5)) (.fork (leaf 0x15224444809) (leaf 0x14c868))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x12e82c)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xc4581300)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12c651278)) (leaf 0x1ba36c6689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(pinD h 10 0 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 24 3 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 16 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 78 [74, 94, 14] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 13 5 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 27 4 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(prev h 5 6 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 35 4 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xce18c23827) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xc758723e)) (leaf 0x1c629451883))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x6704e)) (.fork (leaf 0x13623445883) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xfc5f125c)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1f63d479873)) (.fork (leaf 0xfa1d439865) (leaf 0x145e84506))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x12789e)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1da3345688d)) (leaf 0x13e2744d88b)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x111e1c436)) (leaf 0x1d636c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1de3ac6586b)) (.fork (leaf 0xfa1b43284d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0xd55a3344)) (leaf 0x1d62bc558a3))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xee19c1b827)) (.fork (leaf 0x16625449883) (leaf 0x1538f6))) (.fork (.fork (leaf 0xb615429813) (leaf 0x107607262)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0xf61cc2d83b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xeddd4254)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xb6d66234)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x11fe38270)) (leaf 0x3d86c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(inc h 6 5 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 21 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 77 [78, 79, 69] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(prev h 27 7 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(prev h 10 5 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 24 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 17 5 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(inc h 1 7 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 31 7 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1d61b43584b) (leaf 0x13666527e))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xced96242)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x19222424809)) (.fork (leaf 0x15e2444788b) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1025fd260)) (leaf 0x1121bd)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xfe1dc39867) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1021041e821) (leaf 0xe75c7250)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1da3ac668cb)) (leaf 0x1ba2744d895)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x117e2826c)) (leaf 0x1c234466851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1021c436851) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xdc5b1360)) (leaf 0x1622bc5382f))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xde19c27847)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1578fe))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x10d613266)) (leaf 0x38c398670c818e30843046)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1f63cc758bb)) (.fork (leaf 0x2022043f879) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xf4de2258)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0xbfd782ee)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x13b846)) (leaf 0x1be36c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(inc h 8 6 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 23 4 (by decide))⟩,(bitC h 29 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(inc h 15 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 78 [77, 74, 110] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 29 5 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(prev h 12 5 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 26 5 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 19 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(prev h 4 4 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x2023846c8d1)) (.fork (leaf 0xf21a433865) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xcad8e240)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x19a2b44688b) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xff5f725e)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1e638c69873)) (.fork (leaf 0xfa1d432835) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xe45c1380)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x17e2dc578a7)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x114e22442)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xe21bc3384f) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xd8daa248)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x7e0ec1b833)) (.fork (leaf 0x16a2744c895) (leaf 0x1558fa))) (.fork (.fork (leaf 0xb215429815) (leaf 0x10a60d264)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1021f43685d) (leaf 0x1498e2))) (.fork (.fork (leaf 0xd216424809) (leaf 0xf0dda256)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xbbd702de)) (leaf 0x1be27c4b81f)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x13a844)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(inc h 7 5 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 22 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 14 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 28 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 11 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 25 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 18 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 3 3 (by decide))⟩,(up h 79 [75, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ca31452865)) (.fork (leaf 0xe21b43582d) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xd259d338)) (leaf 0x1d62bc568ab))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0xea1541a815)) (.fork (leaf 0x14224446889) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x131832)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0xfa1ec3585b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xca13424845) (leaf 0xea5cd252)) (leaf 0x1e62dc59833))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xb2d5e2ba)) (leaf 0x1ba2f45089d)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x11be3026e)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1da394668ad)) (.fork (leaf 0x1e61cc29833) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xdf5b736c)) (leaf 0x1de2bc5588f))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xd219c32863)) (.fork (leaf 0x1422644a889) (leaf 0x2bb))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x10fe18268)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x18628c41803) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xf8dea25a)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xc357f2fc)) (leaf 0x1822844f821)) (.fork (.fork (leaf 0xda19422825) (leaf 0x13c8c8)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(prev h 9 6 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 16 5 (by decide))⟩,(up h 89 [91, 121, 25] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(prev h 0 6 (by decide))⟩,(up h 78 [80, 94, 110] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 30 6 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(prev h 13 4 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 27 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 20 6 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(prev h 5 4 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1be36c6b89f)) (.fork (leaf 0x398370680ce18823026) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x120810)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x610a212422843084)) (.fork (leaf 0x15a2444688b) (leaf 0x168eca592))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x12f82e)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1f63cc698b3)) (.fork (leaf 0xf21d432855) (leaf 0x1448d8))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xe35bf24e)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ee35c5b897)) (leaf 0x1b62744d893)) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x113e2043e)) (leaf 0x19a32c4684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x1f63ac6586b)) (.fork (leaf 0x10716d) (leaf 0x141852))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x124818)) (leaf 0x1d62bc5582b))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1622b41882d)) (.fork (leaf 0x13a2644a893) (leaf 0x1548f8))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x10960b264)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xa212422809) (leaf 0xeedd63aa)) (leaf 0x1ea2f45a895))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xb8d6a236)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0x10aa13) (leaf 0x121e3c272)) (leaf 0x1c23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 14 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 77 [78, 73, 109] (by decide))⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 28 4 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 25 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 17 7 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 2 4 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 32 4 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ca38c62865)) (.fork (leaf 0x1d61ec3582b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xd0d9a244)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0xbe13c0f80f)) (.fork (leaf 0x12223c46889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1035ff260)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1021e43b839) (leaf 0x14d693524))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x129822)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xb0d5a2b2)) (leaf 0x1ba2744d81d)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1378be)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1e61dc39853) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x12681c)) (leaf 0x1622bc4782f))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xba16c2a853)) (.fork (leaf 0x13225c4a889) (leaf 0x2b3))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x10e615266)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x14622c41803) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x12d8aa)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x11e80c)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x12964b276)) (leaf 0x1f636c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 9 3 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 23 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(prev h 0 2 (by decide))⟩,(up h 78 [77, 110, 14] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 26 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 34 5 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1d6394718c3)) (.fork (leaf 0x1d21c434867) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x121892)) (leaf 0x16e2bc548a7))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x18620c21803)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14f86e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1005f93f0)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ea1d432835) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x10a13f) (leaf 0xe65c5250)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1722dc5a8b3)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1368bc)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xfe1bc3384f) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xdb5af24a)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x20230440841)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1568fc))) (.fork (.fork (leaf 0xba15422815) (leaf 0x133836)) (leaf 0x3883906a0c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1021fc3b83f) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x12c828)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0xbdd742e6)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x125643484)) (leaf 0x1be3746d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 22 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(inc h 15 4 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 12 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(prev h 3 7 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 33 4 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1da3ac7186b)) (.fork (leaf 0xfa1b43582d) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0xd45a1246)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x14227c1081f)) (.fork (leaf 0x1a22c448889) (leaf 0x1528f4))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x105e04406)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0xfe1ec3583b) (leaf 0x1478de))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x12a8a4)) (leaf 0x17a2d459835))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xb4d62234)) (leaf 0x1ba2f44e81d)) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x11de34270)) (leaf 0x1b235c69897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fe3bc758af)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x144e82502))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xe05b9370)) (leaf 0x1de2bc5382f))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x2023f44087d)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0x102159) (leaf 0x110e1a432)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x7)) (.fork (leaf 0x15226444809) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xfb5ef25c)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x11f80e)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x12d653278)) (leaf 0x1fa3746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(inc h 10 3 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(prev h 24 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 1 3 (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 31 3 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 13 6 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(bitC h 43 0 0 (by decide)),(prev h 27 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 21 4 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 35 6 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1acc10744df89be240a0b4c58f0b85059e0b481670dc1138631b885e89bb059c32b447d89ba1384388847c89d31ed410744e78dc2269436c44e3839a09520c7c165031e084a270c90304ae03f439184df8b8626442e044dd900a1fec1c944db8e46110226bc6571332195226ac8bb1182245a269c3ff12ca10020f2c1e5042513463e589a90f8912ce3de86b50b1e1532258c7bb041d0c7e483831f12ce0c6a257c8f10efa215a18fc31f120d12b6358890a89430ef44834493851e0972247c7110c8211c223ec47d120603f41c98589100a170a23ec9030ff616542e144718a3e21bc32b42e185c20b6c105446d87f6100c0428419042107863e181e10f9111a646286d688cf08a4356860f0c15119613481cd04b1113e114860f0c7a182a220c1c104b910be12e895904ad10b646a88af10f223da205c7150e3a245a1fac8b506c50fce481809d04d2037a1f8c807101a245a1f1c34f06a2082a1f0c105020e08421eac3470686082a1e9c09301b50d361a6834b04150f46192832b04210f366b68d7c85ab0b545ea43cb85aa2f4a1e4c2d517a10efe16a8bce87130b545e6429d853a2baa1c3c29d15d10e0614e8ae686ff0a74572437d853a2b8a154c2a915b90dde1548ada86bf0aa456c435d85522b5a1adc2a915a90aae1558aba86b30aac55c435785562ada194c2ab15690c561558ab28623002c55542cb85962962187c2cb14ad0c361658a5485f70b2c529412b825628ca158c2b114450bde1588a20857f0afc50a42a3857e284a14fca05053e0a8c4fb42d9853e27ca027c8fb009d0b5e34686170cb90b565e4800117950b4e37286e70dd21bac10987a50f52245a168c0fb005e03fa167c09301150b364138829041d0b265158a2d013f027c48442ab955e08a455842a995a2188c56942a5957a250c55f42a195da18e4577429d95be08e4570429b95362a64537893d14e1002e52e800b054e0b2c54a829b14922964534800b059604ac54a829b152e29f453f8a6f14e2299452b82cd14890a6e5438a3b127628f2005c2cf05a20b2c52d82a7149a0b2451c82b114520aac14e82a1054a0aa414d800b1af635e44dc400b8016271a14dc29b13a90aa615489de854b0a944f642a1854227f214ec29d14190aae1558a1a85a3297453642cf85960a9c0958a81150629bc5388a5d14d2296452582cd946628ac49a8a2c853f0a7c4f0821713c50a7e14f89e48597293c1158a50854f04ac1648a3682570b2c16682a705460a7c5038a09140227d44fb89f113ca04ac4f142cd857e285a165c2b114490b2616482bf05562862164c2b1144d0afe507800314210ac650e8227143d0aae14e82a714150a76150829d13f50a8615282a113d50a9615482a513b90aa615482ab1af235dc4db42ab80162712154c29b13a50a9e14e82a313f10a76150829d13d10a8615282a113b50a9615282a71aee35d44da42a78016270a152c29b13a10a8e14e829f13cd0a76150829d13b10a8615082a31aea35cc4d942a380162702150c29b139d0a7e14e89d7053e0a846b88d6f135d0a8600589bc853f0a6c4e5429d853a0a7c6b98d7113610a7e00589be853b273414dc8ff1391002e47d89ba801300244c0800a851b00244bf800a84b700244be800a847b00244bd800a847700244ba800a800f00244af800a800b001449380068473001449280068457001449180068007001449080068003000448f80028453000448e8002844f000448d8002842f000448c80028427240447e8912842323fc47d8910841f23f4480890e841723ec47f890c841323d400541fd919e002a0fcc8190015079e3ba800683cb1dcc00341e38ee2001a0f0c76f000d06e63b68006836b1d3400141af8e96000a0d2c7490005068e3a2800a83431d0c005418f8c5a001a0c6c62b000d062e31480068313182400141698c0a000a0b3c603000505962be800682c715ec00341618af2001a0afc577000d05762b9800682b715c400341598a7e001a09bc53d000d04d629d8006826714e4003412f8a6a001a096c531000d04ae28280028253001c2818004824b001c2808004823f001c27f800481f3001c27e800481ef001c27d800481eb001c27c800481e3000c27b800081df000c2798000819f000c2778000819b000c27680008197135c00440c989aa0022063c4b10011031623480088187119c00440c187aa002205fc3d3001102f616b800481770b5400240b985a6001205bc2d1000902d6167800481670b3400240b185960012057c2c9000902b61558008814f0aa400440a3854e0022050c2a5001102260b48004810f0594002408582c60012041c161000902060af800480ff04dc000407d8266000203dc0cf000901e6066800480ef032c002407581920012039c0c7000901c6062800480cf030c00240578182001202ac0bf0009014e05e800480a30224000404d810e0002024c085000100f60408004807701fc002403980fa001201bc07b000900ce03b8004806301d4002402f80e60012016c071000900ae0198000805300c40004027805e0002012c02d0001008e002802b000d00860028029000d007e0028027000d00760028025000d006e0028023000d00660028021000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xc3c6b142cb859635aa1e6c3cd0b620c3c6b045b1859635a2299c5331a4e16dc68e45338a6634c21e5c3cb1a4a16dc68d43cb8a6634ba1e4c3c91a4616dc68c43c98a6634b21e3c3c70b72331a1e3c50b19a50efe1df85b919890efe2858cd087030e041df85b517e50efe2e38c00870316f4607437f86fe0e042da8bf08703171c5ff437f8b7a30321afc35f06fe16d45f7437f8b8e2ff21afc5bd18150d761ae835f0b6a2fb21afc5c717f50d762de8c0885ab0b541ae85e717710d762e48bc686530f2c19485e7176d0ca62e48bc485f70f2417d85e717690bee2e48bc285ef0efc17b85e717650bde2e48bc085b30b641c082bf158e0d7a16cc2a115e90b26164837f06ba0ca456142c985422bca151c2fb0b620b2417b82a305b2172a0d7c3c7120d06960d281ae8bb7126c48444a18efa1e0c250838e838b089c05581c48aff099c0a481f28adf089c048808a87870f0c3ef8394827308a41ee813f027115ae45985da8287087c0a1856f0ad5150610b857e89df106c2a044ed845205ec0a98138801300242764001800213ba26dc71109b511061348440807300e4018810282d709544a58258828b08e420d814f035205140b545298a520402068c22b01a111e623c890a8907120c4854007800e1d1a1b1c36312111926000875484b7096c46844d9851a136206fc0df1205170e2e189028b83170448145c58b8a240a157c001055d1916114813886c30d84484436586ca24221b3c36712110dae1b5890886d30da44844643844e022a071c0e31205036e06d890281bb037448140e181c2240a31ec217006911ae11c816a847b08f4235460b8452182a156c00705590c6618c89068c5f0a3447b43218642241a18bc317120d18b644f890a8c57228c4854629801223e2313c89b12151896452890a8c372284485454d913a242a23dc47b12151396113854c86af0024272430d8c6e21bc32d42bf86ae0c345518a9b1532186c1868aa305362a6454d8aa50bda2a1c5458a7514ba0afa30dc90302190c36186861b0c4a0c3452e82bf14ee297c17d85b105920bdc15185cb05b227bc49689f08c4b0c345388a7514ba0afa30dca6f14ea297415f46138512097a306cc8d0a76323a304cb210d2a2c8a303c009097e1392302c85b134e214a2e5c5cb140513ce2798d428c0713cc6a0430d861a2a42164c2c9145d16c62d88a3e8bf30b7448345f5839616a22f9cd1f08c634822f8c1f1128a07d222bc45f08ae2452196cc39065a30ea2d4c227068e16a22f7cb730dda2dd22f5c3d5074a0e5a0dfc699037e084c2f4c0050421179e5d782951759178e5c08b7312b62dd22f0c0db1205177e1f184848bbb22bc45589168bb722d448482bb07f517661ca896b071d175e48382dd077a15e22e8c2bb09360fea2e7c56908d117363c085170f29143631e8643041d0c761368254862309b412a81db83ba076c10542ab82f20952154c37512110a9e18e8906854b085c286429d8c9a191c107412b98720cf461d400b854a173414e82a905622b3c155800b14ba04ac5328311053629e2005c31105360a9c53e8a9300162ab22e6c2a115f10a965868b0b0b9a0a9457d45cd85622b2c1bb838706b30a8457b42b186b217341868a9305620a9c53f45cd95520c345478a87154e2a6c49f8a98861b0ac453d8a5d057f0a7c53042b1853e04ac533429f861a17342e782b1057e172c14f45cf859228c22e6c5b11481172e4ff806f140117265dd80071779171e5fa800517ed16f64838c0305e630122dcccbd078632fa2dbcd1510e2345a187cd5d051a357a165cd650012359a153c12b14d60b2c2d882a7149104ae18785b7059204aa2dbc5b1148916d64838be9058e2f9a2d9c3d708d908de5b9823716e916c651d856d147916ae54c8a9b0c0217f410945a9812a022a2d3c77f0ff614543ca45a5921622cc35488a28b07234c43688548b0321a442c457f8b0e144c286457d8b0a161c107441f99f6107c67e457b90aa267442e447f88fe242a2bcc90707a208442bbc063063d15d62f382128ae70ef41c945718b8e240a2b7c93703e515ae10f814303e907160e2808a8abf0ff42aac419083608422a5c907063a0c8449745498f461eb410943df89120f7c2424547844208422a2c09d01b5150e0f7893103e515060a284d28a7f106c0a2840080df01bc48344b18f7a12c229ec58b0fe913ce27989088a771f743eb82128a731dec41388548a6f126c1b14029806e00a401284a1063d13763bd879486370c6c48344b3964e2cf2112cb73044a2dd20d7c757035e084c2b087c282cb153c2594161920605940b085c08313062426e45358cda19dc32c452f8f3e14ba299cd29047a34aa298c95704a914be2f5881a8a5b1c4414384da8a5324e407e4525872625bc1c7450f98c231d2285ccc90476332a283cd490a0d142614780fc890325c424044f189e2354a283c4f11aa113e627c89088a0b1df43ca450384ae255412941e58e2219040c6c659031a195a0b1c16303c9140632088e710b507960f2821289ff241c22c831c89fb16142a641e583ca079c3c944fb891a11fa27cc36712ca0da20f2c16303c913de42c89ad10ad13d63478693122d107667d841d19f913ce69e849d1a7d13c66a6825b1a9d13be3bc87bb0eae1d5223ec47d120513a63db84e889db237447c44eb8d6a)) (q (ReplayFast.packedGroup 6 0x2a6246fc71b0cad236e144825891af0a8c2f982cf0c1212ca46ac9070442087c2bc88d187a2233e1618320903f126c40f48cd865a30b4465cc11183122fe6218c45065a30442e547f38db2267c36b47a390de1e8a341c269098e05aa005c5f30d0622fc58781ad0fe6002a45fc2d9001506b60d68afa917333541f78cd68be72af40a58abe861f17cc48342a38546148c18747ed8fda24223f2ccb319621f9445ac80512051fce15f82b08f9b0a3c3f945cd82ee1f320f1c5170b9a078c3cb48b182f2229622c84328b3b167429587509147152418f405f80be00a431e48a182fe060442a474d92061d343fc489f841e0a742ce852b0549227654d810d1531226e2cc859d041d223e34887918c6e1e423e6c069111d120e472881d114d079e46288c9090506e60f381b90f99224648587b11119223e01f863c911b242c46287d69113262c2e2405d8052017431e445b88b610ca065c3fd07f6032c3c444e190de1382443c17f110b0a3c281461d90ee187426b488390e21e5a440c8710a1a13da43dc51f10de14340c64879856a2182439c79703c61e52432c6371099218616282ae90b70ccc108485389521212045c0ab01152136346861705ae261c32f484b8d1a084a424c8c50ad21f0a40fc09d103d211e6788cfe908b2dcc3788b749083111c164c49509b10a7e2b186d685370a7c14d82c8907f148c28f80da90773064616403381be00cc06d41ad964206b45914839842e082a206c40d12ce1042417cce319e120b6444888710a91e3e3c7865a90570d641c3482596962d4a40fc14903d9206e245848490332dcc37a8b7483171b740c586d6902f21bc42a481585060a4c3c4427384e609b443782d690230bc4175820a83ab07540eb820a8ff307240e5820a8fe709b40b782568fe3319463647ed97ae0af45ec47e599620ecc6594789882e1e223efc8c50ad2173c0c586dc8faf186c4d6862c8f8b1b943e247d18c16083a3e5c28f01f51f1637589168f83321464c412f82b204bc34547af8ace083a0b8c06b02e11eb61d283908f47143442a4791861a1e3e4c986588f17339c6798d0085530aa41084789882a24523c1c6e904250a4614889148eef0bc417581da8eeb0e544b683908ee718c431a820e8ee32d4c5b3476f8dd2158436e41339206146c3cb8133026e262c2b8476d84a6252412c476b8a3a1e5c0ac86588ed3029408045118a220a923b3c61f0dce1b7a3b2c90b039a1d86246847a8ebf147c43b87948ebb1594272445588aa10ca3aac7110ea91d6614480fa826704dc09985c48eaf1c2c3aac6330e051d4e28a82a48ea3145c152474f87ba0f6c105474d807e15121f7c82b07de242a324c75b0c911d2e38587498c821c0a24ec49d0912186a2a2c90304ea15122e8c14908960aec2e8897707f105c601f81710c791a5e485848b03a211ea0d4c1a90356084233ec09d06c519be244848487670ecc484442d930a240c29187fd01b60274484428d9046209410740e38ff20a3438e842c81bb240c071893301b9198e1088555029a103a32acc691905194e6348c7c8bcf30fc62a45cb982a30a22e4cc15185d16f62e485bc8b8f2de45c645b796f22e4a2dac37d16c516c65a78b628ab72d3c5b4435b86b62cf211dc23b163114ce57f8b18871308ec589435d95fe2c4a17bc2f70bce310217bc2f70b8e30aa17bc53305ee0d741c48bde8a6716d460b42f78a660bdc3378ba48a6714bc3318b8e8a5f13f432a8b7a89fb0df43298b6486fb0df42e58b5086fb0d6c2db8b3e86b70b3c1be8b28859f08ec1ad8b148543089c009834d059d08ee18a82a1160100d6007800d042e01a41708034837f200411d852e8117089c04981d7011506ee34b81bb037d0f3e3db8553044e1abc2b284fc82cb089c2ad8164879b232c45c4341879e0d02098c3cf026101661e78058853f0a7c33e42c9853e2a2c16485b115410c5614f8315079a2a32279c53309e519ce33984f28cef14cc33b47478ce619da3a2ccf71a0d1d0e67c8d048e8333dc682473d99be33b2397ccdf19d51cb665683c68e1f322c64f47019912327a37fcc8b19391bee6448c9c8df3318463b46f7986a312a377cc3718991b561c08c2085ab2e6416a46cf97360b5235ecb7117091ade5b78b848d432dc45c34699968e2d6a005c00b16691a0e0058b328cfb2a2c18a429f8cfa0a7c531467d94be29da165cd5705950e1e6aa82ca86ef355c6ad43599aaa356a158c2b116390b661588b1a80170ac40058b1e857f0b6458142b18cfa0d641c38377057e0ac4566467d85b22c2233dc2d916090b2e6ac82ca89e3352c27844f39a7613ca33bcd3909e5180e69b86028ceb34d430145339a2614ca339cd110a650f2e68783ca8b7334341e543c99a160f221e3ccbb078d0efe65c83be8a1732dc28585b91985142e2858cce8bcf309c2e3c5b518250e065f2838086ff2f8c1bf435f97c20d7a2decbdd06b916d61c485bd0b8e2f6c2da8bea8b8f171c5fc45bd8b7a301a16acbab05a90ca65d4832885f72e9c17d45c997460bda1c4c66f071217245d085e7176117262e48bbe8cdf2e2c331cb770cab2d84329cb4d0b972cec2dbcb2506fb2c441adc2a115f90c5654f82c8854316c4150837d06b62b0454e831485430a8457845b195120f3652f8a72854727c4151430f93de0a8a165c3cd0596) (ReplayFast.packedGroup 6 0x14ba194c7ed06511b3e3f686ce85ab1fb416a42f78fda0bda4bbc49b02920fe44bb83fa8c4b2684312458b8b161fec3fa474f8e9e155426949cf9206011406e48a791921ec445347cb80da1f2a4e6c14904ce1fe404a81ec9043242c47587b10c4d185641086149397051c20d8400904b2e042f185ef1049247612b85311239109624d81ec8847108c2128210930f30e461d812b10b5197e32f89870cb927260028212938f23ac4e2c6ab0ead270e04b80e49383087c0f94611810a100a146c68d0cb5033e06780ef0c621844310828c8447088c10e8914937f02a44c0492f920e0c8449782a690bf218c43e885e937b1ab4357820e937730e42a48c3a9373241c230806d062d26de2c982cc92a3242c3dc86268bff240c2ff851b0b81034e1de80690c7a034c07e47ed973e09ec5ce42b18fda0ac43e88b1685630ac459747d196422c8c4a88b0e851b0a343e840a183da02840f7495392a607aa216c799085a1e721e9c39b07520e7c48a4369815e02cc1b440b9817a02e41b442c192060f4c10542af85820aba3f7c77f0a210e462cb859b041d03463f78123072101de10885470136015e03b807b00ae0342298c53104ad26961de88110a49256e13387f904a91d2614a82870db9162647387350b121d2249bc5890e05246604e81ec922709a412a48fb828e0fe235ec15f11f507d60f9893703e91a865b9823116e9170e35e86a116e62dd45b5895b16bd057e2e2815f0b8522de485854d134a1892440c5970b360b3239ec14109d91cbe61c87ab18750f1e1e3873c86bf0f1c39742fb85f60d7a16cc2d9165d1fb61588b308e7b244c39e450b922633a21c0c50b1922329a1bfc37f0fda0e04611484186fe307a391c37f1839142e2858918877f32ac1df446388c6241a13dc27b0e46240a3ebc2690ff209623ddc43b110119f6175834310f118d6484849b0cf9002643f80088b3b18d42ce47b387b621e2324c903074a0fca150c00d0541150624f88b687d30bb41f443eb8f021f5a1a5c3eb069514ae29585408bcb1ecc2f244218f76192220fccfb19fa107c21043ad875a2102299c5bd0a6526d605480fe93671abc35687858f0e1e1410749b190de21ca4d7c8c50c35267e2ca87558e661ac43aa43e987d221824cecca9077d266e0be899980d618f24cbc26b04c224524cac2cd0c4d264e437851f0f292646354888c931b1d3c43c820a91f721cc10946158c2a182a3ebc52b11f51a2e3eb890a826b01a4080412d826a04b4345485387fa100c0a588710cad07660ec885283e309a40f8492b8d5224aa4c5c3bd0735262614483bd01fd17ce2f9872e93070cdc4b8891486f70dec484498181fe24bc081405780a6015c0f8497f992a25f648c8ca50a151426036850880f701d403d81f080ef01c403b81f090971a44425497b8e6a1c0a1bdcc8d06f6323a4baca9b1532043a4b8cc3912de30ea19bcc3b18720cdc483433b866e0cec48a496f8676241a4b5c3a11211043608685fd1205259e36e89970db524fe20d815108191a9e2c785530d4e24fa47bc17502ee082a179c8f71205048e1798906823b1e2408e81230aa9259628f87230cad258605d821080e707b403981f292bf2d7c2f78b6716f9237e28f88de92bb126c04e81f68f5b240c53887ac8f1716e4489878a92ab01540d44943808a06ac0cd40098e7e00222a3c21f0a8d1a26346861f0d111ad62b386b508d124fe3d9856709c90d2e1a582b305b62182174c185001a0ba4020893e8b67126c15c85b28bc72e0c2f18b5f16cd04be3cb8873025e084a49fc63d041524f631a893b8a260a9249cc8451032084a210c4211229150631a8540926b244c673493392c20d9a498c5a30b42083a496c56d0f8524ae46288a692531cd436b48d5835e2352294c0630a51249e0318210904705040f6464990461922492c27503d91de60a083fa8c931de4324492386722452490c77d09c1247e13d81ec8ffb1ff41b1491d852a1b7a02ac0fd00aa03ea48dc3a506921dd22f2c5990eb9115621a84548aeb17942ba408383da020c0f8410b8212042c48a47578e6e1d5a3f2c07700e207aa163c2c7120d1eb618a889c8e5b122c429467b87aa1eb2339c8011006245a187c30f0ce517ce3f2872c87930c3c1e4450b8fca142a2dec5f30cf514be3f685bc86bf1fb41af42a38be60a8c2978b9286ff1fb41bf46d58fda1b5216cc5f305b10afe2f982be84770a8c2f9823a856317cc15845b58be60a8c2da44fd8be60a8c27e42f7854617cc3f682f718a90e2615185f3071122e615185f30a5e2e321adc5f305460d6a167c5f305460b3a18ac5f305460c5214dc5f305460a6a1bec5f305460df45b4469980161a623a3c30f0e8d13ce18784f28cef0c3c33b43cb861e0f2a2dcc30f0b711cf645c873c8e5f22e439743bf8fca0efa1e3c7e5195e0f1a48cc8b919b5244e45c8cdc8b1b16342c8820e9223200c31742bd857a2422487c58d0b220b32486c1550c8924161448440920308442aa82b907f923fe0bd817d041523f61088555056e0ff247dc5870c9a1d4a47cc183030a082a47bc0e11252037a05bc0b7042123d648183a70082036a479cb73046a2dd2173c4cf11ce05aa171c2e305ce082a478c909013a126c1b048ed92161ac4462862691d309a40b548e382ea0c7227cc909074a13e22f6ca9b0bda))) (q (q (ReplayFast.packedGroup 6 0x1f0a4dfc105137d02be05780b50631150e0a7841b0819087e10f854293d70ef41c74543828e150a4e4cb7d06511bc637889c913d5206618a881894eb15a436e4a7384da0c740e7891c94db311c37c4a6b8b8e17bc2974a698a5e16d42f785c694cf073c12e48198a66290a0eec1dd0ed906ee40c88f3037529964c3822b1375297e14a876c943b241c612832d1499231e14a895e8e771ccc3258a5e8c532034463873b0c51217642e84f70c9a0b3224bc0030c890dde24b8a1c85970ddc1654a638efa23bc42b4a618d52251252fc70d1405295639986a312bd227e44f85c6941732541df4a09850e2682422c8450b55281e4208c30931f325c1df497994aa26ea4afc61f0dce257a370c98f0dc10e1e61289071836271c6168c11065a29021acc359070d257e370898f0ecd1d864af8a2889f71d844bc84fa93ff25e423d49fb85ba262a4ecc29b06b90d46623877e869f0d3c1a88a5089f70d1427d455b96962d4c2ad89fe939b321c64c49c78b92234c61285ca880733fc201452f969613f42e38a010a5d227e5b98b75046e27ea0ddc1bb164110be47b842e8907231424140d385e2034a39ec015001a27322c4c7110b111b3e0e689d8819f03c435980ce85d30f740e4873c8023004400782e886ff1b3c1bf42d585aa0dfa36ac6cf0da913c616a86d486ef13c41bb435989e20d6237cca070df1214e5038c728eff281c63842d985b2282a158c2b114150ca65cb83288ea72cb450447258752214a2d9c785113d167e2cf89c688b7008400e85b282e70f5c0b9843d08b51bf613d872484fb12d413e46158d4a185233ec1cf0df90f6e3bf875282ef0f6c33e403582ee00d23c5cc850f1514a608385288c2709b43094a5d83a602440f645118a4e144252dc345074a1dd250aca15134924a62b489289173122c23d41c5812a0712046c0a5011914be45c852e94b31ccc52bc6a30e05285605585a885f731e464042a385460bea4d3c79b134e1e4a4d0c267134128362c78593041d27a61d283d50ee927860e089e0928312cc2ad491185ba15ca29ec8e50efa203c29e43c98b720f244f448d3988a2832309c8f70c2521ae3258a14905717bc5be47cd87420e5a38fc8d310d61c7c4884603862a1f34537450789e220aa243ca9b022a2a62201c4f3079213c430183770a0e0b2a1d4c40312820ff213ec449090e0ea413e84d881ff15b41f080fe94ab08e44c34a538ada0402528c8f704a9293e14b80fa8093012406d42638a1633ca12fc26304bd29366168a409497124420b83fc93ff27fc1128b7c9493048408e45cd85e21732523c2cd053a1812522cb950651290e5958a08827b1fe409e41bb83762c8a520cc43141928f65068b6718862df451e41d183a2074c105404b8a46012c3ca4a3f83a6204251ecc2d17220bec60c4a3b89662d5251cc1c10afd28de25985b08e5f30e461d872f0f4e245a415c82b146b0f2430185069467306c6164a31988628346364a2f83f607da199cc39066630ea45fc8bf141928b63228005127127fe5aa8b5f12be2d9c4ff4a2b844e0a72514cb9105f5289e2598b5516cd02360468642944b125c48a4a238a361e5a510c26713a1186634686190cb51fbe29387ee8ef3122c3bc4a1f865a304250ec3a909b1179e2e585e6938b239c4e24a1b8512094a2c4c6b10b112866359860b8c42182a50bc51f10de063250ac8ef0e661c0a28cc6910a321962509c6fb0be527c658789f09423073c358826704a9185632386210c2927c61c489f0941f09fc12f49e989e6180c4f449f18c1212ca45fcc25120e306c61688be8c8b2dcc4f58b74827b04f4322476192160d143b0405b82a211aa014c02900b527be141891493d313c4283882a8ceb19d428348d793d2297446b45e793de179a151ca5d13d20a8a37cc9ef0df1143e4f7850e8477297411d45b594ba27a42da44fd94ba27a427e438994ba0e2245cca5d13d222e21adca5d13d20d6a167ca5d059d0a6e52e829a896727a4259437d93d229741be469993d21a62005c9e900162d1c5ae44f193e213c2283c9f10a0d28364f78c58941727a45a14a0993d22d02503c9ef18b9016e02d863c8f070ef41c740438dce1e0a01ac0430069281609f8644940723bc2ca870285ef27a44f78a5d184a0bda500c22516bd27fe5bf8b4b0b6127f6434864110a927ee11689148b6f16dc17d49f9828210924fbc867103a21524fac7350d461d2a4b0c079007625820a6c51d042504ee0a6813b0c8927ce0a4842493e335144648d4693df313c484834918a1178e5b685e293db21bc28049eb846a08c410849e9966e073c59c4945921612241a2847a87ff100c4a283fe93cf151c2f8478b99321e2a4f2c93519e51c5e38b8006808f0ebc02345c78b8e14ba4f1c26f0759011e023830893c30a243b649df82f605f41f14393877a0e4a4b5c3bd072d1eb63dc87b112d60e5a1ccc7fb100a0e6218aca5d062a1eb24eec72318611e2e4ce878a8bdb1dec3c0820e862b0c5414d85ed150d276e113820e8b3b1dfc2ce46fd84f61bf412a49d9898e244a1cfc3b5073e0e4a4ebc267039a0aaa4eac211057211b24e7c903020e273a3a9c5930ea5274e17d8b7d172127460e684c704a925f64be8ce28c4b189431349a1838209721b5c13f07f501d61b1807506d51fb60aa813885f71fb417d452f8fda) (ReplayFast.packedGroup 6 0x2b4e0498642816b25841f080b506c108060108023003a12244b941fb840207ec0d3427f84fe0a2c48a4ad1838209a412c4acf9216239c2db49b18a3e26c235ec77d10de1af255cc2df15711fce39c85690fe528b65b58b8093d721bc4f5473f890e28b2398c7310e7e245a566c77d12311af648187fb0a3e285c3b586bc8e531ca438149fd91ce27f2565c0650356069a564c907058a26e2563c8e712152b162b4880f03c12b0e10980430ac21b8a1b8cc8d06e2323a560c3d105860a9a55fc5ed10a92af62f6855c952b2a5448547d38fa6323a192c325065601da4e0c14713812aee0a584249157190449b468b915622ec345456b889615aa55cc43b11491d7641482cd09d21d72387cd330e1d1e1e28f8656854b1e1c152490d8282243255bc293021527de3be89f68c171dcc30544538bde171a20ac453082a104a179c02105e5275e26289d682bb1b7c0ae86d6956b052c0a484d695670d143374ab1874a20fa557c2170ff1187628f861c829b05345544aad92362422555c1230efa15cc4834683839a1a0a4bdc6b112f5136613884d8952b207454a4aa98c6e212c3c74aa78c1a000c1544257852a1ccc12b44799192231423c461383aa184a17cc2f900512a962b687f2952b22cc2a64173899605cc1778906814b0e94179408f811e02943214a9189de253a4ffc2cd12152346468821093e723dc18e4475839e11d24c2c2690ff20972387cc6d0e1d11d623a8626929b130c177886a920b12cc4a689048b4b242c40e85a488ff242c4ff847e92e70f644a7c2110aaa27ca45cc8e7059a205a435c34514fd0a5e14b806d034d0bce48183e105e608423cec9850f3920ae258890a903f09d440f455980ba082a2a8c5510ab2139239dc49b15211cb64e5896306ed1bd6358886a8a4322e4485444d89860f7a16cc2d916420ac415f8afb129e2c8a1adc8710899013e4818521009d071e0e3872c85470d6c151412b8256241a1a7c973069d120e3d8848281e303c454a462b85de20aa27dc4fb12151206351873a88f3242c24084788a9b242c31589a90a991b8637086de82e30bc40b846f18dea1bc238fc8af0e3d0f0e1d583c285530aa464645818c6e1602551c52301b52a863fa87f70bb92a7e17582f103aa0bac40888f70fd922b6437863709ed157640e89188a9f153c2ae43bf877e325c632865290eb21d4456862e8b6f16dc4854a8384721832317c7210c5d202e481803300ad1f3e13d871104b106fe3e7880b037d263616682171319251e1de8a828827104c4a3840e83cb21bc28f81e4952b14344378a94953b0e8c1ce878893e70ae41d449538292126c4a989f28553323c1bd82a89493212c32d411d92120aec31a40eb81d6039208dc11d1492046c2aa4a97920624241d2864904d2027424d803309f2272c03c89d4952b183c46f44b7877a01b402a443d896e13621b4c3d709960bbc21e40b981720da42074a9392120e9404983629523026c0f74985930a1e620dbc1ab036d2a3e14481d504a52a3615a83fc9447084c2a48a2295172424246834506c52a261de839692d70e944b5496992d2242a3cfc90708c201b43cf89b891eb23d410549fd903a27f24b4c9af135623b2496c20b11fe01ac0d348178c82205a387cc870e1e17cc3a08747059619d42dc8d0119e624d44ce82fb1935050e0e0826702852466433857a8fb709a424681cd12311c766478c8d0e2a1c743e947c7839a1234041447b8992239423d433386661f1a3e9c7d30fb6245a422ca69108a171a20dc41b04210ade10882b708d90a8e1518a28820724b40814933852e26fa412c15f10950cbe197822285e7026417947a181260bca3cfc96906311416433850485a71e843cf82d285c3082c17088248d4b1a94305482591fe2662217c90912660d92080cb5316da2092038c26d085d014e029810100f201c41b2405380a6019c1b24a8582461df42924a83841601a402a4a818aaa016e108854700b520ae09189f685470c542de8b1714862d541be882b05452136319884c94ff0e944c54a4f90d22152500c90b09160f6423d49a3877a1f2a492c0ab149d0246048892491d32a1c44e83888abb157427248b5867208f21d5c3ab116916de35886268a7b1fec3d8853c8ab7072c47441b7836e1962164c44905910a161a28950822317744d140618aaa1e240308285022203f2259c2690382236a151c3150b7a2c5c521835d0966156c5a584fd054628042db443d887a22c252bc019003600742eb47a18f8a1e8416947ab90b61e9e161831888371554161841286ef051c20d83fc843f1e9c3d54057843e015a13cc439096e09e41bb4925829224924f5c51f0cb1216e19e885a8c2318441fd4317828e08c40f540b1863602c418b43e387c627aa491c73514ad152e28786fa870f0a641ab432385860c9419142918a8e0cd4111423796e62dd411b8645045a0cd4491428185020a42199c2c70a9504ae5208387066604ac32285c694fb06342a48796938f09ec4e34a7b8d22196a53cc2c3042125f664a897d108d015e2a38057042124de3888936935f242c35889ae886705fc2658432938f254c48f4085810a07aa423ccef083a211a4d1c25b122d08ce119822f04211eae3d58916913f304452089c712e2227a36cc14f034d15be36c89a30db5074e0e9856e80af025c02b4a77858e)) (q (ReplayFast.packedGroup 6 0xef43ce810302ae2a7c14b80b103391e764d1856d0d562314473870d0c962c9c36b890f0cfe181226cc2dd0f99125617582f10f390ec621c8495076213624b6c9030b2a190435e463f8c7e24ea1b5c49d06d518064b68840814b008400f8019014a240a1f6ca9b0c022a6209dc3ed02752c962458b25056d076626381d88ab320442ac4b278c96296250ecc1b14392c9624589ca9647008c010898681eb03d407b89ba824b049409489ba8d47006400d89868adf1a8c2b086e90add03f608580fc96430bbc53f41d987b20762576c94115d92c7e3fd87bc962f172c63647d9962e1f6258ec7c50dc12c6e2f789c88f3b040c105404d877a013440841d9868a12240ec40fb857a0aec3ce404d809a03ea58cc64110de239c42b4b159822277234ec34708d9150e2a1841a89071a7430643c19166120a1c3c4a707820e1a589ca070efd0de66468379191d234660c88d09623182451d497d990225f2586ca3b12811a7634e87d2822708e44c340618aaa044c0304b0b85de1d4a512c90f102d23464688a249613185c32f45378a6e082a583c49b13a92c0e58788d707122432466c345074227ea3bfc351119a1dfa576c22513a52b665a58808959314744474ab1894e128c48a477988b21de24eac9cb13a928fe57b8b4b02011a5e43785188a43242c1c78697147e148210ac215043203ea556c4c704a5056e2e0815b12cd0436481810d0aae170231ac63512112136385884c8b9315844b3408998361722042c089010902360e5808c8647118403683bd06450abe10583d5055d261e4c38906945325b437c4a258efe25b66128c2c86330a9c4b68318917317b445c499f877a14a24b1c3dd083110ce177845d086524660c2805e921b182451d456f8dba19e42b747d190ee1e1a00ac907002e00544088ac88923124451247538246205a18ac31514861d4c3e8835c84a70a3c129453f8a7e0ada258c09d15610e5e10b84b1072d20264a089d310da1fde112890c8c6b0e9431a47d9948606b414d47d582461df41cb454790120cbe3fb87f485230a4419c854685230cbc148425b84b61f643ea82128c3b1c6c30e491386ba28da486cb5f146d1b5e39986d691b3147c3fd8796880310044b183fc85370a6c52187530fa2276246bcafd15b5206657d860910311d6e34c875a90a71c1c39585c315ee2c0a11dcafd04751dfe624877e9083312442946f998921be2377c8410ddd23464208c328e471c8c377432996fe0ca2436cb7f14510b6616c8b568fdb0b645ac400b85b2002a158c2b116ad1cae1588b588e0f0ac400545b191ae16c2299c8d716a90c5618a85328b7b0c542de429b853614ca305c11f160d0b7e4de860a808f0b7c023443d885e10f235cc8d1120d18ee31d86b88ae315c4485446d91ee1fb20cfc4c708d906760cf819c8e0723ac4cf46338c661cac38387028ffb1df43fe46318c622bb23ffc2ef123118be16e89128b33007c56c45518b3215420e1c1c31219071e3d88aac82db0f640e3413982da04e2215c12308551896312890a899b1334481447590da23643ff862e81e30fbc23a40ef81de03c21beca87113a0df2583c84b0c2e1982582c8e7110225ea3adc5c30eb5281644089c48d831b4c26b46bf8d821afc26b46038c062e245028b5905aa29142598af69607291416a475b8eb60b52580c63710ab21bc472877d10a92bfe369865695fb0a6c2de4af992120f5408e4af796be17bc5164aef820a02640724a6b8b1229c2502c00b16b2170a4b5c4e911d924961f080e48c170b34305477987ae1062271c26709c504e60a9813889fb13f4535442b88c610ac27b41e592062bbc0f289b1042507161a381c48767240c1d980de82070ef40e840fd81fa06bc08143e587ca1de20e8c06d1249024600a800d03a202423fec12312d6241a25ac4b507460e5238ac623140917a64ba84870bd216aa255c7990f2e0af43fe40078e2a001a1abc4ab06ad025e010801904d2151c04b81c10be12bd614489be8ecb242c1a6876495e715a440787c295e3147432c47a1828e151c4ae47298f42240a382c6a30e0a1ca2577c9030a3e057a49bc09d08490cc648383310641234e3dc890a8c17083c307860a891b123426183e70909172e4698c250b95244e1d3898a878b0f1422f8356823b24241d7811c8f371ce431085ce8a6f024c27c44999212025429b443d86ce0d941d582bd0f3509de24c8277074610f2301c2b105b20afc2de8b0f0c062bea3f6c1d50fda082a35cc6b90e6e24da444c4cb122515c646284eb0c4d1336444857088db0ef41a2839a87a30d6426682ca808f0aec21d83d70c2211b41e8804695db18842334aeb82461fa41cb4ae985de15ca303c28908b20f14255860695cf15b44d14a1f984a241c37786f7143e1c8a48cc12312312b9645f8c6c95c7216c18f4ae186620cba56fc2bd0f2929d64628a7495bb0e9c16e8392892705bc24948878996221a564c907077a2b224e1c10513852b6e587860915ad1d6e0808a4489bb219c3ad84dc8b7716ec2724825904a1962528c26714a11ef61d5877484bf0a0c12f45518f7a154256cc019004201da4f8c9f10b612a0e54182a88fa71f4c64644198586106420946ef8dde3094618435d862a0d724aac8ef159906760ce895495af2c5c52144c587de0f9c42a43e3898a0f8a56ac81112d5) (q (ReplayFast.packedGroup 6 0x6c448588c502460cd209cc55f115a1e042f684e9044e14fc10581af0272054c2928245034d06ae0d8890b0d52231434d89090356019424d894e866b157c45641ab921205dc0b883a508c209b40b781b112160c6429b81ab008a0cd419c803b01ca024c1058153027e103c0d38943082e1124140453792121554108894f081e02ec24e81530f7214da34dc4610036008c036816f00ce0a3a34cc31d120e03440d8890b06d2231431286310cf50c7648489070362242c00080d102de133c472831d02e207244f446839a121f044ce83d08cf30f3c1f582cc89f3242c46284e90c490f466778ce1083a1c021abc3bb09820d5a1e5cce31a02211c27c83cb09ca0f42303cd090d6d168e38d89ea88071bfc52085f30805168648588c508b9100e3a08c6d0a662734201445d8b42242a143c63f0be61d0468487570a6631b416584e50b7234044f2899d0f823234647837b0fba25e45208c251859034600080d108ba0a1c2204009918200222adc2110887110c14b445d83622424485855b1052209c4d6845d044e0d1c28685ed120e168c2658b208b4721bc0d8890b118a157c42b445d8362242c2ad8909120e05dc414845d09d2085c174820a88bb06c4485855b121221bc46286a9104e14a422e85a30ace14322d1c6cd0dba19e436d455f8c0e19fc3408aa51345156e484855b0b46089c43781b112161aa4462854d0c4a1ed4286845c8ab7168c00084cf0ab50d563068003191a0dec1aa855e8ca321bc2f6857a8b4706c448585a311ca1ec446286248b47242432884cf120e0ba42d1467b8f6e1ed42f687a28ca321bc0d8890b0d5223142a686250f6e1ed4286845c8c0f19fc3f945a3921226920f0c1e10299168647287b10c49167e40e8a951366293a2b7c5f318da1d0452085330d4603d41658a830f1514fe462879c81a303440c081b112161ec4484852910de1172294c9911215142e64089cd14160d7c38044d38e3a1f4c33d869f15e111763688a0088070b2c4ce86988793139416540d18792241c3bd81b112161e044de812302fa05ec0c0817f12120f541d280d10f6623fc11385ed059a113c33f8604879321bc0c0817f0362242c27b817d02f624241ea83a5120e1dd411f817711fe024c41f86710f1d018603084d28773279468085b90dfe25fc2f98ce30a1633c420141ad835a0c52179cd090b710b7e4be83c8852f0dbc1b98914836721bc55441b180021a0a0c4c44b0a7d05ce35588c50e6a15a447689af0dba209c41486cb0d861a6c328875c81fb007c179406783521b6410840018e8a019c2cf800080730fbc1ec88ec8003241c36b845d00ce1d141eb87b112120004143815702fe0ec4303829701fa14a40d98039035e0ee42b68789031103f64df841900da150c2aa82111192129420981b1058e03f2000c6d710de019c3a288c50ade1c2c52a86f50b4616840b982df059a05343b180008fc331e43ab47478e821d1a3e5c63f0ca60d7c4c787008daf1d14355806711d61904437885514c614e441489310d021d2a0d6c1ad15ad0bb617688788537199c36b423b853606b411d47459216131c484890b07b207344a246b78e8a1ada34cc9e50d311d4e3e087528f171e2c27247a189ca0d623abc63f190217cc30587538e8226743a3c53313ca0b2c34ccd010d311d0e3e087078be62674380c74113ca1ade2998d0106b21a662dc84e48cf718342418b08870332541c0450b8a161d0a33bc9350e8519d66438c9a8c7f3214380460b990a326a2e1c7070d6d002e00586b68b371c1c2e145978016170a2a8c6990b8514ce699874689f334cc33b44e59a6619d225ec09f09c90e561d584cf0fc20e5225cc01b0f4104f6007813c887f004c33d44118252182a1fac29b16210f0635483c0870f12f41c3429195c20a42191c2dd06450f161eb8ab8876312e41d842f58b2218fa171c2f5123109de21f8276855f1abc2a841c387ba070a068c4cf01a109265898906833b0c54299406780ce248c485819d110227120cec0671246242c35588e70eae165c4848907033a132c48d88ec833b190447389ed102e19fc23385ec83130f14208410384d212c2045c347011502e617182ae80cf248c48586ab11ce019c4628909120e267c0818933077a01b410a854307de0f744a88ad480cf248c0ce890b118a1aac2b487350dba019c484890b118a239c3558349050a1f2c4d788810ca21b0c4bd40678dda24a43118909074a239c483877504920944127806712462424483817712162314355819d12520e94473870b0c8221bc4fa8589160a166c4a8896b0eea08a40c484cb04a2090c291875313320b02033c90902ee11841d2890b02e2051456581390416024c56984f900ce084415c80b907ea0fbc2a647cb9212242c46288e70d560d2414289af11021b2c3ae419d924624241d2890b118a1aac48383bd02ee1f2c2b68a4304da0da44b3819d0dda1d32521c3bd0f9615b4491890b118a239c355870b0c8221bc4b386d70c42199c32f86590d8e145c521474d82921d344ae4a4389d226ba500c26909622bfa283c6950cb113ce68085b919c613cc42385069247131c491454388c2150a491c90714b624223e6c1cd140108ee11d8a428f8703d4520469b8722248a241c60d0d36120a1e2c8c914ee104a14cc4a705320f123cec5670f850676230816f00da) (ReplayFast.packedGroup 6 0x20a410b80690d12083c0b288a2834b23143d888e510de18dc481851f0ff6285c34b88250b26163c3f381a5092d0bb642d892f063e0b0c4934063921200a448183d70936241c19a8183030a0d3417688f9011a21bc3be842908620ef44e5845b13aa15e40318ae311b10cd6484802912061c0c4eb81cd0a3e1fec1eb849b120e0f1412a827b0c6e21bc3be8a170d2e23643ca8873156a0ef410982bd04560ddc1fd83fd0aaa216c213857681430ff405082bd06761e4a182c2bd013e0d9209ccb4b14de03445a98b5f16ce04e2181c3bd0a490bf61ce839a85ef18040a942df877a14920a9c7f102a50576332815c8377060c0c283e2835725d424385ab031f0014540410f821e26d209cc86d02721a7a089cc19022504b65c48249044a20245b3833716bd044e6128c2d022500a6014890b039a13ec48440398d661e6a014c02907b2240c0e6890918f2319453785bd16960ac406881010b3600e45af812d0a7a2a1c1f6837f0efa1fec245841d16a62d9c6848ce1120e2c3c0bb88cd18221c8c28786090c6e1c0c437851f115a2e24612882d0f2a33bc43e887f13ba11d415e822506ee18fc2248afb0d3e1a3c0d882f710da1f4c45f8c6f0caa194c3e08a0b07020d7c33b89e509e504b601483d9120607342458b4b14de03445a9803916be2d9c6848ce1120e16f415881010b3632841de8c7910de147c612812d0d3e0ca41bf8a1f031e30444ee890918ca0d145598a850a1e1dd43de84b5094e22b41688795073a21fc5c482bd035621b41128259183218fc1418c2d113e17cc0658c6d02962ad4640830d0e4219d4348848305bd06ae1ec848b04f6098455a80ca831f0ef41ec81cd0916244416e85d906060c1417e846f07ca0c7c03485de825b241c1de89031212050c54282d0824b240c28f886f0c6e239c35887550e661c4429c890f0b1a170450c8621025a063c3704029883a2d2c53780d116a600e45af8b671206231468489070b7a0ac40808b0f066a1ec4304870317121d6c522890918ca126c29e87fb0efa21bc28f8b01184a287c54383ef0a1e00a457d869f036221b445f824918da06ac484849b14ae1cb463c81bb055204920d5cc110f2a0af41bb81ab05ef2d2c2f38b230d46261c32282f68053126c39e85d111ca1df41de87fb04ce05243d888c502ee23dc50882571122189c1f7870103fa12344ad821705e201a428f82cd0052163c0b28567097a062c0f588a3046a220c548448d8efa1fec3d888e50b2a1bd436d848d0fe91c061f788f7118a1b8436e86230ace04f441c82cc891b1c2438983f0866b10745a58a6f01a22d4c01c8b5f16ce240c6848ce1120e16f415881010b3632841de83350d3e0ca41bf890918ca149409182dd18221c8c612850f13ba33bc1688b8910da3064616822502561232347c6370e321a3c4f54335920e0ef448189090a4a050c09182d191ce28943aa422586a21dfc59186a30c8a274a0a1c49b0a4a1cf40bb82f10ff2294201cc2250f62239448181c1120e0a2401c86370ff61df4437851f160222b429c84630f9e2ad429a83db059a13ac2c785670bb612f435e87f503de0b7446a403985121ec447281c10292099c29e83bd1212126c0a1859903ea08144f0803905a22402112c2250a7e2422112c9090936319420e8ca1120607041128d0919c2241c5a58a6f01a22d4c2de82b10202166c5878289077a2854292870119de0f740e182dd15f6193c608860910de1f3c1ae86d5128230942158a17066a27244b18a1f13ba31e428786fb0e0e1f041a88c390d462994185801f0cc517ee2fd84f48e3b239c3aa890f159d1a7e587869e866f29bc1ae89e115f506ae32a8675066d049664081aa82272d2c5378903148204ac09289f10b5625d408942f792ea0bda380c49b0e7a2a7c29245d18936174236dc64b10c621f453146d786a21d0a35dca6d14520cb4465463b8e6e239c45586bb0c760fac45c41b1969629bc1ae8a370362240a09ccb4b14de03445a98b5f16ce2c3c09c890287db2d2c53780d116a62d9c2de82b10202240c4e4832907da27c235bc9c90fee0ca234fcafb0c12244a34dc4cb030a140a34cc183038504e609c838913a60fb61f6873e835733840d542df933a338420e867719de27946808c7905bd182e275888c8363211407c81b08797338420e83ca892f0b342b8426392fe098c20e86b6891b31b40a94375890e0fb454141bb98f2319448487c10c1632346478c8106ea31b450e85c7092e06ea1e8cab109190aae13382aa866f33846328cef07a101de0e083370d46265c03b453f868a05b229bc909068e126227ec63f18ca054c3838c6d0f8229043518a8288931cf4528441f99421c1a1e8cc790f9506ae37f81aa866b1834553851910e2272a18ec56712cd06ee2e381b112722b1454341b19696171c39f84fc83570d7c50583d082e3131c3e6415398f218fc64086750e0d04e65af8b6713a606ec40440d18b7a2b6a04cccef083e1d1a000c001013203440b78a088133242409c8099120e03440b88177035215a40d8890b118a1aa4000826d02de26140a986ed0e9106a614784b682a705242ed87f903ed04e648380d102721df40d8890b118a0da419a413981a206c448586a9120e231418e8a950d361a6441483ef121211840b7817102ee0da40d582c7058606a410880650272))))) (q (q (q (ReplayFast.packedGroup 6 0x14b4533846883cb0ba448383bd051e01b41818143110a2a14026818110de147c3e784f70ce219620dac90300522424029890b110e241c1de80cb07de2c02065c90700da0a3c24d846110de1fec3be899311b20af41bb80ca82d7240c3b6816b04f621544db86bc80e70a3c0368461029e069c3b9850680a72424014890708c20f640da89090052241c036846100e6079402989090386131c19241e580a624241ec8029098e0ada065c90700aa0cea029c90907b200a44838461036a240c014890900a6032c483846100da01ca065c0a3120e0ef406541b585ba0e841de8345036901ce14780728197070c1a2886f12061c4432084c7163e0b44542890f03c9014e483806d12121184147807300a6131c174890906960f6424d872d051e073414c826b02d6140c130817d11fe0d3404a808d085e156c5924053851e07341ec89090936241c23080cb10de07341ec890700da242424d84610efa1fec1de899311b20af41bb820108e6014c19d4201851e0f644838aad096e06043e783371201032e1c38345155a131c2508b1f0eea06040b587cf13260e742388261019505be483806d0f3e015453c4073839a126c0a4820104ce05bc039806686771eac1084337829611c20e1c9030e2225b2051c3d90052240c2648337120e132414c83d90936070c47288e7045a060409c83bd068a07343ba839509421424173839d0a3e21bc3ca80a30196259219bc2b711de0c961ec8907077a0d1429042b785d20a3c15b876481970af40a580ca859f2d2c57d831516a60b3c192426b84d60eb2192cb4b0c12202217bc2f70f8613f2176c885077a2a1445042d196160e3a095cc2510da20ec09542b782fa140a0f2c76b03c909461338492846b24244a3834300e908b6267888484530ef426c41c391ce23940e682dd04a6277c3c141b18be631e43a9411394ae155447d85d680c70ac42cd402980c600a4481811303ea18ec48381b11212126c0e18139134207fc51c41c38052018c6128a6f0b7a2d2c15880d10202240c08981f50c762e245228c6516a606c43048b0f15f60d7457682490eb6287c28789090936133c4378cef0c6e14e448384c10976131c0e083eb1a121074670853d19421f84636873909d60ef40e1823f0b3227044c38a41185a306460882dd0f5a0c9452b85d70d72125c18f800508c616142a7806f0451070e0e28289077a05dc612886f0c6e147c0e081c309b6082c40889eb156a017c03486950c7a0c7c14883010e7630445408c1916462932114c84b0d0d07d6263890a8273126c0bb8138836300a40fa824b047e193c03184cf0226240c1f5886f036214e40a484eb0ad200e4274820f0afa176c25e81ec83eb018c01484cf0226240c1f589070c6e21bc29c84c7036204f6133814909d61ce42b480390b9e231410784e90afa188c2ed89670c4e089c25e890907de07b40f58177027a1fe411a82311022017c48041b1920e29bc2de8b4b056203444818063022618ec5c4875b005204045228a1f16a62d7c5b3869f10da309450386bb07d618dc267886f0a7213ac67787391a121074670853d0ad200e446287df1942083c274857d0bb6259c26384bb0982153c25e8571121231944dd83ef044a1f8463688bf1482171c6168b7311e61a8460c822d1822295c15d83a10bae0adc221836082731cf447b41258af61e042b84113805207d4484849b03621cf4014890702ee12ec26083bd022604e451c41139206241c0148063121206c42e884cf05da328424d873d02ee23dc1de84c70c6e33bc43785391822099c0a48c651a12107467081131712093c16887550afe1094091858d013e08a4310820b00be1ccc358890305a2231438e87b915d60eac09286e101f21bc20fac4c7121504e62368a9f066d044e53785bd16960ac406881010b361b545438b5f07da287c2878c2513ba2d4c5b389070272044a0d8c0290676319453785bd16960ac406881010b3618245a98b0f15f60d744a086b706fe00a40318a1f0a1e242443789030a3e342420e8ce1120e133c2638177097613041de82ed036207040e2836517121c441218251156a070c0fa8811066e082a1b2cca119de29bc1ae8c65184a2a1c5a5890315da281c3bf87e118da22fc2978a9b15320dd408c81170dfe17cc04c899d18f21f020d8c903120e00a403182ed194224240bb84c7099e33bc6328a6f0b7a2d2c15880d10202166c3048b53161e2bec1ae89410d6e0dfc50f850f1a12107467081b1066a2e2219dc4c712150cde1488069063d06c65af8a6f06ba31946128a87169620240d88a070efe22fc3874335918a21bc31b851f05a21c4438e86b10e66090c128824f02461e0434b8ab509d210940fa82290c42025410586e100be1bc2089c113044a1c3a176c3bd1212126c43786370a3e1fec1c6838507161df458084af07de118c0da88d90f2a0af41bb807505d906d6484849b0e5a295c15d80750d71018e2658029920e00a44848063034b0bbc181406392120694484802907ae241c24d89030a3e018c0c1818505de05dc1de83d510de23e4046898b012a0e843be84290956272c4ea885b0aed069648583450f99018e03189030a3e1fec014890712120f14437877d11b21e54439817706d2059648187030a060a5448382ef11ca0ef431b87b1118a069413d867d04aa189c3fc8843036a) (ReplayFast.packedGroup 6 0x54026853d194231943518c2514de16f45a5806318222e2427886f70a1e0ba4483817700ca007420e82b10006016c09c817f02fa23fc57d8d0907aa1fe404a831516a6040452289dd06a20174091806b077a304467087d5150a0e8c26384c1047e08dc67785f10fc20a446368b5f147901ae483831f07790176483890900b600a40bb88ff044e000c4378903009a22841f582cc80b700a400a82e9120e24240bb849b0ab21cf41de8029120e21bc481851f05d20054484806b067a017409182f110221e5c07d83d500b5017603580150d4631946128c11171229bc2de8b4b05622bec18a8101148a27741a88b53120e242401482e902ee240c026853d00b234240018ca100c613c437b850f003a1074670805d0a4a082c26384c1097608dc67787e118da29046168c1913a62d9c0e28b5e80d73384481802912120054026853d194231943518c2514de16f45a5806318222e2427886f70a1e0ba4483886f18f20ac457d8315020229144ee83510c7e17cc02c8d0900060194230841d0636048c408822700d6131c1c18cef0a6e1d0415e853313260b2c40184e50b7234044f2899d0f821a3c42e887d10fe1f4a035c0291109016e402849880b30bbc2658524800700a4483886f1206147c4848015009a14f4174817700ca000c24d8461099e016402d8181027205f44a588ff07aa1fe43e780950bea2c7c3ba82e709be1e1c0c686590ada0e740a5816303de01ac54281af077613441638319067a0ce44d38997018e0c12035c86f0ce213da02dc02904590166267886f05d205dc1eb82ef08660da421482e310a2213c29284550872140c1ea87f9076a0a0458f82e71326259415e814b1495013663280150d46309453785bd1696018c6088b8909e21bdc287802905d2241c032801b08c2107467082b112062a1c1de8887090e0a3c11d85091a1231e45a981010076291418d89dd009a1254408835104a22d7c113863f15f60b3c5b385b110de30640958c6d190219d402c8d091212107467080a319de016a02cc0591942267403581810a7233bc14383b9098e2a9c3e7887a80d72ab467787e080b30a3c443838d110a06040b540538efa21bc46c4015921200a400a82bb00a6242c1ec83a1151614dc04d890705ba0aec24d84610e5a23f41088059028201ac05c40539212005415d890700a6126c014846105d20b740bb83a10a6e0b84105806b00ee01d41a4830100e501de0148909120e05dc174801505760e8429b820b00d60b8416e849b08c21554483830706020fe4153814714f101ce18d82a7035e0b1c424405b899e239420f4059920e2b0410840159212005448583d9039a07d44a24015802a014c2c48902809f008c34a805a802b242401480bb00a6013c01482e9120e240c484853d011a269426380150416085c47f822d194231e44438a6f0b7a2d2c0318c11171213c424d8c65083a3384158886f00b20c5457d8a09027a18dc29c4059898e005404688ff045a0dec5c48c11184a241c5a58b530202291450f89dd0a1e284c1bd8021003e221c684828f1712130467787410a660b2c27285b91a0227944ce87c106a208944b88b6716be07040ab8221015201dc252821a809f014c01489071206242423082e900da14f444383bd051e126c065851f10de01cc056804f07de0164091857a80b3241c43783ef05da221c02c81cb012a17d4041856d047e080202cc01511fe15a4100404f89360ddc24d89d50052241c03683bd051e0054174846112060af405783f70422053c027812305e220444c983d50ff2025458f81ef0106021c11f81a6809f126c4ea83f70052241c03683bd08c202bc14780cb10de240c28f8555002a0ba418f83030186130425d835b08a20164027899b07aa082c3fc8a89012a07bc4028233014102ee48583d903ea0ada046c347011902b6484890704220b0c058831902460bc4408885b01760f5404a843c80e721bc481851f0a7a0ef414784cf045a2694542818103960d1c0e285f5118a0b9c3e783950ada259426f876b031a26c40b18575042617140b085870ba617540b384e90f91014e4848053057600a4483806d09360ba41478323002a0b741d083bd063e14dc11a82e105fe044a029c029051e02b402989090052242c06088e7120e0ef400a806d120606a406581c3091e1904437814b0a7201cc1268241024e23fa039c90700da0ef4065851f0e220ba400a890b093601cc1278243098212ec0f98425012a204418f8291066901ce18189a51616089c1f780731201049e04a842481970ba424d890708c204e413040c19206241c17783d7077a132c0658524815b014c4858029120e01b4484849b08c2240c1478887036a00541de84b703ca02b411f824b11fe02540418211057202c41c18536815b00a4483828f05d212dc1de806d1212126c230826100a6242c48180291212221c0da81e5099e241c4d1856d10de02b41f78201024615ea056c90300522424029890b110e06d40f284bb120e0ef41748509051e12dc036849b08c227542a180ad070620440268537012a0fdc0f78901010e1b62056c90700da1184481831f016226e406080c3042210241ad8239034e114405681310682049c19f85fd1145098639e8067102202c2100c3ef0a3e21bc48383bd051e01b423089b9080e069c31b86950c0a1964340867f04f6)) (q (ReplayFast.packedGroup 6 0x64c0cb806080cb03443958af7148a277408883510ec201ac58185f315362a644ba8375090e126c08c81170f822754032899d0192130404c413795f6206438d86090c6e1cac432869708e2309457b89bb0c1a1bdc522850f13ba03e46168c190ec228ec1ae86c9161e2b9c4b340958052025426784cb014504c614489a1038a23da088cc6518322344616806b0ade1f82061c90b0d5223142b4873909f2153432386210d4a1b1c37140a39216231431287b7026502564838909034a0254014890b184a3424481871b0c6e11c40a585a30d2a2194437851f111e24245c48c1114de16f440c872b0b3613c43048afb026e04446708ca1083a030c5438131077a2c3c542835d115a28ec33486650bc633bc522872318f2028c09ec6a9054623145618975090e063a051cc1113ba1aec60880a28187242c48186370b461a4c38d886510de147c077868f0e3e0f3c1f585ed0ca213a406188dd100213542ee86bf0c59025609b890902ee1db4133809514a1028e4ee8c651832234405141378052242c484813d06d231e4684802912161aa446280fb14be1d9c4dd8b8918222d7c53785bd0bde170c2788c65022233846508903083a04dc54380bb01a21cac57b8a450e46143c61289dd19de0d440a9863f14821c1c61687c118320dd409c413d834a240c31b85a30d261c7c35488c501f60ef454280a9115a200443f86690cca2c7209ccb030ec104de014890b12061aa41f5803914ea13a43668528826718c432841319346286c055817b134a2422091ccef083a1d041e541118052044448588b3099e132c2a686af0245044648380291206044430e890902ee04c44a488f7012a1db2098c0291206044430e82670a6102560a4849b0b5202545174123921622cc2a686ad15790446433890b0e3e187445986a9118a185429485a514be03ec3dc87b709d223744af85ed0a2a048c43987950f2e084c41887a50f520b4c09b815912ce1efc38b8110824f05dc236411591ca2b3207cc3510805028e61682f6805300a405188e7099224241ec8944805300a40ec8908818721bc481871b0ed6030a060c15f0266084a014c029014613242508345121100a60148903014613244848345163e241a014c1150146030448180291116224c07d80a88183045405188e51116224c264802912061db414a828305261d9c510894902ea0d3c1ec84a101f6242408984890cde128c091812701f2146c483877501820e7454e88671562115c5118795088a08f415e81870809049e01480a3022a224c264876d052a222c3b380fb042628844a4834f094226c448140c18606204404780c082472c7c48340c39206147c38d89b10185045648480a3099213ea089c3a304de0b2207dc5610dd2259a065c3cf007214ac10740a38146241a05dc28f0ed9019e24385ab000a019a054c51f136206ca051c0a912120d1426180a309520f7a051c0a9121200a405180bb1205031e48185570dd2056a05dc2ef068a130c1de8399150a1aa446283690a3e21bc4d8888f1552010c2e440b98c6e1af2051c0a3121102b6481855302d102a648481d90172131c48483450052240c35488c5018e131c48483450942032c01480b90152131c52f863701761db4141890312120d1458f84a1077a1aa4056848907b2121425184a702ee23143b7895f0e3e225c07d88f7044e023c16685150182164c3f782a5099a1fd4109806f100e2034439887110c62a443e2811514a6259a07dc0a91441032e437857a818f1c6c28f863710de10444f5869709422c7c45689b10cca19a456140c38426155c26f40c1877a0f64263834509121dd425a839d153a115c48a8445152206f445a40bb8d52240c38f83cf0cf20fac3cd8a750bda181427486eb0dca217c43f892b0ce61f1436186cb037e17fc02140b9898e24241a2848908fd02be077886f157d02b60568909098e02bc4fb862b060502be05680291166207449587b50f6e1432056c4c709f62422054c909120600a4054864b077a1c341a2848114b2131c48782d081532424051c4c709f500a6263802881430bec33a406b98f218fa014c909120e13ec00180a10052239c40e89550ffe0c0a014c06b120e0bbc1f388b1086e05e413b834504be00a41e840a1921201ac0508139120d0286271806b898e242403584fa813713ac274854e811b1164190831b058e0b14037842111f20f6c4ed4073903a2c02035c06b0c72000c4838903098e01cc04688c5121214fc263881d077a21dc28f834506062a1403b87bd0c562164439883711260c34425866902b9023617781ba80e7207428f87fb121214144728b0109ba0d1441b88331242113418688a70cda0f6c275406b920e000c4818073098e21dc481851f09ae20dc0358077068a242203bc4a10f7a1d7a039c27b0e222742035c9030e061fec43b851f04aa09ec26b88370a090196670841d13761b5a02ec3d507420e6a02dc6a30466260a014c3b705f900561ea84d8800700a44838461002a0194001832b00b6242415d83a10a6e23fc174855880b7241c16282db054d000e001890b12120d14026c1711215000e0018029002a240c484890702ee1184174804d0272093412088ff091e025455d404d8a3e1c444378641036e019424d855903961cf404a85f5091e19642b6814b03de07ec35888c50535000e48180291212) (q (ReplayFast.packedGroup 6 0x34442986f70a1e1cac51f8a45161e0b7452b8b5f083a33841d08cef0e36182449e80cb0a2601bc2938a870e4a0c7c5418555064e25d403a805518f20e24486838b102a1d844f1824915f602e45348ae480bb0b7426583c50306017200ac03508960aec16e83bd0f5a0dac00a406780ee00a448484cb0742241c4fd8067068e23e41e2406785660322032c63710de0fac29c89bd00d900a6014890680b3147c38d886f0c6e1042014c02901ea093c07a80951a12319402c8029039e304453785bd12062e244ac890b099e019c58780d10e56166c2788a9519c233bc20e806500520704035406595f6147c38d886f0c1218dc208806506ba223c6128ca1147618342f18a450e46277428780a312161d844628c1901f630b408b40a3838200a2036c86f0c6e14e438d83cf0cf2083c0678a4680d731e404a80f5005225642678059039e2a5448180c3015a32846328b89182229bc2de806701a21cac2cd84f1147e2914391850f150e10746778ce11a1201ac612837502720442035c0f50052256402c890b099e02540e78a9519c2240c06180ad01460fbc6508c651712304453785bd00ce0344395859b09e228fc52287230a1e2a1c46280fb121205dc20e8cef0496342428f871b10de18dc2088c251376277407c8c2d18321d845818975090e07a40e481cb0ff227544088069018d019e01481c101ea00a44ac890b012a0164481812701ea00a44ac890b099e092c1228b89012a34246328059039e304453785bd12062a54462846119c203ec20e80c3150e06a44d1806d015a25e42b689671942046437686e70a1e05140338aa704761cac51f8a4500d60d4461289dc80d701ac67781b0824f03bc31b85a30cd619c433388ad0d6a17b2061c90b07d619e4061411996be16f42f785c309e2309437b4117937603e207ac029039a03d208aca910aaa21c456f83a8821b204418140f5805207044848029015a0c0c17882eb0ff102b60568058812b02540e68028818f066431e40959212025426582ef0605025648480951206016401481d712ae132c3fd82ef0efa0ef41b481770152075447c851f0e36155c034810d08f90256485805906d20252031c81d022901660018029039e073448588c500c61ec402c40bb921602ec3134063920e00a40e6890b118a000c0e7881d00c6133c26586270a9a1ed43db829d106a031a031c1c903962044181890880b3242c472881d0c4d00a6014805900c6242c48186ab0e1a239c3258b270b22243c27c854d0da61a92067c51f10de113c30786650cc1018e03180291216000c02c88e700ed018e02c8063120e0da40e140b98df6142a031c063120d0236485863109f101ce54187c080c70bbc1de89090996149202cc0590006018c014890b00e600a403180590172221c04640bb9356186a046c90705de132c48587b112061fec00188770a3e23943be881d00a6248428289090c6e1a3c05d887310fe0af41de80c902ca033c45b808d1152087a064c34307d102ee401887480c7241c03184cb034a2422031c059000600a403184cf00ef242c40e80ba80c731e45c48c1114de16f402c8b4b00c613c415880b915f60c540808a450e46240c014800318ca143c484890b103a342461289dd120e0ef44628ca116a621dc28f8303150a0324483890300b2000c05c890906060bc414782530f9e05ec31c87d107aa20dc03b40c9961e182434786370ffe160443e861906ba250456c812d0856160c67788dd183201ac3e98c2d0f8226741e38263190231b4520812b18721a8c07a872f13761a7c18588a90de608ac5af825b084628540aa83dd081d02ee067867b0181026e04d820e817302e40bc82670996095205cc0590052242c00180b90efa23942ae405b9646016a05cc907017201640018029121624241de80bb0285031e485855d0f0220740608a1909d102ee267855d0f021dec05d40c190ce242c40e855d0ef6049205dc0031216207427585710a9a1edc274829d106a286205cc4cb0555016648380591206031c05d871b017102ee05d80c1121102ae29e83bd042e145432682a500de1d6405581271211031e01480591206164c2c780c71216038c481851f0e361fec472877d059a138434780530152117443e855709aa07e42e040c781762424060c177026102ee483802900b202b648588c50d5203ec48187fb0efa02a41b480648133242c16685a0812b038c481851f0e361aa43fd877d015218dc2ab80c70b46170445e88c30bf501963be89030ff61c6c28f863710de26c403084110b260302030c9030ff61c6c28f8b01015a0b3202cc9070052242c04a841d19de207467089ad07de32845c48c1114de16f44818679150e0ef4030805900c224240bb813080b32bec40c871b0a3e182431b886f0e56219432c84710b36242434a814b09e205dc02c8d0918f23094032828908c213b40e8815712590196587835d07ea178c522872318ca143c08881ab0545018604a89030052242c33c83bd083a33bc40e8ce1135a32845c48c1114de16f45af85ef0d5223142e180fb1212319427880591a1204dc04a89030052242c33c83bd121201646848b8918222d7c53785bd0bde170c2788c650d52231407d8a87083a33bc40e8ce1135a0fbc650871b0a3e18dc4378411184a26ec37b850f18f201941de81a90a1202ec24984bb0982) (ReplayFast.packedGroup 6 0x2b6c08a87ed0c6e18241d2886f159218340238ca114b6246c3ba890b0a520d1c35488c518ca22cc6128ce100da241c0238a5b1216246c2948035118a1aa41d2886f0c6e1ce455588ad01c212cc3f98a750cca1b1c361865c80db2a1c56e8303134a2764608842b01961b540368b5f01f604c44dd89c90dee27742a5815e80db0f741de899f15ea258c08f866306260852023c00110de2b24306803519de17bc63c8907161e2bec15f8adb022a1fb431b8609008e0d1403a8a87113a21ac03689d90eee304406586d5083a07641ec8489128a2d7c23c847b0d522c040318539026203ec4148c2519c227244dd80a902ae287c4ee80cf14e22e2408382a314d220ec06380c301721f0464083c713ca19dc08980fd19fe20bc1c08c650ca501d6023877d10de241c31b80750f621fac262886b0eee251203ac047068a21bc0ec83d90912079c562814d01f6073c53040478efa00044378ac90c1a00d42f78c79120e2c3c57d82bf15b61fb431b8609121616840a086a9118a071c4728539115a31941f7882919c222340ac8c2508c6055c5438b890c0622744ec80cb148a287c2a58047077a05dc092899f15ea022c06984190aaa084408f841302a2083410a8219040e129446d8069062626241388153021601f4062874e808f2d7c07d8117144e26ec4e9824914661f045188154806b2424483803505de0e940cf4035920e0bbc48483a50ae6241c484890b038e1aa444688b302ee33841d2803518223194462800110de2b2430682ef19de17bc63c8afb057e2b6c3048b0f0b422394413882902b2055c5438b890c0604a4096889d1316291437788d1068e152c3e088f906be034c07d8117137602246408a0b13ca048c1c08653184a179a01ac3a712161aa40e38909111a0aec064849f1166011c03a83470069057e2f983510d05038650288e7102d0316062846a813f242c07188e50d5624c402e863307e20cbc48b400792120e9441480e310de239431b859d0a7a226c0ac89bd0a8e1d7445d891709ea1cc4205809f0cba19643628523000e17dc070415b84ca283a0acc86f101e167416682af0aca07820aac35f1902282c6778ce1083a05520abc73312621d2a0aac9e50c0d034e1448a8f01a614c2021c8c50d5215a4021412d9712274c096813082530afc56b812881d303a4072415387aa29fa0a7c567059905162a588d1028717cc3e0814280e701cc5af4143933a043e677841d021d02861a880a0828323942cf412d920a2d7a073c0930542039c072407183ba01c2094c7ed15ee241207cc617051901ce13481c107e601cc1f040a181f228c4050411f927e106a050c0a10259041e57d860917122c3c5af8a691822179c4dd88c708c904160838105152103de3048a26808704a408f80f70e72010a09ec51d14f504ee39c829e82730dc41bc8aa7122a1114277413788a60222054c77d0ff602a2098c8d7161e2bec30489d9144d045e5878afb0c122d7c5348a710a3e1c6c36041158fda165a027c1170fd9007e08a87ec8037051c00f801b0aaa013a05cc0b9014232041df412b8be604aa096c5f3133a043a044c089162d043e4f28677021e044c1e4412b8f821d044ce810f13ca044c3d0411191ee04ea021c0430426187c37140fd81fa04441ac40f998f203e2093cb0d0d6d013e00d801f009d049622f828b06ad0466006843e822f16f40d680d0822b235c57e87d88227340417941119a1228d2087cd090a6503f6684830e81f31be431f40f58a1e18fa067ca6d0df5032e51d85e2818f172c42040c38b9631ba05cca4118dd02b60c48114815705cc48540a3892e242a04ac60b121501de3dc839680e7008c25c406d898e233200cc01901f901ae1be8a87113a0672033c8e100cd00a625d81128013204c004400380d624240018029119a241a030c59300c101ae263800280cf21fc314406580e62672030c5130a6a24f202ac59312750056386890f164d000e485801511ce01540018015005217e448383bd12161eb44b44055802a0154481405d8d16242a02ac90b11ce1c345938591121e023200ac015120d00d647c83c4802b242c00a84cf0052242447282dd06050056014890900ce241c1de805d05ba242c3d68a57002a0a240018b8910de0154014890306d200d40308593015501560358ca118f218dc29c805507de049202ac9031216000c31b85a30d2a0194543851f10de223c38d88650c1a135c0a5860914de16f457d83150e56166c0778d09184a00a448482bb083a33846328cef00aa29141bf8a1f0a1e1bec2f987410a660b2c27285b91a0227944ce87c1049201b433886650cd22c3c09e406d915a17b43c685530b82043c2aa849b0e4901ae437877d0c6e01aa02ec3d705ba132c21d88a5030a0172035c9030a3e1c6c03088ad0a6a0f6a01ac177006a1a74114405594de16f440c872b15f618dc481871b0052178c0ce897509361cb44ea85e910e20b5a00ac0291216242403388c500061aa448382dd077a1eb431283ef00aa005429489030c6e21bc36988de80ab242c03388c500061aa4014890705ba0ef43d686251052209c1f78909093a240c3538a0d0f0a125c14e80291212241c1de821700ba3424632832d184a2e2453785bd1216000c15d89030d4e015448382dd077a1eb452b88c5051e157c4dc87bb058e1844579816e80ab)))) (q (q (ReplayFast.packedGroup 6 0x16c1f7835108022c52004c637000e2a1c00584c712161ec40368060800f00d4003803f120e242400584cf098e05dc485804f0072006c01a8007007e002c2638907121205dc027890b118a1aa42b489670dda0e94004401b87d619e427c400984da1d32003c00b098e242c26584cf0c6e001c1e78679015d001e00080350a46011c34686930036002c26584cf0c6e131c485886f0a7200243be87b1000e215200dcca10016132c263890b0c6e133c437853900fe2e245878afb057e182456b81150fda1a443068c2512120e94632806519c231e44838a7106ba032c52282d5143e152c2f9810f133a1f0412485ef13a6126c04e8649144e2d7c00d8a6506a227741de80ed016a304416e831e806b18dc00584cf098e132c48588c500fa019c6088001161e01c454388d7022a002c26784c70996019401a8907121205dc2e6804f003e2bdc36a83a504da2bbc48588c50d5203ec4bc806f194231e40398c250dee319467084c109760fbc00a8b89148a27741a880f50be6043c0a4809d0ff225744ce80e5014e016409c87c080fb18943db813280e71514484406f92120e9401a826d15de241c00584cf098e132c032890b118a1aa403383bd0efa0e343d885a1093a0fbc2a287fb0d4e02641ed851500de02b418f833d00a501c600584c7121600d448483a5099e132c437853900e20f3c38d851f07d619e43288a470c1e119c332866080e31514484403580ce242400584c71216132c2678afb10de2b2403e8a87113a01c43dc87b113521edc3fe8ca109ee15ec44a82cd0a2e011c07c86650cd219b43a880351712090c17a8072806b30440008b0f057e2b6c08a87ed0c12276406586d50016131c2658c2510de133c0328ce118f2291450f803505462b0c53885af03c501c603e889d150e000457d82bf15b621bc564800b0996133c263890b0a7218240338c1100ca338463c8b0f00c232840388b89048601cc077858d0ea901c608a87ed15f6276406586d5184a21bc5228a1f00e200d2039c909074a027406d4061982200045878afb057e2b6c08a87ed0c12276406586d5113a002c26584cf098e242c4378539184a31940328ce118f21df40718855095e20a443e887f013e134c5c48a4500ea287c07a87c106be043c5058c8100e61c6c0548061141a0b344de854e80e7227448483a518ca00045878a71054620ec5188137164601cc2da407d8016132c263890b099e24241d280890f6e01f409940898016131c4858909074a133c462807d0c4901fe4378a05138a1c2c1c8860f08ce197c332850080fb09a404e867901b500d64ee8c65083a33bc124803480cf002c263890b00ce1ee408e40678016131c48584cf00ce2314312407595f60afc56b87ed13b2032c4378a45049201c6151852914e21b4c46f406d80160e2c08e40678016131c2658a5710de24241d284cf00ca0fbc294849f04d212c436889c3156a1cb448040659216157454a87810ef626f202ec5ef00022c3c543801f11ae2bec4ec86090196002c263890b099e29144e48b8900d60054538404f811611b2021c54b06a2050a01ac83b01ea02842f986a300ca043a005c00b006a0d1448440359212241c0bb800b07b200d41b4848904fa010c52d8481074a09b4027877708fe121403184a7094602944e7807512e61114085872902222042027c907074a262a021c00b039a010c005803504da0d3c026404b8d0a20f40974043920e002c4848a5b078212241d2803504da01b40bb83d90b9a01c418881db11ee039c047804503222a42005c9090016010c52a807c8087241c01a85cd1216071c00584b30d52223446286e70c3e010c484849f14e605d415c83d502a62a4c408400b8016241c1de8a85121101264138829059a16cc1f58aa280170004587807f0bde2d7c005890b0d52241c01a81c7111a231402e890918ca127c45980fb074a33844dd804b11ce23b400a83ef104e20a45388369083a03440278af700ce32843ba8c79018a04fc1aa856b18221b5405588e901ee27243918048809700d44848907074a031c01a8909120e173402580c307a9012e483890b0b42209c4848a7f01862044515890700fe242448581c70d5222342d08827105200d44598369011229fc31785cd02ee0fbc1d288c501f6127c1368811044e024c5498099057a02e408288710b4e03241d285a705822a8c0258799078606e2064c2c10426012c3f18510818f1dd41a1834713e6072406240ab9216239c4768829104e0e44055406791ce192c45786db00ce24c438283f1154103161d28775068e2692061c0350392238a05cc093077a0e9439480e5163e0f6c28a804500de1da4056408980ce239445786a90e72226c53a85470f8a1b2c43e88630bca217203fc90900fb241c01a81770b9a022c3094049984a33bc4ee804880eb273c0528489152101b623b834e80930d442a5812a806b00d402483d9039a25144844049806a073403a4035921601d43548907006a1a3402385170a4618dc1398059109a187c3738239118a2474484807f074a03740248811134a054c04c81850ace01b44b34075806a18dc139884d04b20a54354861f0dce236c37040438d521b9c11c895f0086231414a8967077a03fa036c77d160222b41f7846308320f8201ac0351211011e4378790806b00d42f78c79120e00045878afb057e) (ReplayFast.packedGroup 6 0x2741d2801d077a0e4c034824f010607b40a5848f0c9202d418f402f800624241a18034805b002400182691212133c04e801b00de241c4f482f105bd007e00f89090012033403d8869120e00b41c984cf0af60ef406580c0805b000c004801f1212241c04e863705e2023426789e904d2006a014c269006e0c7c017802d019d007e0048062803b0024001801f003a00e200fc00304ea242404e801d007e0e9431a82b9124a016c483401d9212007400188d30002007c267881f00de07240628906803f207c0e7806d0175007600189090002207c04e805103920e941a1802907aa23dc01f80cf003a133c5638503121200fc00f82690002052404e849b03d6029c01d82b912ee0d842228297052500ee01f8269124900760018909000202741d2881f03920f5410b88d3039e070405582690292126c0f5809700c2159c00e803b0462259a01dc00304d2027401f8924803f09a40008149013a126c0f5801f045e066c2228ab68017000c134803b03820004005803b000624241d2809d0936254c49b814b091e202a005c64101420fbc0058098814300ec483841908c6002c3be80a48077002c483890900b6000c000864104d200ec3be8099014a21bc25883ef121202742568269074a02ac050873301a6052c0a4865b02ba001202cc90707c202d43d3403b80761fa4054400b920e116417780031212126c1d2809d04d2028402c83bd001602d446783e081a7126c01980df0fca01ca015c02b06c501c6038800280470004011404580020112005c00b120503460e0815a819f09a407240cd874a000a01dcac70075016e001805b1215006e000801a819702dc57540c9800207c2063c1cb0c85030e1a189088173124402b407180e2104a05bc35311a502be47c88888003000400140ad8002000a00cc0191215016602c890a809b0134485405d80ba242a055c8c512150126024890a80c7018c485409b8136242a054c9fd1215029658c890a81431c0c485409f9602242a04cc8551215025e078890a812722b44854091931a242a047c53d12150236315890a81131ad448540878fbe242a040c539121501fe273890a80fb13ac485407b903a242a03ac829121501ce24d8900800b052c134809d15460fcc2f083e1032a0014524402b810600aa038c001012e1552030c995121500ee485881d00c100de01b803b01c9011e1348909006a011a037c8e5121501b6462890a80d7073448581cf118a02ea022c2691212011457c406785720a5c1b640658f62242a026c8c509d6186a022c09d003500ae1b3803300f602da004c003120e00244a689088013019426384a1009a002447389fd102e019402688e7008a0f6400089090c6a2a5c1fb87da801300042638465052a019c032804d091609a4250802b0012074c52e856d029621bc456806d08d219944848103061900ae03284c7120e18bc00081cd098e0194026848b07b21284232886f115a118c14186cf1036128c253826900d601bc0158023013a2422037c4c7120e21ac484406d912622642bd406b920e0ef413482eb058a21843c183d306420af44b7842c80cf0194263816c80332d2c5878afb057e182456b877105b20404522801906522e245438a6b0d3d01961a2890880c3242c46285b680b70004134809d0f8e231402d806100c6016a030c147093624dc0f58085039e0704118896700c2159c02e406191ca1ec4313405d89360fbc1668a8d155d016e0008269013a23141de801b028e126c49b81eb039e07040e58231021a204456a8967099e17ac1428217029d016602c800300020274134849b0106093c0e481cb1349016602c80010005016635887330c960164462849b00b60fbc40e88271052000c1bb8931013a051c49b82b50dea07ac4e387f90462085c3d7896680b71ac4399864b00b2016c04e800280b7231435887c71041016613d82691406240a027c6ef0289007e040801e808f1fe449b40238ff2208c10540218ff60eca00ec0210046007424d894e808727740214045921e1d5201cc001121218d440f82b50ff100d648482b50c69007e04381ea803707244fc401996962bf415888d702022c3c57d860913b2049a00ac3150ee200045a5400b874a037a004c48b0121001e26583028003001c00584c70002241c4848177006a00fc027890b118a1aa4136800901aa035c00a83ef0292126c3fc81f70dda259c2b689810b520a54123820b0e2a1b8200ac00b098e242c26784cb118a18943db81328013002c26784c7099601940008909006a01141d2801900120fbc0cc8b068013002c26784c70996242c46286250f6e04ca000c001161e001c54388d7022a007c44e80350a46241c484800b099e131c265806502ee31946708c7912162bec02386090c6e21bc4ec86910d1a032c612860d0012328400d88df01de035406b80d9029600e42f7805d002a0dfc50f8b890a9617cc087899d0f82092403a89d309d204c410b849b0ff207dc5af8205131100e631b800b099e131c26580af019a023200dc0091942000401a8523008e1a34348860d0016131c48584cb184a2c3c0038a87003e235c57d89d90c12032c4378637022a22746328909099e01946708c79098212ec538806b16360dfc50f854b0be6043c4ce87c104920a8c5c4824f04861aac385849b013a192432b8ab50236042436981f70a9a)) (q (ReplayFast.packedGroup 5 0x5c0e480ae8067000c002890905ca132c2928045000624241d7809d000a09a4008804101d500be25f82930a0500b648489070032000c48d84cb000900a60048092801700240054027801201ba011c00901550086004809e803f002404b401d8012021a00cc00900c9005600484ac801f00243134005920e0074437802d001e1df431b8857000a19fc34086710af62424056849b00060274017800902060c3432c814b123e271c3fc8217011227fa002c0090006003c016877d003a21bc2bd826900ea18dc040885710fa21fc23183ef121202b424d809d074a040c002859d113601244158547002a070420c8018802b02ac39c804d00fa158c09d86dd0cca07f432c82090342245a002c00f005a1df400e886f0af624240018103015a00bc1d2809d007209a403a863710ae118c1f7849b077a005402d8005039e072c3fc8811042e01a400f80771215007e01480b113fe0c7c02c8211124a008406f822b0082159c01f8a7c800b00b43be801d10de15ec484800302060e9413480750c6e020442b80ad013a24dc0a5830d0d1a19a4332866d000a00cc52b87fb141a0f6c04d804a800b0074437802d0efa18dc42b89090006040c0568269126e052c186866d0cca19a409e809d0936032405583a501021bc403f86df0ac201f402a80048033023c405401584d2070420c899f00ad003e0078015000604744378635057a00bc484849b013a0e940008269008e040c3fc8ab5005616fc3ca87fc801f000c00a8909001a003c56a4015805e007c484849b000602741d2802d003a0d1405b834704d200e40118811042e21bc08180ab00b6005460882bb11ea010447880cf017e01e44b0863706120204223807d0ae2028c1f78567007e063455a851911fa292c29d812108ae0cca00ac637003a2bec15f803700022d2c1588551171213c400f802d1212000c1d2809d093600bc1a280b7068e09a40118039102200ec5af805b0156040c437821718f232846708c65010201f404a857101460fbc2b38027002a00fc0c6865714ca2a9c0a58c2500862bec15f800116960ac400c8a4502fa28b402f88f300e5010e50f8042804f000c134800112120e9400f801d03da052c32b865b0412068c01f80db0dfa009c393825d079a0a542a081fd0db9005600e8afb057e2d2c158855109e2000c484809d074a3284016801f19c23194538803301a60c5400a82a903be04045b98a4513a6013a01fc5ad0b7500ee4378217000618dc0e08081019215c40ff8203040e0fbc2208ad1081a009c26084bb0236033a01bc9090006027401b803984d2006a01bc909005e0d1c1058811000609a400089090936) (q (ReplayFast.packedGroup 4 0x260138909120e000c04e8269003600240018007001600040e0809d04d217c410e801b09360e943be8227102200340038003044e0e940058019000202743be81c104d2203c2c5800500560d0c057400d933e12cc48283bd13ce0e2c26084bb00520ae4033836d08c602cc1984009800e000c00584b3120a022c1c5838d0042002404840078006001c016800104d2008c484809d001a009c24d8083010a073c035800f028e0c5c18e800900b9003600180051212132c1d28ae9120d001e0018007018600d2003c003002e0f84484809d074a033c00280070016004c32484cb003e0044017800d030a0be401282110456005400184cb04d2061412b8907077a0c7c00e854900a500be00183a5013a082c1ea87d7018e03cc1cd401d804600740c5856d0269005600181cf002a02ba003c0051212007c0038906803f00141778906802f005c0018909000a00b401183a5099600cc0e481cb00d6007c1d882b911e218d41b78373017a030c1ea83ff11f210d4017800b034a241a019c003000a132c1348033000a132c484800b034a241a019c01304aa06140198906805f1a6c01789ee8067000c002890905de054a00bc4cf1212001401381a5120d00460018909075e027400282690066002c00b8011008203a434d4017808a000a009c0030026) (ReplayFast.packedGroup 2 0x120e0014484800300120bbc26581190012000c003800b058a0bbc265839f024a1a640e0826900020f5c3bc820b11f20b8c22a80d10171002e0048003000e132c13482ef073e049413c845907ae104c0388415082e1e2408d822304fe0ab401e803109fd))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x840009060000080a00000000000000000a0084000000820000084000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x840009060000080a00000000000000000a0084000000820000084000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x840009060000080a00000000000000000a0084000000820000084000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 31, 53, 59, 86, 91, 101, 103, 173, 175, 183, 205, 206, 212, 215, 230, 235] 0x840009060000080a00000000000000000a0084000000820000084000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 106 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
