import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x140e7a284)) (leaf 0x17a2b4558a5)) (.fork (leaf 0xe615429813) (leaf 0x1f23dc738d7))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e2344678cd)) (.fork (leaf 0x1021e43b875) (leaf 0xdbdb035e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x152874)) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1ce1bc33863) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1d239c718c7)) (.fork (leaf 0x1722644a889) (leaf 0x10d613266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1596ab292)) (leaf 0x16e2cc53897)) (.fork (leaf 0xba16c2681d) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x19a2b44688b) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x19e3346584b)) (.fork (leaf 0x1de1bc3582f) (leaf 0x11d80a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13b846)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x14be9028a)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x102159) (leaf 0x1f63cc758bb))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1021fc3b86f) (leaf 0xe6dc6250)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x2bf)) (leaf 0x19a31461845)) (.fork (leaf 0x1d61ac3184b) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1de3b47586b)) (.fork (leaf 0x17a2744a81d) (leaf 0x117e2826c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1656c3298)) (leaf 0x17e2f45d83b)) (.fork (leaf 0xe619431843) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x16626c49883) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1da3344684d)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xcd593242))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1f63dc79873)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13f8ce)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 41 3 (by decide))⟩,(up h 86 [85, 82, 94] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 48 3 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 44 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(bitC h 43 0 0 (by decide)),(up h 125 [121, 117, 93] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(start h 7 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(inc h 51 6 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x145e84506)) (leaf 0x1622b454831)) (.fork (leaf 0x1aa15422815) (leaf 0x2023e47a8d9))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xe0dba372)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x185703604)) (leaf 0x202304588a1)) (.fork (leaf 0x1d21c434865) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x17627c4d893) (leaf 0x111e1c436))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x14b866)) (leaf 0x1822e45b839)) (.fork (leaf 0x10aa13) (leaf 0xea1541a815))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1f23646a8c9)) (.fork (leaf 0x11318f) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x19a32c6288d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11f88e))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x2023c4778b1)) (.fork (leaf 0x1422744c821) (leaf 0x12f65727a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x14785e)) (leaf 0x16a2cc4a835)) (.fork (leaf 0x1b616c2981b) (leaf 0x20238460881))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x19226444809) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ce35c63847)) (.fork (leaf 0xfa1b42682d) (leaf 0xb5563234))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1d638c6586b)) (.fork (leaf 0x1be2fc5089f) (leaf 0x11fe38270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x14f86e)) (leaf 0x1f62ec5583b)) (.fork (leaf 0xda19422825) (leaf 0x20230440841))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1be35c6789f)) (.fork (leaf 0x114195) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1de33c6588f)) (.fork (leaf 0x1ea1d432855) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1d22a453889) (leaf 0x13ae6e4da)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 42 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(prev h 60 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x142e7e4fa)) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0x1aa15429815) (leaf 0x1fe3dc738b7))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1e234466891)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xdedb624c)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x154878)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xe21a433865) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x17627c4e89b) (leaf 0x10fe18268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x15d6b3294)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xc217c2d81f) (leaf 0x19222424809))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1c23646b899)) (.fork (leaf 0x13e2444788b) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1d636c678cb)) (.fork (leaf 0x108a0f) (leaf 0x11e88c))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1822844f89d) (leaf 0x13c8c8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x14685c)) (leaf 0x16e2cc51833)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x2023f47a8dd))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ea3646a855)) (.fork (leaf 0x18622c41803) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ce324638c3)) (.fork (leaf 0xda1ac3282d) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1f63bc758cb)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x11be3026e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x168eca592)) (leaf 0x17e2ec5983b)) (.fork (leaf 0xe61ac31823) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1aa25449815) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1a233c6588f)) (.fork (leaf 0x1ea1d439865) (leaf 0xd159b244))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1e638c59873)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13866927e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(prev h 41 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(inc h 49 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 89 [91, 81, 25] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(prev h 52 6 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x148e8a288)) (leaf 0x10e1b1)) (.fork (leaf 0xc21642a819) (leaf 0x1fa3ec798bb))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e635c69893)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xe3dc037e)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x18c7112ae)) (leaf 0x1c631c61883)) (.fork (leaf 0x1d61b435863) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1f23a4738a9)) (.fork (leaf 0x17a2744d895) (leaf 0x114e22442))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1626bd296)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xd619c32863) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1f63746d85b)) (.fork (leaf 0x16228448889) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1da3446688d)) (.fork (leaf 0x1e61cc31833) (leaf 0x120890))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1f63d4798d3)) (.fork (leaf 0x15629c51883) (leaf 0x13365f4bc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1488e0)) (leaf 0x1ea2e45a835)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x6704e))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ee3646b897)) (.fork (leaf 0x19623c45883) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1b234464889)) (.fork (leaf 0xe21bc3382f) (leaf 0xb956b236))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13a844))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1736df2a0)) (leaf 0x17a2ec5689d)) (.fork (leaf 0xee1bc34867) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1ee1dc39867) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1762b4558a3) (leaf 0x13de74282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(inc h 43 5 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(prev h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(inc h 62 7 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(inc h 50 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(filled h 38 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(inc h 55 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x141e7c4f6)) (leaf 0x1da2f4588ad)) (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x1ee3cc738d7))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e2344668c9)) (.fork (leaf 0x1021e43a869) (leaf 0xdcdb2362)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x153876)) (leaf 0x1141bd)) (.fork (leaf 0x1ce19c31827) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1d239c638a7)) (.fork (leaf 0x1b22e44c889) (leaf 0x10e615266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x15aeae292)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xfa1742a84d) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19a2b44e88d) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1b63346588b)) (.fork (leaf 0x1de1bc2782f) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x12964b276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x14ce9228a)) (leaf 0x1762dc598a3)) (.fork (leaf 0xbe1742d81b) (leaf 0x1f63ac6d87b))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1021fc2f83f) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x10f1c5)) (.fork (leaf 0xe21b435865) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f63b47586b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1378be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x14d86a)) (leaf 0x17a2ec5583b)) (.fork (leaf 0xd619c31823) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1aa2644a893) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfa1d439855) (leaf 0xcf597242))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1f63cc69873)) (.fork (leaf 0x10e1a5) (leaf 0x13766727e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(prev h 41 5 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(pinD h 58 0 (by decide))⟩,(bitC h 29 1 3 (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 48 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 44 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 45 [46, 47, 13] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1448d8)) (leaf 0x1622b448831)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x2023e46c8b9))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1f61ec3985b) (leaf 0xe2dbe37a)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x188f0a2ac)) (leaf 0x1a631461883)) (.fork (leaf 0x1d21a432849) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x113e2043e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1616bb296)) (leaf 0x1722dc4c839)) (.fork (leaf 0x1021842e859) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x10e1d9)) (.fork (leaf 0x1a224447889) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1a23346288d)) (.fork (leaf 0x1e61dc39853) (leaf 0xc758730c))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x2023c4748b1)) (.fork (leaf 0x14e29451883) (leaf 0x13165b27a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x15369f28e)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x87))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x15623445883) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1d232463889)) (.fork (leaf 0x10a16d) (leaf 0x11b806))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1be27c4d88f) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1706d929e)) (leaf 0x1822f45d89d)) (.fork (leaf 0x390360680ca18822024) (leaf 0xde19c27847))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x2023846e8d9)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1de33c6384f)) (.fork (leaf 0xf21dc33837) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1722c454889) (leaf 0x13be704de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 61 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 50 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(inc h 46 5 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(forced h 2 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 54 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x144e82502)) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0xb215422815) (leaf 0x1ee39c5b877))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ae354698c3)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xdfdb836e)))) (.fork (.fork (.fork (.fork (leaf 0x104121) (leaf 0x15587a)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1d21a433865) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ce31c53867)) (.fork (leaf 0x1b62744d893) (leaf 0x110e1a432))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x15e6b5294)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xfe17c2d81f) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1f23646b899)) (.fork (leaf 0x13e23c4580f) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1d636c6588b)) (.fork (leaf 0x1021c436869) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1822844f891) (leaf 0x12d653278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x14f69752c)) (leaf 0x1e62ec59893)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x2023fc60881))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea35462855)) (.fork (leaf 0x13224444809) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ae33c638c3)) (.fork (leaf 0xe21b43282d) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1de3ac6586b)) (.fork (leaf 0x17e2844f897) (leaf 0x11de34270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x14e8ec)) (leaf 0x1762cc5583b)) (.fork (leaf 0xea1b432863) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1be3446788f)) (.fork (leaf 0xf21d42a835) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x10d1a7) (leaf 0x139e6c280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(prev h 42 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 1 (by decide)),(pinD h 60 0 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 49 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(prev h 45 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x149e8c288)) (leaf 0x16e2d459893)) (.fork (leaf 0xf21642a819) (leaf 0x1fe3ec798bb))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1b235469895)) (.fork (leaf 0x1021f43685d) (leaf 0x1288a0)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x2b7)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d61ec3786b) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x17a2844e895) (leaf 0x1368bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x1646c1298)) (leaf 0x3703e0600b91682a04c038)) (.fork (leaf 0xe61ac32863) (leaf 0xda19416825))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1f636c6585b)) (.fork (leaf 0x12e25449883) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ba3346284d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x1c62cc51883) (leaf 0x1346614c0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1576a7290)) (leaf 0x1ea2d452835)) (.fork (leaf 0xba16c2a84d) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x15a2444688b) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x19e334658c3)) (.fork (leaf 0xfe1bc3584f) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x17e27c4781f) (leaf 0x125643484))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x176ee62a2)) (leaf 0x1822f45689d)) (.fork (leaf 0x1ce1dc34867) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1e639c718c3)) (.fork (leaf 0x1422644b889) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x2ec3d83c0770e41982b036) (leaf 0x12581a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1141f5)) (.fork (leaf 0x1d62b45588b) (leaf 0x13f677282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 43 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(start h 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(inc h 51 4 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 47 6 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 56 6 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 59 [60, 57, 51, 43, 27, 123] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x14167b4f4)) (leaf 0x17a2c4568a5)) (.fork (leaf 0xe616c29813) (leaf 0x1fe3dc798d7))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1a233c66851)) (.fork (leaf 0x1021e43b859) (leaf 0xdc5b1360)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x17a6ed2a4)) (leaf 0x3783f0600bd1742d05603c)) (.fork (leaf 0xce18c23827) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1722844c889) (leaf 0x10de14266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x159eac556)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xfa1742d81d) (leaf 0x12620c09803))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1c23646b8d5)) (.fork (leaf 0x19a2744888d) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1d6334658c3)) (.fork (leaf 0x1de1bc3382f) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1da3ac6686d)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x128649276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x14c69128a)) (leaf 0x1e62d4598a3)) (.fork (leaf 0x10c159) (leaf 0x1f63cc6d8bb))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1021fc3b83f) (leaf 0xe75c738c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1aa33462845)) (.fork (leaf 0x1d61ac2582b) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x118e2a26c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x165ec4298)) (leaf 0x1f62f45d8b3)) (.fork (leaf 0xe61ac33863) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1c23746a8cd)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xf21d439835) (leaf 0xce595242))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1f63cc71873)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x136e6627e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(prev h 41 4 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(inc h 57 6 (by decide))⟩,(low h 94 [93, 96, 90, 86, 126, 30] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(prev h 48 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 44 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(bitC h 43 0 5 (by decide)),(up h 125 [121, 109, 93] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 51 7 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x146685508)) (leaf 0x1822c456831)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x2023e4748d9))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1e635469893)) (.fork (leaf 0xf61cc3583b) (leaf 0xe25bd24e)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1568fc)) (leaf 0x18e31461883)) (.fork (leaf 0xf21a432829) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x17627c4d88b) (leaf 0x11361f26a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x160eba296)) (leaf 0x1722dc54839)) (.fork (leaf 0x1021842f859) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1b23544c859)) (.fork (leaf 0x14224447889) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x19a32c4684d)) (.fork (leaf 0x1e61d439853) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x2023c4768d1)) (.fork (leaf 0x1c22844e891) (leaf 0x13065927a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x15269d28e)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x85))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x11e23445883) (leaf 0xee5d53a8)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1a232463889)) (.fork (leaf 0x10316d) (leaf 0xb6565234))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1be2844f81f) (leaf 0x1398c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x16f6d729e)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xda19426845))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1be35c4f85f)) (.fork (leaf 0x13e2644b893) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1be33c6384f)) (.fork (leaf 0xf21dc39867) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1722a452889) (leaf 0x13b66f4dc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 42 7 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 50 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 46 3 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(forced h 1 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(bitC h 53 0 1 (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 54 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x144681286)) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0xea1742c855) (leaf 0x1ee39c6b8b7))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1a233448851)) (.fork (leaf 0xfa1ec3983b) (leaf 0xdf5b736c)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780e018) (leaf 0x1816fb2a8)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xd219c32849) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1de39c63867)) (.fork (leaf 0x13e2744d81b) (leaf 0x110619430))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x15deb4294)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xbe16c2781f) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1f23646b8c9)) (.fork (leaf 0x19e27c4888f) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1d633c6584b)) (.fork (leaf 0x1021c43786d) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x14227c4e821) (leaf 0x12c651278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x14ee9628c)) (leaf 0x1e62dc59833)) (.fork (leaf 0xf617c2d853) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1ea3746a855)) (.fork (leaf 0x18624c41803) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ce33c648c7)) (.fork (leaf 0xda1ac2682d) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x107147) (leaf 0x1f63bc7586b)) (.fork (leaf 0x14227c4d897) (leaf 0x138840))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1696cb594)) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xd219431845) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1aa2744c895) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1a233c6388f)) (.fork (leaf 0xf21d432855) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ce2dc53827) (leaf 0x140850)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 42 3 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 42 [44, 46, 58] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 14, 12, 32, 48, 80] (by decide)),(inc h 59 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(inc h 49 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(inc h 45 3 (by decide))⟩,(up h 89 [91, 121, 25] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(prev h 52 7 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x14968b288)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xf21642a849) (leaf 0x1fa3ec758bb))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1e636c698c3)) (.fork (leaf 0x104a07) (leaf 0xe45c1380)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x2b3)) (leaf 0x1c632c61883)) (.fork (leaf 0x1d61b43582b) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1d239c64869)) (.fork (leaf 0x17a2744d81d) (leaf 0x115623444))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x14c868)) (leaf 0x1f22e45a899)) (.fork (leaf 0xce19431843) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1f636c6985b)) (.fork (leaf 0x1a22c448889) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1a23344684d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xca58d240))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1f63d479873)) (.fork (leaf 0x1c629c51883) (leaf 0x133e604be)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1566a5290)) (leaf 0x1ea2d452895)) (.fork (leaf 0xc21742d84d) (leaf 0x79072))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ae34c63897)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xf25dd256)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1d236464889)) (.fork (leaf 0xde1ac3384f) (leaf 0xba56d236))) (.fork (.fork (leaf 0xb613425843) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x17e27c4b81f) (leaf 0x124e42274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x151872)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xee1a433847) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1d639c718a3)) (.fork (leaf 0x1ae27c4b817) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfe1dc33837) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1ea3545a875)) (.fork (leaf 0x1762b45588b) (leaf 0x13e675282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 43 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(start h 1 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(inc h 47 4 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(filled h 56 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x14267d4f8)) (leaf 0x1da2f45682d)) (.fork (leaf 0xb215429815) (leaf 0x1ee3cc6b8b7))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1c234466891)) (.fork (leaf 0x1021e434839) (leaf 0xdd5b3364)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x17def42a6)) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1ce19c23827) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ce38c638a7)) (.fork (leaf 0x13e2744d893) (leaf 0x134838))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x14a8e4)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1ba1742a81d) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x10b139) (leaf 0x1b235c6a859)) (.fork (leaf 0x19a2744680d) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1d63346584b)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x1e23bc758cf)) (.fork (leaf 0x14227c4e899) (leaf 0x12a64d276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x14d69328a)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xf61742d84b) (leaf 0x10ea1b))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1b235462855)) (.fork (leaf 0x12622c41803) (leaf 0x1298a2)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1181c5)) (.fork (leaf 0xfa1b435865) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1da3ac5586b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x11ae2e26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1686c9590)) (leaf 0x1f62f45d83b)) (.fork (leaf 0xe619c31823) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ba3546685d)) (.fork (leaf 0x1aa2744a893) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xea1cc32855) (leaf 0x122894))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1e638c698b3)) (.fork (leaf 0x16e2a4538a3) (leaf 0x137e6827e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(prev h 41 6 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨(up h 42 [41, 44, 10] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(inc h 58 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(pinD h 49 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(bitC h 27 0 5 (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 44 7 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 45 [46, 37, 61] (by decide)),(conC h 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(prev h 52 5 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x148689288)) (leaf 0x3603c0600b115c2a048030)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1fa3ec798eb))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1b635c69853)) (.fork (leaf 0x1f61ec3585b) (leaf 0xe35bf37c)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1578fe)) (leaf 0x19631c61883)) (.fork (leaf 0xf61bc3686b) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1e23a473869)) (.fork (leaf 0x1b627c4d81b) (leaf 0x114621440))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x161ebc296)) (leaf 0x1822e45a8a9)) (.fork (leaf 0x1021842c821) (leaf 0xbe16c0f81b))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1be3746d85b)) (.fork (leaf 0x16224446889) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1da374688cd)) (.fork (leaf 0x1e61ec39833) (leaf 0xc8589310))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16629451883) (leaf 0x132e5e27c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1546a128e)) (leaf 0x1ea2e45a895)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x5702e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1be3646b8d3)) (.fork (leaf 0x13623c45883) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1b232462889)) (.fork (leaf 0xe21bc3582f) (leaf 0xb8569236))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x17e27c4d81f) (leaf 0x122e3e272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1508f0)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x2023846c8a1)) (.fork (leaf 0x16e27c4b893) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1de37c6784f)) (.fork (leaf 0xfe1dc39837) (leaf 0x124898))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1d22e454889) (leaf 0x1418d2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 43 4 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(prev h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(inc h 50 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 46 7 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(filled h 22 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x145683504)) (leaf 0x1822c4568a9)) (.fork (leaf 0xba15422815) (leaf 0x2023e47b8b9))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ae35469893)) (.fork (leaf 0xfe1ec3585b) (leaf 0xe05b9370)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x184f022aa)) (leaf 0x2023045f8b9)) (.fork (leaf 0xe21a432849) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1b62744d88b) (leaf 0x11161b434))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x15eeb6294)) (leaf 0x1822e45b8a9)) (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1b235c4c859)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1a23346588d)) (.fork (leaf 0x1021c436831) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x114a27)) (.fork (leaf 0x1822844e899) (leaf 0x13d84a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x15069928c)) (leaf 0x16a2cc52895)) (.fork (leaf 0xb614c2581b) (leaf 0x2023c470881))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3544a855)) (.fork (leaf 0x19224444809) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ce35c638c3)) (.fork (leaf 0xfa1b43282d) (leaf 0xb4561234))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1be2844f88f) (leaf 0x11ee36270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x16c6d129c)) (leaf 0x1f62ec5983b)) (.fork (leaf 0xca18c22825) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x19e32c6388f)) (.fork (leaf 0xfa1d432835) (leaf 0x123896))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1622a453889) (leaf 0x13a66d4d8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(prev h 42 5 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 42 [46, 34, 10] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(inc h 60 6 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(inc h 49 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(inc h 45 6 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(inc h 53 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1458da)) (leaf 0x1762d4598a3)) (.fork (leaf 0x1b21642a819) (leaf 0x1fe3ec758bb))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1aa34c62855)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xe65c5250)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x2bb)) (leaf 0x1aa324628c3)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1ba2f45089d) (leaf 0x11762726c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x164ec2298)) (leaf 0x17e2f45d8ab)) (.fork (leaf 0xd619431823) (leaf 0xea1941a825))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1a625449883) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x19a3144684d)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x121812))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1ea3cc59873)) (.fork (leaf 0x15a2a4528a3) (leaf 0x134e624c2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x149862)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xba16c2a81d) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x15a2744688b) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1d633c668cb)) (.fork (leaf 0xde1ac2782f) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1776e72a2)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1ce1a433847) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1b22644b889) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1a233c668c9)) (.fork (leaf 0x105177) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1d62ec5588b) (leaf 0x142854)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 44 [42, 12, 108] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(start h 5 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(inc h 51 5 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(pinD h 48 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(inc h 56 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x14167b284)) (leaf 0x17a2b45582d)) (.fork (leaf 0xe616c29843) (leaf 0x1fe3dc798e7))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1a233c66891)) (.fork (leaf 0x1021e43b869) (leaf 0xdc5b124a)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1528f4)) (leaf 0x17a2b44e83d)) (.fork (leaf 0xee19c31847) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1d239c718a7)) (.fork (leaf 0x1b22644a889) (leaf 0x10d613424))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x159eac292)) (leaf 0x16e29c4b837)) (.fork (leaf 0x1ba1742d84d) (leaf 0x11620c05803))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x15a2744888d) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b6334658c3)) (.fork (leaf 0xde19c2782f) (leaf 0x11d88a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13b8c6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x14be9051e)) (leaf 0x1762d459833)) (.fork (leaf 0x108159) (leaf 0x1f63cc7587b))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1021fc3b85f) (leaf 0xe75c7250)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x63e)) (leaf 0x1aa334648c5)) (.fork (leaf 0x1d61ac3182b) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x103145) (leaf 0x1f63b4758e3)) (.fork (leaf 0x17a2744681d) (leaf 0x11862926c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1656c3584)) (leaf 0x17a2ec598ab)) (.fork (leaf 0xe619431823) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1a62cc49883) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xf21d439865) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13666527e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 41 4 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 48 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(prev h 44 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(bitC h 43 0 3 (by decide)),(up h 125 [121, 117, 61] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(finish h)⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(prev h 51 6 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x146685286)) (leaf 0x1822c456891)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x2023e47a8b9))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1e6354698c3)) (.fork (leaf 0xf61cc3585b) (leaf 0x12781e)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x15687c)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xf21a432849) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1b627c4d893) (leaf 0x1358ba))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1606b9296)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x10c15f) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1b235464859)) (.fork (leaf 0x12223c46889) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ba3346584d)) (.fork (leaf 0x1e61ec3a873) (leaf 0xc658523e))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x2023c4768e9)) (.fork (leaf 0x1822844e891) (leaf 0x12fe5827a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1478de)) (leaf 0x17a2e45a895)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x5))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1922a444809) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x19231c62889)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1d638c5586b)) (.fork (leaf 0x17e2844f81f) (leaf 0x139842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x14f8ee)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xba15426845))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x117195) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x19e32c4784f)) (.fork (leaf 0x1ea1d432835) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1622a452889) (leaf 0x13b66f280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 42 7 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(pinD h 61 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(inc h 50 3 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(forced h 1 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x143856)) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0xba1642a845) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1e234466851)) (.fork (leaf 0xfa1ec3985b) (leaf 0xdf5b724c)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780e010) (leaf 0x1548f8)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xf21a433865) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1de39c638a7)) (.fork (leaf 0x1b627c4e89b) (leaf 0x110619268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x15d6b3564)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xfe17c2d84f) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1c23646b859)) (.fork (leaf 0x19e2444788b) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1d633c6588b)) (.fork (leaf 0x10c16f) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1c22844f89d) (leaf 0x12be50278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03803405004) (leaf 0x1468dc)) (leaf 0x1e62dc59893)) (.fork (leaf 0x1b61742d81b) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1b23544a855)) (.fork (leaf 0x14624c41803) (leaf 0xea5cd252)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ae33c648c7)) (.fork (leaf 0xfa1b43584d) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x104147) (leaf 0x1f63bc758ab)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x11c63126e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1696cb29a)) (leaf 0x17e2ec5583b)) (.fork (leaf 0xda1a432863) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x16a2744c895) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de344678c7)) (.fork (leaf 0xea1cc2a835) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1e634c59873)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1386694d0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 42 0 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 42 [44, 46, 34] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 14, 8, 32, 48, 80] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(prev h 49 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 2, 14, 22, 38, 70] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 52 7 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x148e8a512)) (leaf 0x1101b1)) (.fork (leaf 0x1b21842c855) (leaf 0x1fa3ec758db))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e635c69853)) (.fork (leaf 0x102a03) (leaf 0xe45c124e)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x18ff1862e)) (leaf 0x1a632c61883)) (.fork (leaf 0x1d61b43584b) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f23a473869)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x11562326a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1626bd578)) (leaf 0x1722d454839)) (.fork (leaf 0xe619c32863) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1a228448889) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1da3446684d)) (.fork (leaf 0x1e61cc29833) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1f63d4798b3)) (.fork (leaf 0x16629c51883) (leaf 0x133e6027c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x155ea4290)) (leaf 0x1ea2f45a835)) (.fork (leaf 0xc21742d855) (leaf 0x6a054))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1be35c698c7)) (.fork (leaf 0x15626c45883) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1d234464889)) (.fork (leaf 0xe21bc2782f) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x13e25c4781f) (leaf 0x13a8c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x173ee02a0)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1ce1bc34867) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1d639c718c3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1ee1dc39837) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1d62b4558a3) (leaf 0x13de744e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(prev h 43 5 (by decide))⟩,(bitC h 23 1 1 (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(prev h 63 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(prev h 50 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(inc h 47 3 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(filled h 41 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(inc h 55 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x14267d284)) (leaf 0x17a2b45282d)) (.fork (leaf 0x108153) (leaf 0x1ee3cc738b7))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1a233464851)) (.fork (leaf 0x1021e434859) (leaf 0xdd5b324a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1538f6)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1ce1dc33847) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1d239c53867)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x10e615428))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x15b6af292)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xba1542681d) (leaf 0x12222408809))) (.fork (.fork (leaf 0x102139) (leaf 0x1b235c6a899)) (.fork (leaf 0x15a2744680d) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1d63346588b)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1e23bc758e7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x129e4c276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x14ce92522)) (leaf 0x1762dc59893)) (.fork (leaf 0xf61742d853) (leaf 0x1f63ac5d87b))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1b235462895)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x129822)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1131c5)) (.fork (leaf 0xe21b43584d) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1da3ac6586b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x11a62d26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1686c929a)) (leaf 0x1f62f45d89b)) (.fork (leaf 0xe619c31843) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ba3546689d)) (.fork (leaf 0x16a2744a893) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xfa1d439835) (leaf 0x122814))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1f63cc59873)) (.fork (leaf 0x1131a5) (leaf 0x1376674cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 41 6 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩,⟨(bitC h 40 0 3 (by decide)),(up h 123 [121, 115, 91] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 48 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(prev h 44 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(inc h 52 5 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x147e88288)) (leaf 0x1e22c456831)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1b635c69893)) (.fork (leaf 0xf61ac2d83b) (leaf 0xe35bf24e)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x15787e)) (leaf 0x1c631461883)) (.fork (leaf 0x1d21a432829) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1e23a4738a9)) (.fork (leaf 0x17627c4d81b) (leaf 0x11462126a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1616bb574)) (leaf 0x1f22e45b839)) (.fork (leaf 0x1021842c851) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1101d9)) (.fork (leaf 0x14224446889) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1a23346284d)) (.fork (leaf 0x1e61ec39853) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x2023c4688b1)) (.fork (leaf 0x15629451883) (leaf 0x13e84c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x153ea028e)) (leaf 0x1722d452835)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x5602c))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x19623445883) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1a232462889)) (.fork (leaf 0xe21bc3584f) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1d632c5586b)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x12263d272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x150870)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x2023846c8d1)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x19e31c4784f)) (.fork (leaf 0xfe1dc39867) (leaf 0x124818))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1d22c454889) (leaf 0x141852)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 43 3 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(prev h 50 5 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 46 6 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(filled h 21 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x145683286)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0x1aa1642a815) (leaf 0x1ee35c5b877))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfe1ec3986b) (leaf 0xe05b924c)))) (.fork (.fork (.fork (.fork (leaf 0x10b121) (leaf 0x1558fa)) (leaf 0x118a2f)) (.fork (leaf 0xe21a433849) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1762744d88b) (leaf 0x11161b268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x15e6b5568)) (leaf 0x1722dc5a839)) (.fork (leaf 0xfe17c2781f) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1f23646b859)) (.fork (leaf 0x19e27c4780f) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1ba344668cb)) (.fork (leaf 0x1021c436851) (leaf 0xc4581300))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1de39c6786f)) (.fork (leaf 0x1c22844f891) (leaf 0x12de54278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x14fe9828c)) (leaf 0x17a2d4598a5)) (.fork (leaf 0xf616c2984b) (leaf 0x2023e470881))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1aa3144a855)) (.fork (leaf 0x15224444809) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ce33c638c3)) (.fork (leaf 0xfa1b43284d) (leaf 0x11a804))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1de3ac5586b)) (.fork (leaf 0x17e2844f88f) (leaf 0x11e635270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x16bed029c)) (leaf 0x1f62ec5989b)) (.fork (leaf 0xda19431845) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1be36c6789f)) (.fork (leaf 0x1aa2744a815) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1de3446788f)) (.fork (leaf 0xfa1d432855) (leaf 0x123816))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15229c52889) (leaf 0x13a66d280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(inc h 42 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 5 (by decide)),(pinD h 60 1 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(prev h 49 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(inc h 45 5 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 53 5 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x149e8c516)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x1b21e42c855) (leaf 0x1fe3ec758db))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1aa34c62895)) (.fork (leaf 0x1021f43683d) (leaf 0xe5dc4250)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x2b9)) (leaf 0x19a324628c3)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1101e9)) (.fork (leaf 0x17a2844e88d) (leaf 0x116e2626c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1646c1580)) (leaf 0x1101b9)) (.fork (leaf 0xd619431843) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f636c4d85b)) (.fork (leaf 0x16625449883) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1da3346288d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x134e6227c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x157ea8290)) (leaf 0x1ea2d44a835)) (.fork (leaf 0xfa1742d855) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x19a2444688b) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1b633c668cb)) (.fork (leaf 0xfe1bc3582f) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1be27c4781f) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x176ee65ca)) (leaf 0x17a2d45689d)) (.fork (leaf 0xd219c23827) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1e639c718a3)) (.fork (leaf 0x1722644b889) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x104177) (leaf 0x12589a))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1d62ec558a3) (leaf 0x13f6774ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(prev h 43 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(start h 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(prev h 51 4 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 47 7 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(prev h 56 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x141e7c284)) (leaf 0x1da2c4568a5)) (.fork (leaf 0x1a61cc2d853) (leaf 0x1fe3dc798b7))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1c2344668c9)) (.fork (leaf 0x1021e43b839) (leaf 0xdcdb224a)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x17aeee2a4)) (leaf 0x10f1bd)) (.fork (leaf 0x1ce19c31847) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1b22844c889) (leaf 0x10de14426))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x15a6ad292)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1ba1742d81d) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19a2b44888d) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1d636c668cb)) (.fork (leaf 0xfe1bc2782f) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x128e4a276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x14c691520)) (leaf 0x1e62d459893)) (.fork (leaf 0xf617c2e85b) (leaf 0x1f63ac6d8bb))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1ba3646a895)) (.fork (leaf 0x1021fc3783f) (leaf 0xe7dc8250)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1da3ac7186b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13783e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x165ec4586)) (leaf 0x17a2ec5983b)) (.fork (leaf 0xd619c31843) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1c23746689d)) (.fork (leaf 0x13a2644a893) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfa1d439865) (leaf 0xced96242))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1f63cc698b3)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x136e664ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 41 5 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨(up h 41 [45, 57, 105] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(inc h 57 7 (by decide))⟩,(bitC h 29 1 1 (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 48 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(prev h 44 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(prev h 51 7 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x144858)) (leaf 0x1e22c456891)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x2023e4748b9))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1b635c698c3)) (.fork (leaf 0xf61cc2d83b) (leaf 0xe2dbe24e)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1887092ac)) (leaf 0x19631461883)) (.fork (leaf 0x1d21e434865) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1b627c4d88b) (leaf 0x113e2026a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x160eba572)) (leaf 0x1f22e45b899)) (.fork (leaf 0x1021842f851) (leaf 0xba16c0e81b))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0x16224447889) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ba344668c5)) (.fork (leaf 0xee1cc31853) (leaf 0xc758723e))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x2023c4748d1)) (.fork (leaf 0x14227448821) (leaf 0x130e5a27a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x152e9e28e)) (leaf 0x17a2e45a835)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x7))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x13623445883) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b232463889)) (.fork (leaf 0x10716d) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f63ac6586b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x12163b272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x16fed829e)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1fe37c6789f)) (.fork (leaf 0x16e27c4c897) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1de33c6388f)) (.fork (leaf 0xf21dc39837) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1d22a452889) (leaf 0x13be70280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(inc h 61 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(prev h 50 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 46 4 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(forced h 2 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(inc h 54 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x144e82286)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0xba1642a815) (leaf 0x1ee39c6b877))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfa1ec3585b) (leaf 0xdfdb824c)))) (.fork (.fork (.fork (.fork (leaf 0x102121) (leaf 0x181efc2a8)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xd219c32829) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1de39c53867)) (.fork (leaf 0x1762744d893) (leaf 0x110e1a268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x15deb4566)) (leaf 0x1722dc5a899)) (.fork (leaf 0x1be17c2d84f) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1b235c64859)) (.fork (leaf 0x19e27c4788b) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1d636c658c3)) (.fork (leaf 0x1021c437831) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1de3ac6786f)) (.fork (leaf 0x1822844f899) (leaf 0x12ce52278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x14f69728c)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xbe16c2981b) (leaf 0x2023fc70881))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1ea35462895)) (.fork (leaf 0x18628c41803) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ce35c648c7)) (.fork (leaf 0xe21b43284d) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1de3ac658ab)) (.fork (leaf 0x14227c4b88f) (leaf 0x1388c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x14e86c)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xd219431825) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1aa2d44c895) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1de37c688cf)) (.fork (leaf 0xf21d432835) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x1408d0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 42 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 42 [44, 46, 10] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 0 (by decide)),(inc h 59 7 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(prev h 49 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(inc h 45 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x14968b514)) (leaf 0x16e2d4598a3)) (.fork (leaf 0x1b21642a849) (leaf 0x1fe3ec798eb))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1e636c69893)) (.fork (leaf 0x1021f43d85d) (leaf 0x128820)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x2b5)) (leaf 0x1c634c61883)) (.fork (leaf 0x1d61bc35863) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1d239c54869)) (.fork (leaf 0x1ba2744d81d) (leaf 0x13683c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x14c8e8)) (leaf 0x1722d44c839)) (.fork (leaf 0xce19431823) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1b634c4d85b)) (.fork (leaf 0x340580a012223846010) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1da374668c5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1662ac51883) (leaf 0x13466127c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x156ea6290)) (leaf 0x16a2944a835)) (.fork (leaf 0xc21742d81d) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x13a2444688b) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xde1ac3382f) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1518f2)) (leaf 0x1822f45a89d)) (.fork (leaf 0xee1a433827) (leaf 0x20238440861))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1d639c71863)) (.fork (leaf 0x13225c4a889) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xb615429843) (leaf 0x3e83f07c0f51e43905a074)) (.fork (leaf 0x1d62ec568ab) (leaf 0x13ee76282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(prev h 43 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(start h 2 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(inc h 47 5 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(low h 122 [121, 124, 126, 114, 90, 58] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x142e7e284)) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0x1aa1d42a853) (leaf 0x1fe3dc738d7))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1c234466851)) (.fork (leaf 0x1021e42c839) (leaf 0x12681c)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x17e6f52a6)) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ce38c53867)) (.fork (leaf 0x13e2744d88b) (leaf 0x1348b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x15ceb2294)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xc217c2d84f) (leaf 0x15222414809))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1c23646b8c9)) (.fork (leaf 0x19a2b44680d) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1d633c658c3)) (.fork (leaf 0x10616f) (leaf 0x11e80c))) (.fork (.fork (leaf 0x10114b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x14227c4e891) (leaf 0x13c848)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x14d693524)) (leaf 0x1e62dc598a3)) (.fork (leaf 0xba16c2581b) (leaf 0x110a1f))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ea3646a895)) (.fork (leaf 0x14622c41803) (leaf 0xe95cb252)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ae324638c3)) (.fork (leaf 0xda1ac3284d) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1de3ac7186b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x11b62f26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x168eca29a)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xe61ac31843) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1fa3746689d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xea1cc32835) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1e638c69873)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x137e684ce)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 41 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 42 [41, 58, 106] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 13 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(inc h 58 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(inc h 49 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(prev h 44 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 45 [46, 37, 13] (by decide)),(conC h 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 52 6 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x148689510)) (leaf 0x360300588ae1582a048030)) (.fork (leaf 0xc21642a849) (leaf 0x1fa3ec798db))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1e635c698c3)) (.fork (leaf 0x1f61ec3583b) (leaf 0xe3dc024e)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x18bf102ae)) (leaf 0x1a631c61883)) (.fork (leaf 0x1d61bc3686b) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1422744d895) (leaf 0x114e2226a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x161ebc576)) (leaf 0x1822e45a899)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1a224446889) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1ba3446684d)) (.fork (leaf 0x1e61cc31853) (leaf 0x120810))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1c629451883) (leaf 0x13365f27c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x148860)) (leaf 0x1722d44a835)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x5b036))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1be3646b897)) (.fork (leaf 0x15623c45883) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1d232462889)) (.fork (leaf 0xe21bc3384f) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1be27c4d81f) (leaf 0x12363f272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x172ede2a0)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ae27c4b893) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xee1cc33837) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13d673282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(prev h 43 4 (by decide))⟩,(low h 88 [87, 86, 84, 96, 72, 24] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(inc h 62 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(prev h 50 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(filled h 26 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(inc h 55 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x145e84286)) (leaf 0x1e22c4568a9)) (.fork (leaf 0x1aa1742a815) (leaf 0x2023e47a8e9))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1ae35469853)) (.fork (leaf 0xfe1ec3583b) (leaf 0xe0dba24c)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1857032aa)) (leaf 0x2023045e8b9)) (.fork (leaf 0xe21a432829) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xa611421803) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x111e1c268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x15eeb656a)) (leaf 0x1822e45b899)) (.fork (leaf 0x10115f) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1c23646a899)) (.fork (leaf 0x10d18f) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1ba334658c5)) (.fork (leaf 0x1021c428831) (leaf 0x11f80e))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x2023c4778d1)) (.fork (leaf 0x1c22844e899) (leaf 0x13d8ca)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x150e9a28c)) (leaf 0x16a2cc52835)) (.fork (leaf 0x1b61ec2d853) (leaf 0x2023c460881))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x15226444809) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ce35c678c7)) (.fork (leaf 0xda1942682d) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1f63ac7186b)) (.fork (leaf 0x14227c4781f) (leaf 0x11f637270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x16ced229c)) (leaf 0x1762ac4d83b)) (.fork (leaf 0xda1a432845) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x10f195) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x19e32c6384f)) (.fork (leaf 0xea1942a835) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1722a453889) (leaf 0x13ae6e280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 42 6 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨(up h 42 [46, 10, 106] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(inc h 60 7 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(prev h 49 7 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(bitC h 46 0 0 (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 45 7 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 53 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x14b68f28a)) (leaf 0x1762d459893)) (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x1f63cc758db))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ea35469895)) (.fork (leaf 0x1021fc3d85f) (leaf 0xe65c5388)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x2bd)) (leaf 0x1aa334628c3)) (.fork (leaf 0x1d61ec35863) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1de3b4758ab)) (.fork (leaf 0x1ba2844e81d) (leaf 0x11762744c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x164ec2582)) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0x1c61ac32863) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x16625c49883) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1da3746684d)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x121892))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1f63dc798b3)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13f84e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1498e2)) (leaf 0x17e2e45b8a7)) (.fork (leaf 0xfa1742d84d) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x19a2744688b) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x19e3346588b)) (.fork (leaf 0x1de1bc3584f) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1776e75cc)) (leaf 0x17a2d44e83d)) (.fork (leaf 0x1ce1a433827) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1422644a889) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1c2344678cd)) (.fork (leaf 0x106a0b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1f23dc798b7)) (.fork (leaf 0x17a2c4568ab) (leaf 0x1428d4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(inc h 44 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(start h 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(prev h 51 5 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(prev h 56 7 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe4e18a8e5087230c54727438f8016391a1c6c3191be90da618c8df286cf0c646f84365863237ba1b1c3091ba50c461888dc286c30c446e04313862636d218dc3131b650c0e6d2831b0606365a1afc31b1b250d76632894686b731943e3435998ca1b721abcc690d390d46633835080a3318c028435398120d3e4af8b1a868711e423343419f0225847c143319ec600047b2432b9126225444b889905720ca65068a1119010c9e0e28c6c864b2e44636807118e10c8e57e8aff05690c8640b8d0710290c7e6e58dcd01571b6c0558c72862b392c16e8e4c861f39a473587d4861b396465d8e5a860f3a14743830182fe31b217cce7705c639e2178ce391c6e32cc70741018202388a005c00b1c66388c17b800b062e0c6471982f11bca37d4703800b06320c2471982f11c6a386c70e8e0f1c0637cc18f8de285ef37e46578dfa85e3388c6ed8ca31bb9002e19082f9063237dc18b8de9062a37641888dc9061e0bdc1808307061a0bc40059141227e3562005c00b1acd0bc61788d74861b0c346bf4307860e3632180c3011b390bde17b8dac861f0c3c6dd42f986320c5c18483110626382c7068dfb1bea37946f38ddd1baa370c6da832306060be46ca8d971b2236140b78d82864736943b38da086430c6418b83091c3e3884707831d1c0e37d46f3831f9ba6372c64f8dcc863b383c6fc8ca91bf50c6e18d8d8105b2360a18dc2f91b090c666f582e11bd90c5e18483151bad0c2618b831906120c0c17c8da71b5236846ca8d971b2236140b58d8286330c4c6db43178622371218ac31506260c3c6dc43158622371a189cdaf000636c2188cdbd05b636fa187c2f7061236aa17bc30105ee366a180c3070602362a183c30d060e35f2186c30d061e44fc89e8d56861f002c6b2430d85e235ca184c2f70606366217bc30105ee3622180c307060235ea183c307061244f489d8d548613002c6b1430785e235c2181c2f705f2361a17bc30105ee35e2180c301060644ec89c8d528607002c6b0430185e235ba17cc2f71aee0be41809137226a353a180c00b1ab90be61788d6a85ef0bdc17c9139226e354217cc00b1abd0bde6b682f198ce35a2005cc631ab500260048d0500150bbe0048d0300150bae0048d0100150ba60048cff00150b9e0048cf70015001e0048ce1001500160028c91000d0b8e0028c8f000d0b860028c8d000d000e0028c8b000d00060008c8900050b760008c8700050b6e0008c8500050b660008c8300050ae66348c6518f90ade6338c6318f50ad66328c6918f10ace6318c6718ed0ac60058c6100110abe0058c5f00110aa60058c5d00110a960058c5b00110a8e0058c5900110a760058c5700110a6e614800a852f309c0054295984a002a149cc2300150a46610800a851b307c005428b983a002a144cbab001509de5d4800a84eb2e9400542739742002a131cb9f00150986576800a84bf2bac005425d92ea001a12dc973000d09664b8800684af25bc003425592da001a129c96b000d093e4b48006849b259c003424992ca001a123c963000d09164998002848324b4001423f9256000a116c929000508ae4928002845324840054227923e002a112c91d0015088e3f6800684431fac003421f8fd2001a10ec7e7000d08463f28006841f1f8c003420d8fc2001a105c7df000d08263ee8006840b1f6c00341ff8f62000a0fec7ad000507e63d4800283e71c2400341dd8e0e001a0e1c705000d07063818006837b1c0400341bb8dfe001a0dbc6fd000d06d637d800683671be400341ab8dee001a0d4c6bd0005069e35d8002834b1ae400141a38d6a001a0d0c6b3000d06663588006832f1abc00341958d56001a0c7c6a9000d0636353800683171a9400341898d46001a0c3c671000505d6337800282df199c001416b8cca000a0afc0070cc600120aec0070cc200120adc0070cbe00120acc0070cba00120abc0070cb600120aac0070cb200120a9c0030cae00020a8c0030caa00020a7c0030ca600020a6c0030ca200020a4c0030c9e00020a1c0030c9a000209ac649001104b631f8008825718dc00441278c1e0022092c60b0011048e30480088243167c004411f8b3a002208ec59b0011043e2cc8008821b12b4004410b89560022084c4a70011040e252800881fb0d9400240fb86c20012077c35f0009035e1ae800481a70d6c00240d186b20012067c35700090336195800081970ca400040c9864e0002063c3230001031618f800081870c7400040b5862e0022057c315001102b61898008814b0c4400440a1861a002204cc15f000902560ad800481270564002409182ae0012047c155000902360a98004811305440024087829e0012042c1270001020e091800081030484000407f81a6001203ec0d1000901ee067800480f3033400240778196001203ac0c9000901ae063800480cb0314002405f8186001202bc095000101560498000809f0224002404d810a0012024c0830009011e0408004806b01f4002403380f60012018c035000100be0178000805b00b4000402b80560002014c0290001009e0028027000d00960028025000d008e0028023000d00860028021000d007e002801f000d0076002801d000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x18362e782b88c1729a46394609834e07f415a423f972208fa122c22d048a2712302c93b045a0ae43758a7689b3257426c457397fe15ca2dfc1c3037a1d1a297c5d7046d0f165c183c489b7149c63f43c5878a00ec016802b007e000c16c84db0a5d167663681cf198211122c5cc0b083a2c7c6998b228a7b146c4e3452f95ca3034379852f12060af415f81fb1232222c442820b0fa614b41a9452f8de63034636852f040a087c28e888905fe215415d452f98da143c17f85d28a1f1bcc5728353181a28bc296856d03fe22121a9cc0d092e29f453b82b903e6222c4ae856c84131bcc1a98919041214bc29681ff83fe143a297cc0d092e29f453b82b912b207cc2b6888a89b70f14426803b11e2011c01f8003005a00a416c8c0d15ca1c4448886f309b622143ea81cf020e1e143c682b9092e14bc29644db840a087c44644d99812107458f44d7a1d60ba4876447f91e2240c23f84b999aa0af2257c1b709b50f1601d803d0072011c01f802d005e00a401582d9095e12e463a8c6d09ae31b400182f318da18043018ae5039e111422787d5078a18142e881bb170616744af84d889af0bcc2e944b998e231d463685bf05e6174a257c02b005a00e463686010052011c01f802f05b231d430184b918da2b942858ac3095e0bcc26b44b998e218246368047005a00a416c800d0972162c65f853c8c130bcc2e945bf98da0bcc63684450b5216242df4607a16a42dc59a8b37057116ce4af8c090b65181656184d7095d12e637784b88c0731b40a582f3039d180647882f308fd135e0e7844f0faa1bbc26b45ff95b211722fecbff180e146a2fbc46919e611922facff9201d17c62f885ec8be741bc17390708bcf44342f3423f92b608fc59045c58b76081459045bf97062bc42df459d8b3616742e285c30b760ae22f8c491181a2b5c698888b08ca11a41058a3319e629ec20a8c728bdf31c42be83ce8bdb15842f5ca29146611922bdc57b222d179e2bd91148b5b16b463945e598062fec64045d584ae096c4e145d3857e334415d45d191e21c443a545cf848e09244e145cd95e2172e60587d1163517264f089db138d171e39887390f09083e409820f102117164aa82570b872c746a58b208b831fcc3de88108b6307042d8421f843e084440745bf8fee31045ba45b18b620ae2104c209109e12422cfcc090b3d16f638686c48b77088410e880e8b731fcc29645b798e215f41e845b595a22b0c23345b38a5a29da2d8c4ef04b2270a2d7cc0908ba125c0e082b88b5b10a4673842a89df070427745ab8572106c4bc893b139116a6636857d0889169e5b98d4d16e10d4e63681cf088a1f546608b9706a5169685a8519216d168e88085e12205167e4af8a768b3b27544ee89c68b37271469b89c28b332a64640457ba2220bac889428b8a16240447c862b18da2e0c621897d05fe0bcc2c289c5138e27fc129828b16ee276c4eb857885170b640068afd064615b4386828b0e9e1b143c68bc30af515c6105888a8ac3303423a8a7d092e15c2104c52d181a1582102c2050412203a2cbc62b18ea11145cb8595970625f405f459390b2215c15a452d946214b22c7c7330e7a1e122c6cc3718a914f6636853d0395162e63684450a7b15f42c48b8318820c8c29e458594022e1c4e3457f9452124460684970af7222c10582b88af31dfc68d878085171474442828b0ae7301c64045718ada1244445820b0adf07cc15c456d90a6213c15a4561910a29dc429884f12b20ad22aac8f10e221d2229ec7f716e902fe6218af116ed006600c80be8a7707f40fc888e8a7331b422281cf172e1f546608c7506a72bc41a9452f8fe2143e0fc88108957140c28788f1095514b651782b4839f073c636451d911e34ac443451b93fe2804640450f857e240c285c7491a361d1a1a8c3d3099a25841a8450395a22b0c234447f920611fa27bcc0908ba125c0eec1dd057113d65fe8c05190113c62748ce709d513be12a82b889bb29fc6a28a7889b7097415c44af92be12ba26ccc7113e234dc4f74405880a31ca26bc41d06a5135651b88530e321b12269cc0b1109134651a82b4899f25f45b844cd98e20f4c67483ce899718c463a8af116e90f4e1e98c70898b213463a44c385d61842260c2fb058912e6518871710b21b12259c8f10fee12a2257cacb15a231cc20c8466895712ac234871115a21d22256c93f138912ae561871f0e9112a63448b831021129e1b9836d0565129663882b90836254c4fb449f89ca13b40498515056d1266636814b0aee0c9a24bca77049a29f2248cc0d1109121e16e88450f821eea241c2dd0f821fcc3dd447f83da0b1223ac95d14ed117653f8d3514f9114e6048a1b14ed113e5cd8445839231b2221c9f31a6627da210cbeb17de109220fcc7517ba351c5ec441d95f22bec15a441b940627f415c441987fa29dc6048c74882b2a1c20a4405880a299420aca8b0571104e50c8a1d0569101e4fa8c70880b31cc530825514c9100e1fd83f7056510061bb834287ff0f641ef82b687f344cc8a1433186623dba1fac3311ed90fce1988f6a87af0cc47b443c986623d9a17cc2f91d050f0e17c8e8087830be473f43bf85f239f21dec2f91cf50c3e1878e7487770c3c73943b7861e39c21d6c30f1cdd0e7e1878e6c862b0c5472b4399862a39521cac3151ca5) (ReplayFast.packedGroup 6 0x37d46f18df31c12386c0808e2e86c70d8c701838f05e2385a1b4c38f05e20da470d8e310016392230fc3071d210c367528ea30c3e3a4c186461f8622398c1dd83c307330c1c74743118732187c1b38e3106220da470e461f9c8a0d9c7158e231c8638e465a8e3686cf0c4470c8e17063a0c4e1818dfe86230c0c1b18e0486070d9c30f862306220c4c30e83028c470c7c6e8461f8b46378230ec61d1b3e1a6c6d0461d98e231b46d080731b3d186e7aa80071ead18567c780051f21184e7ce86131f3a0e147cf461398e226047cf4603a0c22b9483145f1a1ae2e1486c435186a231d22f6d12305de44921c6d12b001244b21b4c3631c120e342d183171bc90d8e1b485ed063e0d8a2f6c5a31bc5171e258849e8b8705040e981cc8b833c341438f0e8b7331d42b685af80522f522d1cddb0dea37720e4ce371c721e9c3d082b8838b028c04b408998da071404481c88b2f0b8415b459595861a244c189c48b17225c44a841a8b0b0cdc212457396ea34ec5b74521a16a148485b45718e1e19f433a45618e1a1c3c15a45538dce1e040e1888a8a9726444ca84668a7331d45ea8d4117b9145616d85150136025a28ac05f00ca08ca287c07f00f208ca27bcc7518122bc45ea40bf8f0602fc268c78f057112be079849508d1113e2a5855318fd0f3e650823686a709a4099823885ff07c404b428b931e264c15a42618aa212ec2724229896a139c0d9c5150a2e0ada070c0e101ca0aca0d4cc7115ca0f520d3ca0b142a0ae205fc78303661dfa024ca81095e29da023c26b056d00fe5518aa5057100f61148261190100ee4138823190100e6412882b190100b66368c710bde15f42d483cb038a0344015c089056d00a651b84d0803731d401d801b007a00e40248047007e000c016802f005200ac16c8c6d06a62e0c62181a70c0202fc015802d007231b416c8029005e000c01f8047009200f400d803b06a6069c300890111f2310c5c1801f0a7225f417f82fb089e0a2c2ca86ed0b0a162a05fcc7107a613341e7858915e2258460580bf16ea2c6c2e68b25130e26143f987d50ada0ad40e7870d09ee1bb417f8bd50baa222c0d482b903861d3a0d3cc43170631b42818c71079e162457880bf16ea261c4c287f3056a13dc28581a703522f5460544f795e2310c568846d146630245ea885289971c4c55e444f95a22b0c2368a3315c21bcc2b043538c56006a1a8d1012206168c5f68c72845b228c44e8c8080772e0c01d4209953a2a5c15c4107930a2bf45b7403b95ca006c01d803d0072011c01f8003005a00a401582d918da0d446368ae5003600f401c8047007e000c00f802d00520b64104835311f2240431585970c620bfc083897d089e25f448088f918da2b1c2c787330e7a1bb43c183230b162ddc5b78b97172a2e344ed87ff1002072c640857313921f54451822d0fde0a345ef444f8b0a162c376828a86a7082400d8047007600b4014803f18da081410f83530b7608143018503089e257c2e143538b2e0bfc379851c86a331c41a8835311e2240c300862b0de6303424a85af05fe163c2658245130a29dc11589c4899715b42b8888486a731b410285bb043e0d4c636860318120bcc222858915e22c8a1a9c6f3181a221c44482ff10a615b42ce84d886a331c46368ae506a223c448186010de630343158c430b5e0bfc1a98a2f0a5a15b43f98aff110a2dd43ea858903950d466388c6d15ca143c63682f3088a16a42c484cb017e26143f982b50a5a1c3437784f706a1143e2878c0d05fe11142d48589099602fc318898515e21fcc2b6840a8b5f310c6068c6d088a0b142c4885509962bc42dc8bd486a316bc3a8428b86a20a2a2c2c97d0b0a271c4ff857318da2bf41228b7716de2f7c5cb8b950ffe20040e5851b0faa228c14687ee8b5725042c0c5df0849113e636844f0b0212ae65f81ca841300e401e8ae518da006c01d8047007e000c016802905b2082431585970c620bfc083859506a2163c145420995ca12ac104459592fa1b9c37685ab0b170ad419187f316dd15564538c808a072e442ca44ab895631b2269cb29165e3202255c2f30b2d11fe2df851d035606cc3a3440b8a5a2f5200dc01b18e9102657a8af305690f161e78c7084df3b0476b41a59e1a09bc787401b970631b41e28049005e00a4204847f008e00ec016802b005200e401f82d9005e012401e83c50812069400d86f30815006e01f803d005600bc01c83c50a06011c01d802d00520b640248409034a12ac28585551232240c15e8855003511fe63883d3099a0f3c2c489610b99102e636847f040a087c205851d05fe167223fc8f112060afc17d891906a1102e60587d1043e16ec44488530b1508fe3e884d2834b31b423f8603040a16ec2e3847f0c0616ec10285030a16166c11f840b034a170415a45c798e20f4c1e7858912c2170a205c5eb15c2167a204c02b00520f140178039007a012401f8003005a185430988f112060af415f88551232006a1aac6e711150d4639c87310b8e34343c4401b805600a41e280490006008401782d9002200342f586f30bda17c456c835108ca17dc1aa84090036102a309c5030c26142a30ac50308fe142c309c5b1181217ac3098d17035618345404613981216bc53d8ae112c20f4a308cc09145e2574307ca811a2e29ea1e2c3c518e9))) (q (q (ReplayFast.packedGroup 6 0xd8635883610d6a3cfa358c6af0d663ca2357c6ad0d623c52356c6ab0d5e3bfa355c6ab0d5a3ba2355c3bd0d563b621dec39f077a3b0a1cfc307073e3aba183c391060e3a6a24ecae5093916f651886cb05b6211c37785bc8c6b246c3714633973a252a2fdcc4f167517c66278aaa8bdb313c45d4591989e20ca250cc4d0f910176250805c8acf16442b3405b8b22016a26bc6350bf5046631a8118888318cc22041178c66045a181c3030db90c7e1818e27063e17c471f439186060e442f68e2886a3135c1a846d789ae1b5a367c6cf0dad1cce85990c68e6342c4863472fa1664312396d0b121891cae845909c8e5341341fa471fa04a40ea38cd02320751c5e81290388e1b408c81c470b9ff24042384cfd11fcd1c1e7e98fe68e0b3f4c7f4470387823eea198cf3306611c0679a83308dff3c2c78f46fd9e123c7a37dcf0b1e411be676f8ef28017002c76746f780163b3236ece2707210c0e36e83031c011b766fe8e14871b446c1c643c3a2320e321ddd11b223d0e6688c911e81bf037c75b435f81be3ad2005c0df00163ae2188c35f1d39037e36e839907860eec06f83111cc91b761af8ea08db70d7c74f438da23a0e322bdd10f0af50d4687f83508daf43f41a84653a1f6194a368d0f90ca5135e86a84d68d9f434c26b461da1a21872364d0cf0c39168e86685a28d8f432c2d146c5a11e180e361908087eb417c1fa43f3a0ba0fca2f9d05b0be6180c83445f38be641da361c6c10d86415430190648d8717cc83946c1a07e1afe81586bda02a1aee80086b99fde1ade7ec863b9f8618561a08fac87833dfc1e043bf9efa0efa1dbcf7b076d184e7bb83ac86830f2430986151eea0d047c246158c2a3e4a309c6131f410cc67a2833087273d0c1c943659e820d9230dcf3d06c10f2635a83c90c363cec31d8f4a8c37186c7ac46b59e4a1ace78886b19df61abe77286ad9daa1aae75f83bd9d560e7e1838e96872338f418f43078be20c1c1de839f1cba38ec1c84307860e3a222f8ce250bdb37f4708431b9b220c6a1fccd8f06350e361fc838d0bda44a21c6c38d22610fe61fc85f10bda449a2f8c38d225d135e26b90e90be2437a26bc4d721e5187630e90e70be2437230ec4d721e1168e2d190e50be2436a2d1c4d721dd0fd61fa860320d90fd62f9907a87e70fcc301906a87e717cc83c43d787ae180c83343d78be641d21e0c3c107ae0d047c643d78c2a3e6a1e0c6131f510efe1df83c106823e2a1e0c6151f310efe3098fa6876f0edc1df83411f110efe30a8f96876f184c7d243ad875a0edc1a08f86876f18547ca43ad8c263e8a198c331075a18ec7a943ad8c363d821c9c3f5072618ec7a843938c363d7a1b2c3f306ca18ec7a743658c363d721b0c3d706c218ec7a643618c363d6a1afc35f0782037c73083b686bf0c1c746431f863e0efc1d683931cbd0c7e1838e8a86370d942d1831f06c20c6c1af861c8ae30c7414582b50d2e15c2302c22b0c09187e2f185df0c3d0bfe16d80b705fd04a616e8179028a04a2267c2cf027208da1e7cb83099d0d4e16e84b7025e04a2099c26902660f3c1a946a985b215c2196c001066a12d4196458d85ba05dc0a38128801300242c646a785b616f226ac2db09a91a965be8b8b16e51a8e3a58d110ea11a8615e8cc90581035617080d48d3b001c4914425884a31ca347c00112710ba61748bac8d170bac6154675800a25da31ec9ef18e10bbe177863c8ce70b84385467194ce31ca337ca6318e502ee37a8c67017502e637a8c67017119b6000832c85cf0b9c5774443888631c2335c9f918e119a616e81288847108c6394427884e31ca214c42918e510b62168c72885710ac639409785b6025a01bc2d9006d072e0e58c6c86d700141b5416185c605822d0c2e90b41071e0e38c6c8117000c045466785ba1eea1e6c3cd18e119961778c5287ab0f5463843cb879631c2331cbd918e919865ee8c748cbf002462a465197aa31d2325cbdf18e90e565ed8c7486cf2f5c63a431385b61b1217bc0090c95037e1ca80df1c8238dc3ca8e3881bf19441b38e2305ee0d9c711865101be0c4c70a8dfd06ca168c18f8361063618741af8d8f192a364217bce0f1c260bdc18940df9bf2037c6fd465da04e0824814465b98ea302c426853881e303c407682b28cb320a420a45d18d12174232bc4bd056519565ba8d3916d9187630e8da286cf0d9c715435186a2441a329c351220919461b38e2c863f0c7c6e745a38b46377a327cb8b16e9193607a81f70389192611a8cbd0471191e8708b9321c50f867ea83e11fad071616d83fb03891916786889b1e1d190e8138a8d2051190678688a11e1d18fe201847d08d918ee7a489191e8d18e678d8f0d1e1e337231bcfd5140a3f5a316c465194e11ba0e6c1cd18d918a65f48be51901189e2358ceb08c9189619e85df09c9188e5448a851901187e5ed8a1b18e50f46239848f08dd0e3e379849086d315f40b4854686c7262c34089c4863b1fcc3fc82b486330b5415e4317886e2a34639431587a231c2187c7fb0ffa0ad2186c2d90ce90c2628984f08197021406582b285f31f4444a888882033f541f88fd680170c3430f82f9061e0c44733831506d20d8c0058309062e0c647238e371c9237e418e81011bf638e43978dcc8203374c6f381011bf638e43aa8ddc8203) (ReplayFast.packedGroup 6 0x19e634886790619241663682f302960732251c5df094523fe17982c491ef0f847e488f39f563eca477c80711c242347e08c711f6a3f247f28ff72016407c81a904907e6422484c8733212a421c2f990452062406c8038ff511d73f7c7f083e11f561b0a399c647215e214439986d70d921c8e2bd86d10bce1c8a474c30f16d91f765c187dc91cf18c429c42778ba618c429c427384e609dc59146f792fa2dca376c9610351002e1fc86f711ce3a9c47186ed0015239e1af800a91c720cc7494807a0fa2bdc83f43f99cb204ec72d431b86361a341fc48019002201c63948e1a0a62b448284723a2420e32376c31101bd19c63388c7286271c8c37683128d03036c17d882684a71a041b18253138d237e0b988dd8aea151a46dc0e90fc1235e0b8877e80c7092412c8a7e8037018c00d80368b3b09541238a7e80d307a4034859c91ab05f40bf8b6e91a724ec4a8868e90d721ac59147278e461c9c15a48d184b2092453c4781856a10243e9848280db01b43bfc041006d05be0c681990f0105ae0b7816b0efd1ece3c2818b0efd093e12787b2919f31d46068394919b1e3c34287a11197343c3a548c98f221e4c64048c78f1a1b9c3c4460b9a22182a462c2b90d2a02fa461c78d0dce1e12030c01b00c200da460c5770a8d1a9e37686a6917f23ec344850a917b2da45b186509177257c59348b782fa22d617d85d291672e144e348b18d122e0c18e820e915f0cdc44148ad938e094c4e2488f98da01bc6368583029605ec1934883869619b243ec69510e521de022803690e71bcc2bc486b849e2c6a431c2d502e60afa430cc0b04e91fc63f889cc90bf0f9c15b48598a9231fa3f3c2f30fcd046e602811a90af303442ac6f314ed00be168802e90a3430486185a5214242a2017c0e9005e1a8463644a38152128a425cebb03d23af2424cf0d114a3c3a2edcea90d65156e2ad83558bb60bba18fc24713910c0e20d858b06a90bc618182f1063d210e7d98fc8907b3aec4108ebc90673aec0ed8ebc8fb31f6463846ef8dde0ad23e1c7c31042205a418ca8b0dd229f2417d09521511ede1cc83c28bc33b8c77544a3827208c224ec2fb057d123618e87bc86173c344548f0e807f409c01f90288417222c105888482372e54004402f98ea00bc08d8c0d01d21f14240848d08fa31cc0fa81f7072a04443168ae5092a1bcc3e58a7d032a29244e5411b805e31d40f680e90f8a11f46398c0d03ea07dc088862d15ca1bcc3fa87e482230e0c1be82b2805f03a4017848108ce0de41ba8030805f00bc63641038402080c159403183ea07dc159402f98ea30342f0800301d20e5416885e303ea07dc3db8c730f5a11f40548467084a10a40618103056600c401785d301fe0bf417d82ed196601f4088849d09460c2c08d47b798e2280c3db482785aa059415f48239ffe401a403cf71067e3dca400cf71128a3dca3f1c6eb14fa07cc44545e198e231d4074882303da31d4606839515ca31c440085e1181a1fd43f145e198e617843fa80a908520824403482388d607b457088008a23144c28841b7950206dc53b4807950229f44a986eb05712006606847d18e61fd43f147bd8f7a199a3facc0d0de60e3c105888a872b0e546a686628fdb224c3f647f19a16272a13ac89504e91fbe34b84428fdb226464047eba03e40d23f4c2fb0fcf05f415d416780de059a1a6c34d0cd906560ca81890f011f8e3f187e5882a29f2335cc7108360ae44a9866a8fc7346437587ae8fc311f423347df96fa2e0464047dd863a2dba3edc17d18d91f664af8b910cd51f5e18b82b68a23144463f47cb831e06843c047c9912e0ae23e3c2fd18fd1f162358ced08cd1efe7758f008f7720a440747b78d0e1eda3dccb83138d1ede5c187b5938e34bc4e447b384ba29fa0eec6f314fa125c0ee87848f63225c375888a8f5f105415c89531501094634289c704a20684687874e8f5b03a423e846a8f570aec66382c08f531a1c4e381a3102519ee33d830c8f4f27140cb89cc8f431a143c7874e8ce3105415c89430ce11e6e3c686e90f090da62a883688f331bbc189456b8ad6151a3cbcacb0d121b6447d874884a306840cb874a8497092c128832681c7038c07382b284eb1f44446426384c609d45b847558836228c3aa478b8cfe0c323bec6830d4516ae2d58c728ef70bcc1634779896e12d415941c3828e19a20dac1b503861e123bac6d50f1a1d323b9c2b90836255433547718fee23923b3c6e7112e223c68f888a895731b425584448caf12ec32b41678082039c0b380368ecb0cdc336476383a6075c15b475f815210923acc043030200da246c48d159a31ca3abc38907160aca3aac51b113a106a3a9cffd200d1cf684890aa8e77424485243d7a106415c1eb4739a05a4102371d00320391b7680190168d8b3f6c7f846c39f5e3f1230dcfaf1f95184e30d86128d833c4c79346bf9e263cb235ec6ab1df91aee7738efc8d733b9c78143bd877a3b5a183c3071d651ade74c8eb28d6b0c1c75646b39d323ab2358c63b21761b14851463b8c061b1485346038c0618ec36190848c07180c849463b8c760f5c36090588c77185435f90428c2b0f2435e902e87930eb435d9018875b0eb435c9004875b0d8435b8ff286c30d0431d8fdc86830d0430a8fc686830d041b083ad07923de21a0c3411f61)) (q (ReplayFast.packedGroup 6 0xaf448c8903059e11c45728a5f08e22b945148595145230fc37f856c94bf119c56889a90ada0c7433e8a5f10e61584379850b030e1a443c28c6d0f221e4c3f3800909a207744ab88d11436137463984ef08f2272a004d0c90fa2083c28e8b7d17022d0445180091901297e86488b718d926a65728a2f0b2b257442b4471a19212ec25e897514be43242a084bb097a25d429f84710b2a11e463984bf0bd6119461f8a411a56214c0a6895d135229243074595a19214fc2a0884d097612f44ba8465132e17ac2a181fb057a0b3c48184b11336165452f4a47829a291a34cc6990d2e0f2a52fc56d219214fc2a084650bd630fc37f4a558d321a5c1e24595a19212fc5c1859493370b4407482bc8b8b11e423745958e26165434488d3133608ac26885c516b6083a264c6d50f1a1d3a263c4c7099225d2529cae110e508e611b8ca10471293607988b6948f0c743544a438cfa1d424cccf0d05023c3a215cc73085632842164997932e26642b6471d92c20f2a37fc71d13322b645618abc8df71bfc37d8f0d1e1e3c1466e8ef68e9326645b741bb8e9606ec3a44a4198ea0d9c695864a91ff05f447f4a3f8e421c94191494182621632395ce2312420bc20dfc46907420f540df83d287eb3f545098fd6834306840c78786876f0fd4395436586ca0eda1afc35f1d91037e06f8eca8783250484d43bf877e20041e08fbc94770efc7dc49e1877e3eda1f9d04b07e525d607a89e08b13162463647738ee631c2016c9750059284663a81fb0f0525c61688031058124ce31582d101d205f43bd48af86fa0fdc45740d998e6177c3af406d81b201b246cc17912651d6625a88ae8b5724fc2d5437b86f61d621bfc37f14211e060a9878091af14ac4b841c38992070a2adc0e511ad046e56f811a891312242ad46f183f60c0446c82ba86b302ac1ac435d867e0d7235bc6db0d6d135636686f109a928b64cc8997056928ae604864a94472e0c4564a1d8d060ae2508c4c7110527e682483f293ef05ec01bc06f006d27d616982c918fd27ce63a8d3d13320c8c32849eb93d631d24f8cb8313df1a244e249eb94362fac4f3c83b119d278e50d8c0d14f9278607b82b293bb124c310846e93b7286c63a48e791ce27665788c74872b0e5463a49d58f020ad233bc6770619262663680710b1211140f581e518fd1e060a78149106e1e02394c7290e550fae1f5898918fd26ee4dd864318e527460398c6c80cb017c0328234928b40c42f9c945208a17ca4e0cebb00723af203fcebb03d63af203dc07900fe08d203ac07500f608d24dfc74d1a0e1d3a4b3c43912cd196675d8ebd107a19624ddd027087a40a24c4cfd513123f5a1f5cfd71faa0fac4dbc63718e126d67ea8cf11fad0fbe1f583ef18fd262650283ef18e11ce639c83d6930331b40be8988869f2e441a7416d82da05c41594385870a260463849b38d12240c40849b181fa0ada03bc23100ee08da4d7cef70c8a3c0478b490d8d1224324d6c0f50ead170e2e18c6c9357075c0d649a98646265c347404784d2011a4d2c0e9124d268e3d9820b03b9268637888530921267e7868f0f0c8222ac64045c78bbe0cec2e348598a9a216231ccf1d0c723bdc7804207840e19424cec84906160ae24cdcac30d121d2a26dd0b5216e148426d49958416222c2b78a7a89872a3426149718a520adc59a89709323019c15b498fa09242b41f9898d928242624c4c57d064d260e671842892f31b5415c41c382f2070a4bbc911110925d66388c6d00ce15f41e2804f0b5125ce4208beb17c125c600182b892df2574347496d85be08c24b5c3ed18fd25a65c18b7892cf042c08e8c7e911b24644464965814e10a24b1cc710c6e3f7a4a8c47d07fa1f12431c9cd0f4e096415c4783981619422b5c62b01d2218a2a4c5490ad513463c684d088430cf4210469b8f0634543c340918462024411a407380e61a6c638494f8672138a4a5c4030fc102be05780a10889074e636814103a6072a337cac7159e3202305cc730c1619ba31dc8e1100e0c6c40083f90c751ca6470872887af201c47083d68d8f191c363460387f2201c470831b1002180c85545f391c217ca36dc3f90db5184e4008612876f20041db46af87f20c6c3578f2c877f20041df470390021c0a1afc3f906bd0c461fc8310860f0c6c1fc830681bf0fe406f43ad863620041fc83ad202d0d061fc880106360d0235ec3f906361af2356c3f906361ab21e4c31b10020fe41e4436186360fe440083611fe11ad618d83f90d69251e18d83f90d5e3c9a1dec3f906360ef21cfc3f906360e7a1c8c3f906360e42178c3f906360bc2355c3f906361aac78146f980161be2367c6470d9d0d4632383508daf191c36b461d8c8e1872364c6470d911cae403872a87e723841f943f591c2413c1fa4945900e421a4a0c807211124ee5678664867f251419f8c7292730adc0d9833b09cd24de0bb817b056524d61618cb10589060e0c18185056524ce2bb8147064d24c678682851e1d24be3188c410d410de61ba8379056524b663980a90bbe108a495cc75109a303432849298dd629ea493c2d10d412496639847d0b59248e71c87951c6d24866fc87151bf5247e3158400923b05f417982c2923719f4486c8fb1021242e17a80db0581242618d83f91d520ef21edc3db07ba31fa483cad71579) (ReplayFast.packedGroup 6 0x180a362ca1f0d891abe4908b210d5d1c2e50f870a8beb287c2fa430792420c1a1d6ca1f12422c8452f83ac8d7b248459086bc8d5b248459086ac8793287c590892114be0f2235ac9210d69251e4908b21128d0ef64908b2107790e7e490839e85e32484178426f964209ba355cb2112421aaa37ccb210df1002e590800b1dbe3bd22bdcb290af5179e59485e696c3287c7fa4b5f96423b725a7cb211db5255650f8ff6880f31c44aa87731a1a101a5a6cc7115c21a543354b4b88121f4c58d463d98e22b8434b863c968f257c59247c988ce32b423744e9892a03cc2324361912a1f22091c4e5024613a21a0cb21143e24841a086c516560d82391cb290dae1c8a5a2c1a51ded2d0e78c8ee30d752cfe13e8c7e8cf71a4433d46bf8d7e0d9259ecaf10cb52cee0988a9e966304e454f4b2b9f7e26d47e04b29a212305c8854a1f9fd62ca47f58a1f1fd92ca663983fd1fd918e678386388e9b1d34684875096470a1414082b696433b440fd8ed2962703a4240846694173f545058fd6962313b465e84e8961f011c324439192421cac5868e0f07212c362408b00960b263485647ab8d861b06360861285eb0bd407987aa9607125406e84689603125406e846c825304c40944afb98e215f41c083ca95f32b0c568846e95eb24847118923073d2bbe490839095db27847e64aeb930a262c15a427b87fe09ec1ed4ae9826e08ca1c8c92307212b9e57286f309b92b7e2378cb108d92b765908d35164511de247847708d1127e15b833b093d2b6e1b28f171e552b5e04a82b695932b243284ad383da24d2097c12f09c901e6212807908590d9652f83648c27297c309439394be0e4a380ca5f0e010cc652f83308683297c1a0436194be0d82566c5df0272138c67c84e49593349c3254ac595e22e445bb4ab98cae153c2a34ab5957603e42334aaf85e60aea556c9d1064d2aae5c288ad0d112aa663a8beb1436198a552c139059e00c4051823095471c4447688e4954304dc28b84ea8bc33c6c31c86450bc1223615f84b911192a7e2ef823095333aec4148ebc89e713cc8504a97a17e423439d4a1da16a42dc59b8a1c950f3f547eb810110bd19c60ac815d0ce11ebe41887ae880b10146394a7f800a0ae2538c72b0d6529be20a85950dd61172535c269046d25e64df874b0156240c048440592f21012423c26d04ce31fa422c845108e0ad2534cfd5034e3f5a533cc710b06299603883ca94c71f4c3334a6198ea28cc32847a398da0bcc0be84988eeb132468387748f3b1e743d1860694bf3ce44818f3681bf037c7548eb0943b42d446b90b68b1316245c88c70940b1c6c3c5419983320ae24d4c62b01d217da056c231015a08ca49eca0507ce31c2463c6f31345220648c85d312211ece37987b2868f0d1c33647218e421c9415a481798e201c424a83ca83b307640ea8c7e8ef729dc69f8a7880eb2ae41c2846680cb0adc02380a700ea01ec03280d48ee32ddc6908b6c8e3b18ac0be82c6897312e415f46ff892a04442fb45c586de171234fc2cf00620af22ccc1ed0ef514fe48887110f0914de48c82f3111514c662089110e221dc225fcc41061e2444238c71111c901565178474801300244c2805481c30b4407082bc86af2a442cc405580aa00242388a33109a07ec69590c90a7e150c25f899b0e2a0af448182cf12ba1a3c2988ad119e631cc49e84b10c2229245258a8b1482142c5b48b490d060ae43e88357163d14c6004895d219214fc02a85310e2a11c4519854108d22b9442b45318e260156004895d08e228cc86484bf00121a3c19f8055109a34ac29885370962432229bc5370dfe1f442e68b1f16aa2d045ad8221166e0874520869f06411bfe864853f18da29340fd80cd0a82134434d8ae50dfe43242a1853f1336134425e89750ba60af448c8903118e1a8c50e46ff98e633cc56c8469097a25d234fc5e30272138a29bc2550c210d5e110821d102d015642690c90a7e1bfc02a88b718d9015686484b12192150c42681fb0a7e1bfc15e89031076174c48c84bf08e228cc00485370d1e266c02a814d1a56213c2a0868906ae2c6c59285cd1102095c26887850d461d2c5728c73155a17da250cad906b72b94234435793a243245a08b5b1722204c408820f031a04ec1ab835b09421a7a37fd0c908e2033425e89748a6f00244d4896113a2002486485410a6e256c1e54055a192150c29f884d03f60b3c23882bd019a12f44ba40098ada0b6423890c90012015432b4073921e1e443c440098012432429f85410bd615b43878853063a15b442690c90a8607ec29f82bd05a219f4258871d18e60b3c48180091a56150435180730f1e105437f8c3f17662d54234860b15a206ec15c895704ae095458e888114f51bfe695856d0012214c18e884d219214fc2a181fb057a240c16782d10cfa12c4039871d18e61a8c3c784150a82297c37f856c94bf11a456881bb0572255c307471da19214fc004856d0a8217dc61f86fe80e743242a08537097e1f44107834f16962d0418685cd18da01cc38e4595882a0ae44ab8a80801311c422b8853063a15b4238884d03f634ac42790c90a7e150c2e982bd1232240c167867d18da432445b87e70ac22b9451986f3092e1e1426887910f260022238c84d03f634ac429884f219214fc2a08543133612ec25e89750ba6)))) (q (q (q (ReplayFast.packedGroup 6 0x317657284951345316e2d290bc83031a2c6404179830205e262cc7d5064d315e141827f056d31562ed88e317a1284e5098c8098a705040e84c518076204a077c19502de2052067c0cf01de0c52627c96112be0c522edc6b70bb62d3a626c41d12dd1f3e06780ef07991ef63e787bc965b2cb485a417982f20aca625c68917062bac4e24c499e2e0e4a623c8a514fe2c8a313c9750c4d2d8e3e88b6282d724440b54c458de6222a621c9030e9530ee018871c98733f8c3854ba99c1e388c5d48923186b1b04322827a8d7b09ec35e86450d81209e074882698672a1c1708a689863302c473460b8de629f2202c60b08092f6e6388fc107c22f6a60bc403182d250e57289e28c17250c3054ac190a22b02070c03101c130be7e48bb08bbb26740018a5e85df177417743bb87760e325f9d01f0e5a406c5f94c2b94fa34c453d4c2790c2309a614c71512061d32613c7670ee731c420d87730d2a110a1f9d03107e52b4e1798ad2909321240e44c2594763f32611d03307e52fb65f68a689843069c4e146139f8231c47da86131f923eac1f08bce968f30245a3439987320f0a4d7c9af17550c367d58b9c82d71bcc570816b0619307e6988928983b0bc43594c1b9fc62d7a60bc4790f912fc65f89006906b20d45514c13a12e42a486186c906a20eec1c687ab0d8e169485e4c119f56184a5a1cee31dd61ae45a14bfba04240d259fcc130cbd184e30d8bcf16c218dc7e086c284f73b8c35686c1168a184a13cc27b04f20f6a552cf0d1e1e170459f46778e36050c33b46a782a2050c3534941802a0034552453191e214c241cc97f0e1e20e2380c4b703ea25021dfc701077d0cc619883be8e071c04381495586621c0a1ddc57b07750e662bd83988e1725543854bf592aa40325afc95520150d7e1af8b5e81bf037c5af43939e620e4a5a7cec7169d2ad65fa8c749213242463a467182be19c2555c6311569291e2a78aaa9183050c52345c7804a00842e34169896205a42a888c0926707b449944f389e64282403c6cb100d22be25a88ae91b32364636440988122fea506c7290d6123be47790b6816f02dc37f49778de625da173ca0d05cd2f2681a9013203d0bfe05182fe928f1f4c50f409b8162026a309c9470c252f065e090b4965b2cb485b4bc384de2f220e2cfc91e322f0a05bc0b703891abe809901a86cb1abc1b24c07939634e44e14c05982a1f4456e82231111300e2b68c018fa60e3a41bc7d3106e2222569c2cf15a52e66638895f17312e8623e84030f891e2656c8ba085eb07b417a40bf89a21e2405f4bfb95d61ba415a4bf984de1ae25fbc36f095d17fe0ad85fe97eb30b45f3864a899730fc4c38ad909952fce81a903113f217cc4c69095215a42a48608ac1a17a1dee36486c70ef51a4e56087130d25179e36485e696c33f845b04bf19f662f6a5f7c6451e2d2dfe23c846c91fb30b45bf88fd12751cae26885610e9d194e3958aef0d02383a2f3c3510d8e15ec32983bb0bce0e32276c4ed1972139a17ccd1505f12fb61718a868b2f42d485b86070a5614a42cb4bdf82da0af25eec733211a42524dac36f18e1235e59b88d692c72d844da8962863303a418c4bdb9f922f3a5ecc031058d2f5e09c855d0bba13925eac5d70a26139a5a1cb43034a3c5a036c72b15de01b47074bd395fa15b454b83228a033cbc1c944f389e6140458849b1809e26c25e8cec5169d2f3e7ef8b60979731d4605856d0a712f2635c8ada978b401c80d436b87b20daa5e1cf2b06ca3eca5e0cba7216d2efe1378eec977b07b42674bbb84de1aea5dacfd51fae0fd45078c80967b2cf463a47ab8ca6179a362c7ab0d892ece7da8fc897633f7c5b0900687cf3f541f38fd691d723ac5b04277926a07ec13b4baf94be00144ce4b439dda3bdc4d78f0116852eb680d894497573cac1b2409b8136025a5d4ce0f1c46248c35e4ba78a5214ac15b48b581e622d25d2c685138d1c8639e90bc861b1c8415a869706192e8e3fb896897432afc4c38abc973f0f847d542ef890a0bba4b9caf1188230244b94b9d8d861b12374c93f12dd17fe0aa84150dd217fa5cdcaeb16f12e66145863c81430aec05082bc972f0c8c29c46a78ada1a9a5c9cae10de61e125c4cbfb0c95238660588e08cd304c43344b8797c60e525c0c6830f1e1a8a5b9c571056925a64be89688a632134298457185b215c25b6c6891706083a3d7cae10f5d2dae4ab860e8fd303cc3f44929951624a25b1cb3715b92d2e0fd884d059e0af2599c1f308351c8e30e8722923b240c48e4b2981ee00c2590c1ed12391dee1a886530ef523ae7e08c711f6a3f24475465f95c6197a462c8c311892a5e36686a694bf3c345918f0e8f13345c3c44693945a2b6455e46778d260c3c33b82b4943f30541a7492185c20ae21ebc13907ad242641d8c0b0729101e20382b88317062c3a348ef965a2ccc64048e196960ad2165c2cb05da0b0a41cc6970f15201e41c86a690030b2c3dbc2ed057d1b464af86d08ef715ec2f387b68da32b843798c150ef5185685090a9152d0fe636885e687af178c272431b943e24845908a5f07ae200418d83f90c2a4102399cb290e651ac65948a1f11dd191e5908921121118ee5908921143e297c31d45a3943e2c844908a5f0c8e0fe440388e110020c6c35885a28c07287c590892114be) (ReplayFast.packedGroup 6 0xa540e0866f0e9627143a7835d1a1e0a32016cc71070218ac636817d15f217bc3a5802d1206088c12d8934851b0d6431a894c84b707b4444421d98e20e043158c6d02fa2244111821d196a281a12bc91905e612420d5c67f0faa18ac0be8149070215f42b0867b0f1627445568c590356095c12d825d13962b9c57c41ab89a20ae450981ab15f21d3a125d0c90c562bc4636817d02922c7c59287d50fa216245a08b8b171e2e44638838109d2236c37985610cfe19ec3c589d1155a316429b821d15f22954456872b035617c210ecae515ce284c3c2829b05721e4433788ac83e743243158c6d02fa0b641bb891f01ea20e4638857d157102fe5788c6d1452286c6398a31146628bc864852d11c2251c2c48c71070202fc0be862b123e03d407b8ab8817f2bc46a2852d0fa62c7c8648a2f146223845ad856d0cce0874514894718e20e045c78b8b168216246558a1b18e628cc31584e911b61bcc05f8a2921922bc4296894718e20e04519862b09d21bcc5178a3111c215b43e98d45163e2e3c5c58b5503e60a3433041f383e62be42da8acf0cde2b9407c88c9196507ce5788c6d219228bc5188cab0a5a251c4708b5b16aa2d045c58b8f1a8a1f4c58f81f3145231c41c08a330c56286c63988db0ada199c10e8cae83e728a46388381146618ac3798a1b18e6236c2968a2f0ada1f4c3338d45071e222448782970cde092c14b821d18e610f410481f310c60974001835d174e17ec4a4424b89ba2b543b0876b19022ce205fccb5017e2b9c14a86f30c5631b40be821d0fa62b94573825d09a214fc0d08715049607cc29b85d2817f35145788a2f146232ac29687d3219223845a08b1f146628a45c58b8f128e31c41c08b5b0ada199c10e862b09d2286c63988db0de632d42f78c6d02fa2d542c48465017e1bcc536825d034102fe05f828d0cc102fe4708b8b171e2bc44a38c710fa62c7c864838116b615b4333821d0c561bcc65a8c6d02fa2d045aa8cab09ba2b5405f86f318da15b43bb8491195d02fe05f8073123232046564a078bde00b248ec0e912a11a1619b84e68bdf281c12b89cc805b31b42f7802d05c217c615c81a71749092e12e821d0572218c342835d138e252412f85f1154d0686268853f0f0e27440e082b90d0a06844e341c198da07cc0e088890e9a092c48e4cb595f216d45728ae701f2097414a84d10cde32ce4878784995f0bcc864862b02fa15b457884710d1232b44e288c9067e2c842e98c9f120603e453d4cad88e21a2445684d10ba603e459cc68912021d2a2fdc5fb167132ae864898b16b22382078c0f10135319624a8c64827f12ac0e68067027d30be7d98c2f194532a60e68033064d28265048b70994f316466281c6960311f45804ca58faa0c9a4efc96113be0f2a196c34b0659328e810871f0e521cb436783bb07f21b2486090ad131a27e4650c6af206d327e2f18660826707b41678132993b31c457281a919360f4a53dc6a30ea21d2c0558ad108490886110821d0641184e53e861314f52a4e5498a9b1901212635e88490d810c4e4298312875b31c42ba834b07950c6e1d687390636190c7ff4c5b8d562eaa363c7ab0bce1cf462d86c6993340cc2f9456f892e15ba3f6c95f18e10fae56c84748057013c01543e387c6211a0c0c7ed030109c6543827107d52996638849514c9325e09c82608bcf428484b90a90c2a430c2f34a099a922dba503c24904b62c7a195ca09140e0caa253c2b3094e00de49b803698fb31b40b28c7c930731cc4c1842698ab1b6c6368ea91d6231522f0ceeb1e0e178264ac05f00d6109a649c1e118d931861c289870bed119638a846497df175c63046ab95de1b6c7588bd11dda1aac5f7826e9923232429f4bf3a0121ca45f948ef91de42d204fc09f12d90ec61d88468991f227c3aa4c698faa07320d5c1bd035614da305cad90c15212e75d8ebd18da212c634478398ea21343c14c8d909a1942635c25305712e8e63a8c3f145213da265cac31452132a5a2c1f7124d2d0e0fd8926921707a4409455d92ea040c55743558aba0d5246fc6190c4231fa0c0c62903011afe16881ed121509be57786db1d622f44359826f16863b8c3568365168a1afa2a8c55111bd284e57284950f351f9610587e494131fb4504832a8e8f2b2c34487468a2f04dc28b84e6941b0c8c5d1465b98d6196a30bca0f14250bbe3868a0c85cb153430b82e505dd25b609c896c90bf1a24409441387e2217a204c4130811322e09b84e509ce149442c4a6384f61ac220ec41d14c532261e280d1079514f64be853c86c3125c1b049e592c227941e54c5992323162238c911109a11c2643c5f50e19321645382b884f30f641ef8278990704ec40a413f827e0ada63ec1d9039931ee02383e9108d25ae7868f0f0b82297c13e83e912d5038e071846698f320f454c82b88f8f0bb43e3427998ae09e2309c961035104065e7861307ce040463bca5f0d8131be10781a7138d31ae6208c7498a32a24628445392c2114a5b5c41516d60ae2052c14711b202940e54c21808e08ca0f7c20f184104a60f781288cb731d4578865a88e323c4238449982fa31aa0bcc179056601bc24c4c6b8c56151a634c1e1056d165641e8a990b29319e33c82b898a32a1420a868718a13196078846c8127024c1174c6198ae08ba62fc0031645)) (q (ReplayFast.packedGroup 6 0xc740be85770ada047c001802119520bec12b829503f227440e5876303d22e0c190411f98e6193437a90c90c5600c418e817d0aee15b408f90c90b8e31ca08fc2b717061a2408f825703f214c434f89b30579047e0e685d30b86324c47888128237106c19f87f08167193437a8c71219218ac17080b101662b8426e811b123224442e9411b98e22b84864820b14a621f420d8b4d05722d0412a824b1a12273207cc0690a5a28c41918a2f0ada120a019ca1b18e628cc51490c90c56236c034852d05ba28c41918a2f0ada00b46a282a701f203cc263897500660c8c2b6811b0f9a123208dcae518e6432426382dd12ea15dc07986f301f205f408d844905ba25d40ac8ae50de631cc19b81ab0855046e26887850f0e24644e8832718b20c74333813b0bbe0cdc0e1876480672b7c23d8ad108e611e401990c90c5605a2019c31d051a1a240e090c90aee12645c286f302fa00cc0d087d510fe07fc11381d50d122e140ff890103f243240be811f043a05d417e81b918fe0eb4175811b0a7907560e589d114a61d6463841a1970a1bcc864817d0aee18ac4578c7115c225f426e8a47034100ce0e090c902fa15dc29b81d5043a222433384830f4604ec01981ed008e177c19b8517046a24e2153c2a7145e01a42b6852d12320bcc3e9838e854f4324315817d0ba614c214dc2570ba50a363e6848c846b029c119421d8d1243242bb87d503f232a4190882903c20adc17082b9115a25f43ac8c7083ab24146348888838713ec27341c1865e0d1a0d5c20909b9064668489c882eb07540f28320814b31cc2ec843912c901a651490c90c5600b450d8c73146228cc51780a501e6247c0c890c91466286c63980a505b200b41c485450a66150433f81ab13a205d463682fb11b201a43ab419191b61f2427485f715a22b9463682fb02fa174c33f8c711316052486486770e360644636816918e223c45c181bb1162172433540f183ae242a034c2fb01e643243158a4d006203c41638903059e12cc5c1813b102613c403481b28357029486485450c5628c45178c6d116a06464c5830f140905ae1688c3a814b43240528385070231c431e8b5b1071029651490c90c5600b450d8c73146628bc0c88a2f0292286c6398a331452432431588db0ac21bcc0168d4515ca05ac2c48b5b16822d640e08ae7035619fc3c5867b04960a348648a1b146628a40168a2f15ca05ac5ad8a310382124c0528c6d0c5605a2052cc73219216245ad8b4116b2070445790c918e618ac46d81490ac219fc3c58531043a31b40be89d10f46070437987f5116207ec00489030a8e1a844ba8c6d02fa1e2c4e8867f11b202940a389190542072c0e1813b0642246c40888210b1e08d2146c2b90f3622bc146419195be17ac568847913160a6c4c58c73219218ac46d867f098e31b42bb8499170a271419f817d02921584379837f12ea051c0c890c90cfe262c14688c083230a9c4e88175155a02940e582fd0542070c09d81910642246c4108234854f262c460429b98e218f45ad8838852b31c4570891905e6154c10584a4851b244410e424b91a209544e4421d98da05f44e8862b12321d6c46c8975057e16d462141f39186163c5b681a68357432431582d9123e06ac07a81831571070641c8c7082d707040b58a2f14620c720b5cae5143631cc016816b005a4324315816918d905ae29881f3143628cc5148c73219218ac51781490ac219f429885750de60b6448c88730f0a061c636817d02d6247c07a8ab882d728cc0b541f39316432431588c118da27440be88d90ba622bc4ba41c198e2264c31e41ab86660dfa0b5cb830eb21c0401889750b6a0af4456890316da134205fcc7117222e62016c0bf145e28c46558af118da28a450d8d45146643240be862b005a07ec0048bc7109a20ec5dc870f063a19ec41c878b18e20e042be8547170a2de45c58b8f02d61f4458f8369044105ae636857d07022744315817d133619fc3f4870f0de631cc0b5891905da0bf417981ab070218ac5838cb50a3a070452384d083831e143a78ae5037a17142f782b883572c7c3ea81cb046a2be45678ae515ce284c3c2828d057105ae1c0862b18da1fa40be82c31302240c3ea893b163e32d40dd874b043a0ae2016ca2f14620c7451490c90c5602fc0a48a2f146232ac6368a1b18e63514519802d03821f440f982fb054e05ac48f8c71049624740d541f383821f5401680bf145e28c465581f321910a3654a88c8846b047c63983810c560f4433f82350eba134445684790756113c215843b09b908d63c2874f0e962b94055890315be1a6452a847b01a2013c63f8c570bb208d210ecb2f119107ce502883913a2260463841c1805a28a4864862b017e28bc5188cab15e231b450d8c731a8a28cc50f8b1b163e31c45a08b8b171e0e0427486f30e4a12fc4888a050cfe095c33d88f51122274414b821d19222b942e2402d945243243158af118da05f405f8149145e28c46558a1b18e6351451981f3049600b45178a331452351450d8c73146232ac05f81f3049643243158149160e070423e80e90f8a2e620e0ca2f146628a46a28a1b18e628c465580bf03e6092c58387d1219231b40a481ab173100b650f8b1b18e216245a08b8b171e0e0427488db0de6158433f867b0f16274412b821d121e1d6c0168ae704ba) (ReplayFast.packedGroup 6 0x1c8e3798ad9092d1c6e48886f304151ba66368147064f160c19346d98d12203a355c64310451a8e4e887d513011a4e6388ae10fb11a361ff834906290bde2c382f68d171624627467f8faa171a33bc79315aa1e1232fcc0f122a2e3c32f466b952640a2332c13714d519265f28bfd072918f663a8530895b2b2c25646358f520ae2312c3250789187e3fe88388c1b28c43cc45fb95fe0c8c29687988a8f153c2be85468bf322bc4ba40af98da075c05745ef909a25da2f5c6891021179e0ae815902be30545b545d9809626aa2e7cc7515e20a32286c50d21411726018899a880f1e5c47d86d91a361d1a181ca1b12a231ca072caf3065d010e638876704ea0c0c203403781ca010c01b45c798da073464d81ce87d71bcc60a83ea8b8720f4490884a8b5330fc51a8a3700520c743a445998fee0c045578c6c843b1974001811a816308740a082b6813b1ec420d4097813a02c404b437786ee12622bac3771625110e501844284c30cdc13045638bc619822a9c33b062e108a2a8c56d181a268a2a1cb91168d15065788b9111d114fe604828d1a4e194227dc2d100620b12278cbcf200e328a263c6eb1516303450d8c1f13c512fe3ea814b110912ce116868a894b1e7447741998d4606ec0cc419183222732251c2df0945123603082b2890731d429684f6846b177c11a44659542339428b444f8c3e31d2224c90311da0af21afc35f1d76037c1888e93199a3af2089c795022504563ca8114883b30642fc4405970a158a028c68d00a1014e3468c6300a505ae074816a827f04fc63643bd98e62b2c202417982f231b21b2c3bd06c9102e50b8692877b0ef43554037802200da1e9c14908390eb61de8c5a8203040463843ab82a231321bfca170f11068647881a081f3054c07c40bf828602fa1b3c2a3191d0d1e60985e68667244441a432f94321ba2196ca1b12e50c8663a86611a8a0d9a18fc38513bd0c4e1b6832c858f28dc1894129897a04a215fcae513c9059e1c18166854f22a4623429b97d223f214ac917167d046e08d9026851b28ac63a425b829a054c63a8c0908150086010801d1095092e01380231095040e08187e6806b0f5401a83ca849304e42af8624848f323463a4227982a2152112c2e30cb908760e68ca915ad084663883d319360f520f9cc09150107c6480866483b731cc19e858083ab240c47882c08383177c19b8c96837342f487a8722836b195c1b441ab814607c411841a192062c820bac85d10b61d320b4c1db039903e618e8b8301f1047e4148812823740a44dd87d6806718ac46d402d98e60cf406c402b806600b401590c90c5603dc07a865718da046c1c0895f18e1046e1b4811a806700ac16780328237257c63840b3856a2bac2b0867f115a13443a54033a19200ac019862b02e62d2a019c02b005a29d45398a291a8a28cc517803318da43240b9862b0b3100ce86481730c5600cc48c8911057d00ce86484910416257c01989570fa6134408f40af80ce1112019c03318e100ae5178a31005a258450d8c73145228cc864802b015e0b740d0891e815f43241bb831d056a0b640d58401107231c463680f502fa15f455c402b8d122e0c5178a31063a00b453a8a7312c2286c6398a29146600ac0578919016600245e38bcd0ada213c4c580a701de2de42c4898b0d120c74864856110721aa433c8c7118da27441c080330b6e12643c28169116605d426840b3805a29d405780b318da1f4c12b40b3945e28c405789190d122e0c0168a7514e62bac077811b023e02cc01641ab8c5643220bac2e30825047e2b08784823724642688c6d05e61fd2077c24704922722057c02b015628bc518802d143631cc5148a33015e2bac15a90c90c561a2418e89610ac220e429886a918e231b44e88381130205f446d85d30342020c49a8957120622c42688750815f4324315802b005a258450d8c7314660b740d080a30eae14c42e985430eca060a015ca2f14620c740168a7514e625845148a1b18e6351451990c9023600ac16e884f15fe0a3431581a11706213c34490c90a62047c05784a9136624646368b2111160bec0da80ef0b1e1832057c5d302fa31b2015c68917060c744b090c9056a2bac16c878b13a200ac864803312be31c2015c8390a6219e46388c6d070218ac0be8afb0b6e124c0ba90c90c5631b42be83810d122e0c18e896118e62b442da85ad01ea195c3b2849912ea1534015891903e60c7c0b4402b81fa31b40be857d130216a4041802b126a02bc4b341758b9e271c49e81ab138e246417988c3057231bc171823f0fa2240c47d841303f605d444341ab930216a43ea802b05c20ae4637882112062054161821103f6096a0d0c9ad01ea03dc4ba86570ec905d6142864882d3230c2c788b10571047e42781f918da05f414d411b8e2a28bc0168a75219215842988c6d02fa18ac42785d30fa6095a07cc7c1121902ce5148a33219200cc4af8c70806718ac0194069896218ac1c0855080670e04274402d98da01a429682dd14620c8c517856d219218ac0168a1b18e635140be8033070a0e041c4838b0a6615041bb8757135a31c405980690a5a1f4c07c40b380621934051831d0dea02cc08f87d50296199c12b8491111204ec2e98211044a31044898c9f0466283445588a909ca2e34337811a823f31cc32686f52192))) (q (q (ReplayFast.packedGroup 6 0x3bdc5dd452f8d122b0c4e3436b98fe211c297433986720daa42acf0118910bc61788b4f1d52307241cce9318391c7635b8bbf0e3a3a4a198c6f906610c1e3eb8306906b3f945af48239fca2fd2385cfe50e1520567f18bf48d6728ec359480d94763f3a404c9e10d650e4e78c83928f073c645d5435f86be3bba005c35f0015037e06f8eee8db7037c77846b981be002a323c6470d711aee32386ba8d6f191c776463b95de1ada309caef0db50bc617886b68ae3260c2b845af987e16ba058c0b118d90ac615889788a37146c63a458195ca16022a3c3710a8d154e2a98c7289eb30ac30944118a9e18ea1e9c4f518e90dce0118410860728a4181403786e600da1a9c84f07a50bfe3c18c7482c7058c1a940ed81da0bfa1d5c14d0755200e5648c74853b1e9414e45c3944a170a32fcc3d0cbd03964c280e4817f052405f40f9829e03e23ffc97b120d1d56649881286631bec3aa83308fe32e0c3f4cc3f130e2dba3dcc9930f711f5e17886da8f731a5c46047a39dee19143bb479b8a5a24aa3c1cc4115e21e0a3afca2d16f1010e17c804286a7051c1a9449b8d5a30d217fc3fb05fd06665658198812f025c15b418b8312062a182cc6d12321f5465342f7860a126c17b474f82b60554537474598be0ae23a1cb7d0c9d1b1e846909510a21b241a886c7077518ee5c286890b35180e301863b217d1a7647c869c8bb70bc474985da8757054c29683aa8e831a240dd473598e20e042db471d906631b2372cbdb12c62f3a361caeb0f711a9e0fd88ce8ce302a454f43e598e20f941ea4659946631d21a1c013001a100c1a14653979e2d8459586c28c7f02a4048448b80422a645d7402d98e6122c016462f866a1392306ca69176a1bac4538888808b0acc02284a68b87214c54b45818de629e22b9cc73014616022b8c429084e2b4419f89ca8a7b18ac4cd451b981a0d162b6865085cf303429c42b191961d3a154c3990c5e0eea152cb8b16f62de214ec2a9054a0a74158866f05cd0c7e5658784858f3f0463886b30e122e7c4f0406d98ea01b461f8a2915b21c4c60682c7157a265c5788650858f1d147078aef18a903761f283e280db0b1c06e88f11d2601b40828c6c858f388c1788c54820b059445a406d820a31c424a80dd01e63a4c16382ad03ee07d4088806d058e07ec6188c7480db31cc62a8aef00da18fc70742c781ba23c40798e9312060e44636410598ea03744788e93101a200c4818c6d18aa0bc457786531c46383c06d82fb0e821cd41c881fb0ad618c42b98afd0c1a0c7a06ecc750bb60bc47118aef1c1e1d0c3a282c7020a28cc50d8c7308fa0d140828a31145e0c442ed82f11c46170c18e8a1b18e62bbc707847d146603747548eb117a23af4404831f0ae618c403a8b910b4d0d166388b01070a0dbc5c180d9067e271218fc32315fe15c2082c5db05e2388c2e185db05e2388c5778e0f01ba0c44481851b0c6214f44788c6d098205fc0d8831f0a7a176c1788e2315de383c1a2831118da037448188f1098224dc0bb817b02fe146c31882c70c9a041431f83851d523ac45e88ebd1012282218fc67118e63aec75e8659035e202457887a30ae631c424a831f0c1e3032338cbd11d523ac22fecc0d188905ae17d816a8b8723c43e68c6c81a3205c06883c48a7b146c0fd8631068a176c5778e0f0e8200c416c86a706463034328451b868a176c1788e2315de383c06e890318da23c435088b503ee24da1e7c48106de2c0a1c8c16509810d161c882c70bb60bc47118aef1c1e03743a187450e820c4448188f911e2240463687cd17060d1463687cd170600040fd86a7079e0c741c280c906fa030c2d389c718e22e5428d85fd09ea0e5463985e308fa1d7a1e7c1fb18da005c00880dd17061f243188c37129622d463981b109ea14f46388817018e13a21a2c4c1068a24bc180838506fa2dc44e38c71171a280c1e78ea9107a1e5a1a2cc6d05f6005c00880dd09821a8438e8301036218c47548eb117a23aec75e8a99107a20ac1e78c71102e12541a2863f0ce2170a27acbff170d0f3e5c1897d107215cc1e78785138e0c8c15c89ff13a6275c37284f514ed06c60d88ea90f351f363158a4c8e8f31c424a87468f932bc4508479b9d761e5a1c8c3750bb62bbc707801700220b1c1788e230e820c443cd8c17080618c4315839118e225f47548eb117a23af43ff87a310720c8c353479b8bb62bbc707879b11e20b1c1788e23062231b47548eb117a20374240837518e62a6441e87c91d760bec48187cd0362140c6388a65018e2c323e6c2c503f630c23e4cb0318e230343d7479b8c561e6a3d1c8090ffe2dba163cc3f0bb62bbc7078741058e1cd43a28a290f46265c60689f28f472b6455e479b8bb62bbc70782f11c4623c406d88b718d91e6647d88f11dc63c8c3aac5e10a011c1e1678bde8e0b2b443e245af981620ec57887810b5d104600e802500c9103e208840f04610896112811a8cd719ac81340e388fa038a359c7050e0e2cac7e6455595de1aca193c14b064d0d9e50089ff06ce15543aa47979d622f42160c1ed05a20b023cacc751882091a3c4cb1f1a922c723c2c68914451dde7828f1a8ecb2e0c42f4761874a3eaa3adca990b851d26638897d0ee5110e34a84428a7f14fc63a474798e20d2c5334327864e31b2392cc4118e9) (ReplayFast.packedGroup 6 0x2574604901300163b8c1af86fb21ea3c8c2818fc118e2432422d836f08c6113403c842d01b23eac81e85731c1e2554088819b0e022d3c8508eeb0bc214041638aed0bea07645438c1b203e1c7c394812b200e2f3c7e48fb303b62f0450e802106162f0a0edc72d0d9e0eec1fc86c9218242b44c689f9206a087441e8bf90fa22b6c3c482231e1d04ae80f871f0e52328480d8ca313f242d485b812b166e17cc10e903083b3007c125899917822fe456d86111f662a747e48bed106a13c20e6c28f0f8e315c11b408998da01c417d8088837b0b4431f41ab88fa0362099cee306be3c8c0ce8eb104962f4419885e10a020b1c2fa870d211a3bac4cc8e0f0562066c3898bf9207a2b6c39486b10d8209ec5dd8e9302663bda0cec3110fae184c7498e231c1e0b7c1c8419b8aaa3a4c167839102b3388c0ac416980da1fcc3fc863115e214b4146415992461ad2096cbd111c60bc2095c3c117b9049603687f30ff22bc431880d38a5a14fa068c6290bca1982036cb830c622bc45b78107131601b442284830f0101b65788b830c622dbc4c581070ada2bc43188b8316de262c2818c7101a2125424187bd09ee28c419090f512461a2460485631c46123c096844708aa2b94658901310fe3ffc6398b75171e0e143f8903d0c9e31b412c8ea921921bcc29883530fa6095c791813b00da07b44318e93024a204c09582d10ce101b6846813b0a623c8c37989230d123b8c1af90131ffe3f046388b831dee2214444890f052619bc0368c7305a202a406c822f0ce20cec19b8b23055a006c018406d9c1e0564480880b100a01b4335860d1d263af4198879909360d943848c2501a505664448c730a1616fc05581bd084a076c36f833f067617b44e188b911a21d1209fcbbb11c61aea095cee31d520d7c17883310bc2140416385f51dd6069487a89230d123f04707864715b6309409f8825025504fe7718ea906be0bc42f085011f820694775864715b6309419882c70bea07b48468c711d7609ec7da88eb1f92208c803901f19421c7c1db86b1204e40a44dd821d062e199414c813e825707b487a861918da07940f5836b11be0a64175866f04cd0496771835f05e20cc42f08501058e17d4846813b1f82240c48088f9100a19c43358ebd1c1e1c34137827b0e522242069c5f505dd03465c186311d52002c0d58ee306be1bec43f8c7315e22dbc1c287f1196230244c5810702d215b4530846d08f23eac2398ad10256158c77b8c6d06b2383c3098eb10d12404c7ff903d0c9e2dd42818c7104b23f04864862121ea13dc2418a3105ba1ef41a987d3211a090c0698e930aaa2d3c2f08eeb0e063c0406881251dee383c3098eb10aaa2d3c7758f0100160d7c37d85e10e0642346048b8f1f8223c448088f9100a1e64791866b0c1a3af41638aed18362eec2fa87170f061ca445386b1154a2ea40908624824b204c07881e1105208746198baf0e1231242fa8aed0e1a306c394901f206a27e44c68733212a17cc818901b200e2f3c7e48fb315b617bc79140d182d23bdc0d58ee3170618c47548af118da1fc40838b6f070a262c43f8c73181232c41ac8e0f0c263ac42818c7104b22dd4344856d0ac62984236812b15a211cc310848305ba13dc51883530fa6090c0698e930aaa2d3c7758f0100160d7c37d84791f561784381908d0f7a43d48098fff171e40f43278fc121923aec5dd8393058e2bb42fa812511e2240447c8f230cd61e0c3868729114e1ac45d4832501a225ac1e241258c6213dc5188c091026142c1c781bd121e1b7c37085910c6620b40ac81a306ba301a069c13b18e631b4638816510160b3c4a080d318e606740cd81d913ee0acc19b84e30a4604940e6876281a731cc6368c71015e111403782b30a161bcc19b80ab111208bc213827d050e2c8c06983e518fd090e48c838e839b029c21341ab8c622e0c5788b6f1316041c2b68781090505a63188af1170631b40838b6f13161a242818c7104b206ac42288fb05e6120c07c84870f8205a20d5c6311706041c63681ab05e621fc6398af116de0e143f88cb1181222a4530846d08e62b44095856313160d64344850318e209640e68c6d055a0a643448b8302ca17ac09d82310156142a0e6c50b0a62188405581ed10c617ac409813b046631b4423824303d60732133d08d03da06947078ea918da31c4491850b015608c4119829f04d209b44238f23043a26240f58adb0e1a388c75d872914c506ae43f8c730c622e0c5788b6f070a1fc46588c091152298423684791f5611cc09585631d52002c771835f0df60694636810713160d6470786131d623ffc81e850318e23f04864890311e218047918863055a18844aa8e9306e643d427b84830aaa28c45a78eeb0f320b1c57685f506a604ec40281ab04723af4846893704da099c1388bf90eb2136c60d8adb214230ba454cb830c622bc40838b6f131615b2453c6c10d610d6623e846d1466146a0b4c7d5103605940b441bd86b21b9c0de888891233094358487f95e218c45c18b6f1316041c5e5487d87420f52431c16515a5217e5c7898515e218c46398479181228bc4ae896f0c9626e44de85e3084624b405586110a160a4448088f919022b5442b4437886e184212cc5890afa2dd212ac25504b227221f1c3e307da011a42ec501058d0f8e1f18c7a90b7)) (q (ReplayFast.packedGroup 6 0x2bc412d830f154624422bbc4630759155e258857706ed15065c886f6893f04fc24f452f8676212a183c30717a10cbe2af832e87bb05545e742758cba20741ee409d982a09d404e45258072171a291c6870f75147e0d1880e8a1b0dbc5bf44a59dee191442a435d894a1e7c1ae44f180de0afa1bbc54f06ed088e11186c089831ce439044ab970619e46354463907a2a64231449f8d8223aa0f1c81503c6208a236cfbf18e23094236448d8222123224ec1551739057e78788a51e19055e013802504b105560aa815714d105760ae815f14d1121e00e801f04b111b631b8c1a88c729fc42544619f56304430d882287cf2f3c3298a0b07ce1d6c35e445998ea302455440d198ea1e4c3c880d088ab27443ea81ca812f2fe41a240898112025a228cac30e09112e63a84f712fa28c4225444d8ca6401a223c44d107e050c0a78446825b3ac40964275982a09d2226c44d108231d2226c91111da31d46208af104b60c3c38888e4889731d46208af104b615021a7c8210571063e0c78ba4841b257c5c88b25041a0d3a223cc751882120a222cc7515e2251c241443d8ff6120a1bcc017002a0de460b4437867e0cf40c8443390da099a216c3230f350f761ee865c882f30941ac440d9f6607ca0a8cb9102a1063649186b6831306340c4881287d32efc5fc43e590560d5a1eec81f0cd50f3619f866c8767051c63a4373870206d20f9c80d03e50dae31e8f22851728a4145436594362f821aec79d0c0e1e944774359983623dc41a4345834a2b6a197c33d07650c963728c10862f3ed47e088eb1f92401c41190210e3e0edc3219034860b2a8424f430188c240f2177c7a31dc61782175c31f0c690b162d68ad113dd06ae0d58c72856321443bd429f95a211a2149c95b145e0a3e570822685172b0c3ff427d9f6a186a138c91912220aea137c7d1118902664ba87c70ba5024e04c809284db160c044426981b6127204dc0eb03ee026a133c88b060a222212cca87136d095e61c81e30e15090e813811b081a08de1348ae884471d6c5dd41f3983620d40f1cb2b1f91077e18a8ced0799076e01b82b28327064c25541d9870215f424c41cd89362e720dec6cd0a15006e0c2801a833b1404576419b98e2005c00a81110e8d05a649a8b290ba505461458770828f310459e41338602072a095c63b169e3aa42aa412581e60bec15d411f8d0e047a058c62b00db18c4578806d0ff204945c1863100da1fcc3fc8af1025601b43f987f90a5a01b43188af10ff202c4085412b96ee2614296810a824b31cc5e58985065d042e6058344816301b409287f719621fcc3fc83010c623aa46368af10a5a2844058814705a2128c26081508163140c638863118da01b43fb812502d2178c0728af116ae1fe43f9852d12de0cfc0958589211a076c7548cb1142206747588fff11a625748098ee306be43d430c86211e460c047e090c9169e3bac2f0850101623eac4dc89bd0336088c0f58c25037a3eac1ff827902161d841ee8137026608e20dec43703c631b400f81bd026e0764814843b086607340ef851f0aae16820e6c9f5039a0b120f1c2b700ce0f14572885683372bc40368b570ff21fcc296896f02d2178c072833f025602c47d58b8b10bd05467498a70828f383c0cd413389c614944fa412b814e04ac21e86108257109c6798422816316240b485e315e201b45ab87f90fe614b44b7833f211a076c4ae8c090c320c04636850318e204ac03687f71e46049477186311d520d7c6368cb115e21fe43f9852d142206747588b4f0bc214042818fc115da03947ff8331058e17d4775858902d2178c5ab896f067e42340ed815121ea0c0463890c908fa1144225844715a211e481e86890d8604cc20b80b1082610dc0f941338bc62e3c5c5842701561844285829104be078a095c12b216a42dc2908bc1143a149c03381b715ca0f1402783e9046d04ae03687f71e46049477186311d520d7c6368cb115e21fe43f9852d142206747588b4f0bc214042818fc115da03947ff8331058e17d4775858902d2178c5ab896f067e42340ed88d3202643d41808c712192090c22f8455207a04cc22f903d07f601b43fb8f23024a3b8c5c186311d520d7c6368cb115e21fe43f9852d142206747588b4f0bc214042818fc115da03947ff8331058e17d4775858902d2178c5ab896f067e42340ed90f5060231c4864840d044607ac7d98fc9106a02c40954133a04e24b438687290d12051c7eb8a87134e04ca0a3cfc118e2306c80f903513f22634399872f212a1b3c2f983bb20620fe480d86c9200e43045e790ad1f9242847d9870103d6100c0a3884a848701b457887f90fe614b40b485e316ae25bc19f908d03b625742658adf15ca089a11bc7c7088907ce4c883c483c7240447c8c8083b33aa46368c7102670b8c04481c91c461344099414780de3222058cee3003e009c09b81d9012208cc850828f016104ae809800121ea32c46368c71150e2f3c80381e302560ffc20980fd0a5e0adc81e80670036328c0e582b3028e4282095cc6d18e210dc15b8067078a0c540e584590a1a40f409541e392ba31c44d88437056e019c0f181e7078a2b9424781f30876237a111c437109507ae5fc8adb0f0607860d2885a83b718c47548c6d00da1fdc658812515e21fe43f9852d1422067475880e51ffe) (ReplayFast.packedGroup 6 0x1df61ae877d0b2d0c36850908d217a168c2cb8739090e0f7c18686dc8c8b1874322476397c62e2226ac2d307b5102e61f84d508150d067718b9d02ae121c52f834089670884259435998360d640ab848714be2b6a3b0c5df0bee2504457838300621c1a3afc9971745180661f8c0d09aa102c4278720868f423423586dd0e5232643989095068e214485487390ef6409c81489bb217a2a7450e44f39c1e1802197c3a9074213cc1ea404b80960cba300ce230c010f0638b89450e520f023a3c8c9137d0bd6707855502b20bd4749434192460d022f9cbc10be51d16803826a82b3383c0ac462f83ee00c43bc862e8e77388c24d4733983617ca397cc3904ae0f8447947218b862e5a0f0cc4903c20e4a336d0090cd91bbe80387eb20361bba38fc62b030a03dc2e943c1a12a0f0237bc5a50dc611b44fc90130c8611ac36e89450e72425439486f68e3330fc3e4463b93f2423438b8945076e18ea158d0a1211a404c321846b05610ef620a83bc8b5f15b4467426ba11a404c321870d0fd6406c39489f9128a16ba11ac26b04691c2e191851a837343040dc460192460d021e0c5a10782180237ec1c90d751bee3c6874c8d6f11ac80d872908da27e42bd83c307760d7c36490c1095642544a28c990d6e0892158c6dd0e52251439c8731212a185415846f98e72168a37bc3c10e7a1684560463ba11a42542d088510d920d7c31d82a88ad731cc1fd857289f711ac7ff830f0bda401c3f58bcf090e0892227cc4109ed0d9681e85ec868f1cc41a3423ba18208ea187d01308d6406c23685ec85ab1bcc6388ae10fa616cc4bf87ee851f31d46068aa8847742a40dc4143861e050c147816515a5050e1478c75028627ac6058af105aa20ec5308c7302ce03a437980a903560cdc11d42d582860a3c36f816701d227ac6398c7505aa18c449781f5174108ee63a8c0d10760c3c16a816509f608ec44d8536847704e422780310475050e4f58c71028625f45c88c7515e231cc1b286df0ad506e62bd81b88ad731d4605883b14c231cc019877086cb31d43188c3f11b628cc3354327970631d45b788030fe61b820a1c30f18ea1bdc5788c71172220ec6058a6106ca31cc1c2828f17061dc419381430ad61eb448c8ae5184d1bde63a883b061e0a3c318882712323004638866b017e14b21b2cbeb1076302c1b246ef931e1792372c31d12d11b3e47d8764864f18ac3188770828731d461f83270f022e440a187f90ebd16a63f985a8851f31d4578828e88b327b44f48856851f1164147830f01d218c45a2428f851e116663a8c091006286c639847d145e28c418e8a330dbe03a422c8c7101621f1231ac95715cd11665c8896887e7406c58287eb07e50a3e18780e90c622d0c22c86350f020c3c0748c750c622d0c22c8c730dbe0a3a31ac6df18e60c3c31880e918e211f43e283f70d9e1b94377800f0b91179639885e5078642d485b83990a5618d41af46ef861e03a43188b830dbe31cc638895108fa04442348ae506c2174a372c30f11690a3e4af8293051e193c4a880be8dc328c45178aeb0fb90b3616687b68a3f348440c43618de631d441d8c0d0a6e246436b836110d2219428f46df98ea28a461f8af10a7d1b3e5c1817f0d9e261c0be8c75187e282236bc9e718e916b61e185ac8d9f1b3c4c28c751316211436b8beb143630241ca46d798ea0e14074817b02ee31cc058894a8d9f27ac63a80e902f605dc639840308fa1b3c5c1817f02fa31d45c885a68d9f31c405887c4885f3aec75e807f109607942174043855e010c3b9460395b21eca260c6dd0981002e301800a8ccb19940954675a1921b221f5ca2707d516760be817f1411093e48789171901018e12780630b3a095407786748d7b21640ec46b98496096228fc16f032a203a1b0c3610a6d10d677b86ba832f065c28f442f885e10d463f46b7893a1b7231ac21d0c69074e2c181d28d631d8c62982b68c531f0c314461ba026186a306c71717f60edc3064601878618022d6c5ad077519b638b8bfb0bd919ae4af828e8ccb238c3cb4653a03605545d8430785e2238c183464f95c21bbc2d945e58e6217922d7d095078212ac42883c30b5d191e803861a8c8b0d4431fc35f073118ee1a886378e6215ec2d290a08c6b2514364909510a118ce84a84aa8c53047c15c462592b2215a30dc46b20361ca4221860d8e5a27e41e18b050c030eec86085ac8be71fac2f6c72913f21cb458285e5878643042d7c3990b5b1b241af45a38e7642fa1e0c3c10e5d16861e090ae8af7263439744ab931a42ba236d021206d11ae80f87188887407c81b443d8df21bf21fcc6b90df50f0e87a86ce871b43d436b435fa1ea0fe2075cad10c622ac4235400b8b460d7c1888eb10aaa2d3c77586390a022bb460d901f206a27e44c690ad1e022b6c7d98fc9179e401c80d90310be6425485490c30c3a1eac00586fb0e0620242fa870d0e521cc41a880eb0af64482075c38d0c620f0a044c0eb01110f8e3fc84aa870f348c21e410b821631d2069c0d318e90c9e2d78c74855f110c638418d85e20632151c32718d9037606e83e284db09b463641a7855e0a8c507889f045a069a00dc38700350d4e2c88646806f003401b414f829e0d4a03ac63100e9105e20b846c8b2304ac35b415382a605242b6430f98ea210462084f71462))))) (q (q (q (q (ReplayFast.packedGroup 6 0x251484a8a1b1596428435087150eea118c5f6800b1ffa177c0c442619f563c8c63688331dc6383c49183071dd61ad45fc813f0202401c8048ffd0b86039450d8acb059e1a2418e82610d4e297452c850b1896202c0a7426195963c8c7d58fc118e231b459886a101561c543d08775133a2fb436241dd90c61bcc0828165059e04e481e8c0918e63ffc2ef90071282056c864802b070209841b4837302d2002407b891903ba17da12cc2870f8d068e636807301ca286c565864318823c8c7498b830d1230fc81e8c09202609640f682f303462b2c7e08fab1c1e184c77180df025617842808aed0f4a25541638eeb12464284638908d0e2a03cc3ba8e2315ea28742318bed012e30e47d9870d1f921ca45e7872d03c61fac4fc8b0521821dec85e90a9212a251480d9009173a3aa424d41a38b3224bc0ea89b316da1d9428586cd0daa02cc5b581fd0346301c52b839484b301cc50d86431d2631b46388c411e4630fc81e8c2d186e404c77b86f30bce3aa412c8c6d00e603942e18ea91dc6383c749812b1dd63bdc7808a1b0bce2b2c321868918823c8c61f903d185a30dc49190a105ba07d40bb85610d8604943ba85d51c462b6c336425984b23b8c707812b1dd63c045658fc11f56184c06f85e10a022bb43d28955058e248c8508c71211a1c5407987751c4628742318bed0d760ffc13d8c3902023ecc23083410e1a2fca12cc0b712061a840fb86a7022209d47fe8a5104b109ce2858b6b0d9a22c212cc9430bed02de07285c3063a1bcc5658b83185a30dc5b680b30332314442787d313c61dac1c7407398da31c45c1868918822bc46048c730bbe02dc864838116aa2da403981ed05e604a459081a10fce1c7c4d9871501ea25d4201865702760cdc1a6868514f62c943c688d680e731b463880b721922da40be8b5516ce30fc1c08c410f9a00ac63985df1ffe2e0c344903d185a30dc5788c090de604f40c481fb03ee1a9c60282590de60e0438a80f7054225d4201865700020cdc1a682270c1e2c6c572825505221f4c3518af900e627144e3872b065213ba12cc5f7110207765728579071e31743e9840a83131bcc5b4817d16aa2d9c61f838117062bc460482590bee24bc1388ae5120615e402a849716da06240ee82b90e1e15b43f1425982fa0e0460480f501ee25d42018657066e0d341e881d90a922c6c2e5854d0fa60a5a09ed0131f563c8c7498e0f1dc6248c63687cd1c460d4c77b86bb0202401c80d8ea90de605f463883810afa2e0c5788c0921423f0484682dd03ea12f433487d5027a2c6c56e886b04e609644b0895d044215b42b0821d0cf223044a282b9133a274434c909514260afc005890f08ba3aec1f28ebc852f1a2438a897500020cdc1a682270c1e2b9412a8af909a2271439585d10f2210ec3e3427395e21bcc6028c09071e222456e886b1232243c138829709a224d438a85d1120619bc1398764816f383c3098ee30f4a3eac6388c411e46255406f8e930256178428082c71ffe17d46398fc115da30fc81e8c2d186e248c37e8275034a07b435c83531c4603cc05b46b99ffe404c8508fc118e242341ac8adb08d63ecc0ad8fc90d72401a13ace0f0c263b8c3d28fab12aa037c749812b0bc2140416385f51f822bb47759013214231c48468ef71e023aa41ac855508d6056c803810117763af40108a9904ea17ca37ece0f0c263b8c3d28fab18da31c46208f2312aa037c749812b0bc214041638fff0bea3f045768c3f207a404c49190a1211a07d40bb81251c460d4c1ac846b02b6401c08086bb1dee069456d8fb31f921ae65e7848702aa2f0427d41019f821e0c421810082b7404c850901b08da056a336cfc11f563ecc7e48c710c263b8c3d2895501be04ac2f08501058e2bb4397908d143a118c5f6827b179e2e74230866c85d72e0c5b682ea8c832e7435c84f28bab3c347878641133a22ac19441998eca2b2c5c186890e82066417585d516a22d7457581ff15b9078677181e087230b3c1c846f99dc60bc4775839f06a607ac56d807f154907865fc81e087ff0bc47758e0f1e022b6c3c1815f0df9035e15b894f18e20ffc15b80d7042106e6850908d160a1cc464c9095215221440dc838d216a42dc1dd8b3706be087437c861c8c1b18c445a450d892a143224ed08d0e2e1ca4850860d0f3a12742cb454782fa195c2a3428d94360a32124cc73067a11e4124856b0cad1ece50d85ce8f57181c5c088f9120223ba3d2c0df07f11aae80386aa8f3f2b2c36a878d137d012e1ef804a8c373ffc846861b216e2cdc295821d0e2e1ca43ced08d17f61b8c2d6c9f9128a2c1484a873110a216b23cdca1b0b861c2a3ccc5df115e25040b641cd9f563ecc0e64647a142423481390291376190c54e8a1d1ffe191a3c9cc4b0456215a1f7c4790ad502b627380ad067e0fbc4e145d18d12174462182c28f230cfc0558a5b084d056e84689f9160a1ca42f685e502b628723b4c0f3092a17da12bcfb5101a095c3008bdb18211aae80d863a8c03078c23ac46b0bda0c3c35587ea88171da423a8560839b073460843b78c02052420541cd9246126a0e4d0a1211a1c5c80987eb076e27e458287311ffa31cc70789450562425485488510ef642f485a90b7166e2cd429581c9186607321a0ce0f06810bd6791841706b207ac78082f51ded) (ReplayFast.packedGroup 6 0x30d45ce401f98da31c4265903d15e2383c3098ee30f4a3eac791895518e6177c7ff892321423f0484680df1dee3aa43328eeb0bc23c0428082c715da17d41ac801f0272041416789411c46056403b86a1027e03dc0808373200e43241878a1d06161ae200fcc711e463f047718c6d1c1e184c3328eeb1e023ffc7d580df0bc2140457683590f4a255416385f5207a31cc0048923214242347498b830aaa06247078e930aaa31c47918fc11dc631b430986651dd63c047d580df0bc2140457683590f4a255416385f5207a002449187cd1c4604fc039810120121b8c23689f92026007a0c4d0c90046388c09f80730202402430d90b5061d008e45a849501e6318446a401fa11a4284582846b0dba1ca40dc8c99003e008c84a8bc1047504f65e7832502ae05743ad827a816f1b8c36e834708da308c5824097a16a42dc29384df166a2cdc3e384d1126a240c53d40739f563f0463880730042092c41e8a99175e30cc36240739c463f045d483408013002463a4065930a12b2005cacb0d12142c36686d5063a0baa004c6311812404c7d5892321423f046388c6d211a383c3098ee30f4a037c5788c3f188240f4791895500160b844dd893100ca04e441982cf02ca218c0828ef71c461bcc3bb8ea9060e14040ac8eeb058e2bb45fc81eb027e1cbc7d981010e1a078c39487eb13f22c140d18acb143603942e185e7031243242be838116ce2d545a48369097a12ec004816912ea1a7c602891905b21a245b585f111c21ed437687ca80cb002c1708c6d00e62b2c07280b703da01947fe809721922d9c5b481a105d5025e63680b705e607b4638807301ca286c7e08fab18823c8c70786131dc6037c749812b0bc214045768eeb1706002c4dd8025187e40f46168c3718121bcc2e185e7063a1d6c754813d0aaa0bd404b81bd1c4603cc0ea8b6d033231443b78a7c837b383c30987a51f56255406f812b0bc2140416385f520263f0463881c9039a2f120c4d01313761fac38686f31262428484681891ffa177c0538a9f045e07ec35382850bda294444490b71612183a0d1c86302ca0b3c09c90a1211a31cc7ff85df014e2a7c803822f03f6406c14288890a6e1f440b485e503824322032cacb17061a240128023003a177c032813d120606f418e4189a11a404c386872921421fac4fc8b050e623f0463881010d82401c80d8945056242545ce90a910a23f540aa830d0ef504f60128023003a177c11a8065027626ca05bcc6d18e201cc0728a1b1f823eac6208f231c1e184c77180df1d2604ac2f0850115da1e944aa82c71dd62e0c344800b126226ec1708025187e40f46168c371812404c49190a1211a3bdc05b85c30bce3c0475488f9063a1d6c56d855517761cbc7d981010e1a078c39487eb13f22c14398813d21921f345b38e2309e61ed4804901b128a425442881a306361854322413da11a31b46388c3f207a404c00589bb1c1e184c77187a51f563104791895501be3a4c09585e10a020b1c7e08aed12623bac77b8f0115b61cbc386872921423ecc7548555004a01cc50d85e70eb62eec08081e30fd627e458287310d8202dc1708c2d186e248c09e8ffd0312388c27990092036251484a90a910a21dec85e85a30c0e055418d413da11a42848098fc11f56383c3098ee301be3a4c09585e10a022bb47758f0115b63ecc0f187eb13f22c1463887a512aa0b1c39788f9124631b409e90071c46406c17d80f3056207545ce81fb07a62ed20d1cfd507ea29a45da8a0f0c462f8c25940739f823eac6368c7118823c8c70786131dc6037c749812b0bc2140457687a512aa0b1c5c18689001626ec0128023003a30fc81e8c2d186e404c49190a1211a31cc7ff85df0bea1c340c48e2300e60d4c0f6823506b2019409d81310fd6240c4d98b690b32432438a80f712ea100c19b8a7b06ba17b2039cc6d18e2002c63981891c46423461f903d202626ec70786131dc61e947d58c411e46255406f8e930256178428082c71ffe17d438687291f822bb4775893105c2248c8508ef71e023aa456d83591f661fac7e489f9160a1cc41f390072036251484a90a910a20e341cc835f00e618720c4cc3f188218343b4817702f60444201809a827b423430987a512aa037c749812b0bc2140416385f50e1a1ca43988fc11dd63c0456d8fb31f9231c41f390072036251484a90a910a21dec039d0bd0b46181c39c815515320f22005ce0f0c263b8c3d28fab18da31c46208f2312aa30fc81e901312463f0406f800b10660b3c0b28863020a3bdc7118ea9060e1ad477585e103c22fe40f5813f058e2bb43978fb30202078c23581dd1436170c2f3826102b643241c08369097a12ec004816912ea246434f838f05b21f4c204400b98da1a240398acb034643245b38b690016068428586d505d5002e3448073159631b45c181a321922d9c4e2831f02fa2d5400581fb0d122bc460586f3005630141ca84d101ca295c39589bf0fa61c54440838e801731b46388c3f186e30b46208073034643245b38b5516d202dc481800b0de631b40be8c710702286c81e8017026207d425e813d02d219a42a481d91ffa24643ea854d081e0f4411c82590a39002e8468643207a404c7d58f231d26383c77189230f9a388c1a98ef70d7604047e0831f0d122e0c3da85d51d521b0432090092036)) (q (ReplayFast.packedGroup 6 0x17842808eeb181604e4167855f02ca17641b78c3f18e63ffc2ef84790bea250409886f3038a432404c8ea90d6902666388c751882218c37990131ffe302c77b903d1e4618c441990a11f8242347718bbb03d6105c23581c90e52297c36088eb03ba401c4dd83f30345007e63a80b118ea02dc6368c71003e286c3e4800918ea302c5788539109e170c50d853101ca1024010856105b206e42a3890301ea1a82010cc7501ca062200fcc7501620024639833d08f215ac63a80b70de631c42988f2315e20dbc6058ee31c1e3a4c0958eeb1246007c63a8af118da28a45d181bd07d6214c085831d05b2151c5c18b6e803f12bc7118af506a6007c010870f0e2a11a43e28ae507fa015428d402198e200241f08fc11c1e184c77180df02563c8c19887091ffe17d480985e10a02105c235903d0de631d4605892318da071404c90c9003a00840ad9007038223aa0f0cee31d2604ac7758353073e007a0e6d08d08d61ca48508647200e1fac80d85ac83833aa424d41bf97061a2463a85c317021e8447c8a39149e292c1948395139e213c57540b7a11a31b4638800918ea30fc81e86310a62070432181cd20260f847e08e0f0c263b8c06f8e9302563c8c198870906de08d47fe85f50e1a1ca411090c90e2a1c3c2e18a1b0de617842808af118163bac49190a101ca102418e856d0f7a02dc3188c7106de183424a876f08a606fa05bce2315ea0d4c00f84170fd627e458285e52036401c47580b700060f7c0f08b6a816f42848098c751436179c2988f231d26248c70781c90eb602da110cc6d18ea1c5438785c30c6205f42e9891905e6088211ac7150c6211e41a18130844303946018408839b070463a85c3143631c40048c6d15e20dbc60581cd0006019c1ef85e70d122e0c56580e509920c7415c82210fa22b74345878883c324a43a789611939073663a81c1143618c46388009187e30dc61685311e4607342f390132192190c1f08fc11c1e184c77180df1d2604ac19887090bc2140481e836f18163bac49190a1211a1a240dc8acb099223e463c8ea90aaa07ac6128c390e1a08d4565868909922cb42cb81e10f5508d62f687eb183620547fe88eb0ed21cea0f9c6f3165a1df447c88ef0c462b544f141e18c462b5414e41cd838231d450d86f318da31c43188531001230fc605857d06ee05f425e84bb12ea174c48c82f312ea18c41b781b9120624bc0fd81f718ba0ec425341c198e2002463a8c6d0a6230fc1b78c73067a11e42b5813118da31c463a863100120f847e08e0f0c263b8c06f8e93025614c479183310e123ffc2fa8c3f18e6404c2f085011dd60dbc3b48af51246388c1a9801f082e11ac379903d181607148648099003a00840ad900711d63aa413d41318de618c4605870f0e2a2aac23483f715ca24dc02a85d30ac215b448c82f3180102666368c71001231d460586f3038a432463981c106de1da47119013067a11e42b583e11f82383c3098ee301be04ac79183310e1240f449190a1039a0ff41fb8937013207ec0f68cd103ea05a44ba891918ba11a204cc56b18e60fdc49b8fff0bea11ac2ef8f2303c242d485b85211782149c05384230a1e10c4098809883c33b8c1a981c914be2b6c2ef861301be04ac2f08501211a17b412b87eb0d82090c21a41cd98e200241f08fc11c1e184c77180df02560cc43848c732026388c2ef833d0bc2140481e8923214231b484683d113ba01e421586f9178210bc12b8ea904f507268468027004a046c2f941c598e60cf423c856b06de1da42a382d90e3e03dc48c82f3080211a41fe8ae500aa15420e0c2d3091106f63af8c7483732b2c3ba80e50d122e0413940b79d5209ea00fcadb12623b8c0f58adb0616118a004cc75016231d400f8009033218f47ff801f03da3bdc00480b718e22bc45088e0f0c263b8c3d28fab1e462554636883303f63f0406f9013174600ac0828ea9207a05643328bbf03d62fe45dd85e11f660e4c080880d03e60b1c803872f08d6056c323801d12621b0424e413f970616a43f840b7803e00240cc85310012404c7ff8e0f0c263b8c06f8e9302561784775801f03f63eac4918fc118e23c8c0f681f503ee1f242808ef702222e8c519802b15da3c0475484e9207a0d6471180b70d76071205bce0f0c263b8c3d28fab12aa037c09585e10a020b1c2fa8e2315ea002449190a118e231b4846813f07ce01cc80380b6833307ec6058af10a7106265788bcb0b86262c3ee401f803e31d2094c71306fd007e00f8a1b0012302457880e50ec6173c55a8bcb17062b2c387898b0ff20d8c5bc82a514ae2e3c3a3401f803e18f204bc7fd070d01de30083dd09f5007e7ff8c7300123eac49190a11f8231c4636908d1c1e184c77187a501be3c8c4aa8af1099640f400f81a510c63a4c5c1812b00461784711850106a60b1c5768adb0bea0d647d98fc900ee3f047d5801f034a3c8c636800910c63a4c7078ee3124631c46398af11706008c711835315b63ecc7e48fff0c26037c09585e10a022bb41ac87a512aa0b1c2fa868905e6132c81e85df214242342be8381164204a43f3817d03421c7c169897508061c54000833709760f448098a7b069a12642a4878f012e13ec015851b10ae262c3fc875d0f1501de8648ea9027a401c18790b5216e186c59a8b370a5214ac3ad8c330d5a) (ReplayFast.packedGroup 6 0x132c044802715ca1c0463988af12ea0acc49b82d90ba6246417986f3181a026c0048c6d18e2132c00f80890e0231cc457802715ca303437982b305b2011402a87d30ada120a04dc38f00aa15b2048c9a1071e0c8c427856d0dc21e4a044c0b118da31c40048c730e0222bc4ba806f0566193480986f513a2011401190c9099640f47e08fab1c1e248c00f8e231e4607847d98fc91ffe184c77180df060e178428084171d261e944aa82c70bea1694846808915ca0ee42bc8fd512322f3c2e99007035e3aa475d849b0d6d0226639800918da1c04638806f080622bc4ba84510d1200c435089030a16132c3e2847b211a40f47ff8e0f0c263b8c3d28fab1e46255406f8923003e388c18385e10a020b1c2fa8fc103c2105c2ef82b320260b6c4e88045004643247d98fc917063a4c2d285f718c20ed44f888ad11823f543c88323179e2dbc46a90071d5216642e98ef705fa1aec21788490d6d01166368c710996007c5c1868900121c0463988af12ea18c4022802715ca017416d81f707f6193435084510dea240c044891905e6303402a88b10166054c0ff849081130024636870118e631c445789750c62007c26585830bbe01140138ae500ba07dc35082d31206193437a83fb08a2028c16d849317061a242e9817f13661d94107813b0466022460485070a1201540ef80b301ba07fc0fe8889038e047c15340898bbe24e40a08c93038d0176636863100121c04159893705b2174c48c82f30de6303402e80550ad901762488b190fa614b442b402798e22e0c344870118e622bc4ba85df0b0617dc63080d7070604441718027028204dc20180310146193411984510f8a1a8411b809504fe27c42398903017604cc19f80bd0f52109c2208209087d01163188023219231b463884cb207a3f047d58e0f1246007c7118f2303c23ecc7e48fff0c263b8c06f83070bc2140420b86891d2600243808c73115e25d43d28955058e17d42d2908d13a201bc20182b300621144051864d0d421bd4481850b008a2b941dc857920263f5448c846b179e174c3949007035e406c7548ebb08da126c4fc8b9d0af61b7464c90950b422144364835107320d7a022c63108a230b461b84cb207a2e0c3448c730bbe3ffc2d2908d0bee31841da89f1138e3f543c88bcf200e404c80d846b08da1ca44fc857b07860e641af86c9218212ac84a89452052046c1128a9b04be04dc3c78329007608cc48788a10d39008e6368c71099640f47e08fff1e46383c3098ee301be248c00f8e23060e178428081e1082e3a4c1a98b8300121c0463988af12ea1e947d58955058e17d42ef85a5211a12c41c0862b03b205f42fb85d30a9215348098ae5091e124c48c82f3154a1f1c77b86f3181a21cc35d89d102021b04803802318e20e042588b830d1206cc5b38b69008a2e0c34481b318e2160c19f80cf09c227c415b8c570b1e05043aa8160808b139c28b813b056e20441a4858f0e6a104c45940238d6e00ac42b8af109ee2c5402a884f10a60c745cd401f98ea007c0048c6d0e0231c463984cb01e6026c05886fe803f31b4638800918e6160c380807109961f3424a819b05f6177c0228689170602dc06b802700ba2bdc011801f070a0e0c088845b11aa00c4044401f98e22e0c57b8023015a07dc05180910532007a056c19b126e007a02ec5df0012145c00485df060a31b46388071092a0bec079819b0e02160c19f87cf09c20adc0a0805d070a0e0c08889f1080600c405184510466024404a829903a1017600485df060a13846368c7100e212542c187cf05f601145c18689036603cc0cd8701099a1da408e86210c3210142b4805d00a227dc20182b300623194051823315a2315c056409b87f6026a06bcc7318e20adc1a48c8903be0e141c18111082603f420180a30ae102de5c18689099603cc24a82fb0c62183437f8c6102fe07dc1fd80ed0c9a303449781d501d61bd44d9850b0f52083c3c285b109a20ae43a585bf0e1e1db43b7853b0a5a29f2022c7010bbe31c42c1879912821ac40888c88803f31c424a80710b06322413682b68013007c1678c7518da00245788045016e0a342f18139181214e40fd82310156157c0b285d9099e286c0a3884f10c624d448c86f3159603942b0879f0f420a9c44387d116d502de00f8c6d016e218c31e40b79dee18f46368c75003e0024638809904923aa42af84cb207a4324167816520263ffc09c85d900da31c400483e11f82383c3098ee301be31b43328f2306621c242fa85e10a023bac022801f106642840828159177607ac20b81cd08d623ac0e48c76813305941b7806f01ee21da022cc6d003e31c463a8c4110c6059416780090c62026438a892f169622040fa81f7071e01143e9810a8133404c636801f18e231d462088630132190c0048631016e43241f08fc11c1e184c77180df1e46248c0828e23060e0cc438485e10a023bac09c82cf0abe05942ec8ef706de30b461b8c3f207a20cc8508ea902b22eec0f58c2518721c345658c751436179c80986f30c86302c63883e1211a07cc2f687eb183620547fe88eb0bbe1b047868f0f126226644ce88ab01ae06fc4a1410b8002158205bc1650afa0ddc25e84bb12ea1a7c0068044813331c400483e11f82383c3098ee301be31b463a801f18823c8c4918631020a388c18383310e12))) (q (q (ReplayFast.packedGroup 6 0x31842d78ae514a229f200ecfc11f56383c3098ee301be31b47118923060e17842808aed0f4a25541638c71187e30b461b863100120064565908d096207640348b671692291c74981e113e21a24397893f0f6a002c48181a11dee175435d86c1003a1c044578a59147a25d4353892e803b3ff418b801b9f56388c7078ee3124631c400480691d260d4c77b86bb0202401c7e0861301be31b418385e10a022bb40f08fb303c640f400c85a5211a190c5fd89f90af6404c80d8945212a1684428838d05523aa41af80730982187200cc00918da31c42c1801900ce006c1ef801d18e60cf423c856b126e1c044ba848c803b31c41a5836d0629006e63a863d18da002463980190e0231c4457897500062e0c00d801d02fe1e640be817b199224dc201803105b6193437a804f13160c8c32a805115ca02c40118b1509b901460588c60809f0074636801b17061672011c68908a20754285820f0b610076636800900321c04638801b18e622bc4ba85df091a003416d81f712820fec32680230dea2b9424a801d07e202c44ba805117061a242e984510aba1a8448c86c3120615e40ff80b6803b02c46368c71001231cc7ff8019090e3f0470786131dc61e947d58f2312aa1c242fa84cb207a1c043448b83115e25d4246800d03ee0fec2ef894100462b94247849301be3a4c09585e10a02248c24a8e2303c2105c8098fb31f922f3c803901b08da019c2c181df12c2193437a84dd009e0b6c00d85d308a21574350801d1232240c4c58aeb03fe0242028cb830d1218ac08185d308a21a8448c86c31206213c0ff838e809f1c044578975096218ac0ec80a110b210ec42b9027005618ea011cc6d18e22e0c34480090e020064639802307e201441c283830222271c21b8403009d01466388c73001231b438088af12ea132c05885f6804731b40048c730032132c3808c7100ce160c1e283850706044432680b1003b00246398c71115e00c4636870108060064033858303be2e0c4ba801d116a174c22887c50aba1a8405089f108f611cc05d8903067e030405e805b022e014c08a808b03d2079c36c87c70a0e008a027cad10ae501161c0862b0bed006e6368c7117061a240048c730032132c38088af12ea019c00185df0b0618c400d817f0f3205ec6648937080600c40ea80a30c9a11443e2892f0a1617ac10780f10dea11cc09d85b1046601146308ae5092613744b081df07e20fb460389f5024e1e42022cb830d1231c4033858313e2271c19f83f103be071c28281c2803718c46368c7117061a24004870118e622bc4ba8019003a160c30685d312320bcc176801b15ca123c676806110e6100c15980310d3e114416d864d125e02ec48180c1017a016c08b8053022a01141f8804f0d861154427838e808b31c403381df011625840788857145e0c7200dc01918da31c430680090e0231cc45789750c62174c17982ed05fa132c00d8b830d12019c00e858318c21d842fb83830222100c018864d01d61f1449780bb138e11ec2398903018202f41f8805b0ace045c0ef8053022a022c0f481e70db227d4202850702760c2200dc63117061c04457897509620e040ec80690a6a006c5b48b670bee15242a685d3080600c424787c708a224bc4f889b3067e008e09d8bd4803331d40048c7300320cf463885df18da160c380836f115e11e44ba856b094e0acc037802300f20ff41d38044804731b40048c7318e222bc3808019067a11e42b582b300de25d4253836f0bbe160c0d98023026e119427183a30a0e0c52022c3c5062a2b944b08856804f18c461f8364804731c434682b6803f28a4606860a803331d42988c7518e6008c053800918e222bc63687010bbe160c00c813910c60b3c4a08b31045e0acc0fd86f3181a0a1403782668033132c00c8c6d18e2132c639802300121c0445789750c62007c00683830bee2b9402e401f970631cc05389750bbe100c15980310c9a14544978c9500d604ec19f82c516ca26ca00cc0b1211a40f47ff8e0f0c263b8c3d28fab1e46255406f8c6d1246007c71183070bc2140416385f5004626ec7e081e1082e1c5c3948e9306a631c4004870118e622bc4ba85df0b4a404c3f589f90af60114006838302f627dc2fb85d300a2123c24982f305da016477b801902321aec05c81130202401c80d8945212a1684013808909621af2044d0c90d8e1ce475480730db901165c1897518e6100c159803108a20b6c32685150d42325409d833f13661fcc6254027814e0a0c21c80d4804700246368c73004631c445787010bbe25041598975022227dc03787990b06067c56680cf03a60ada011c0b1011231cc2ef8c6d18e200242c1809b03ee0fec0518023046e0adc1a4833b03be03f42134023801231b43808c7318e222bc4ba809b03ee1a84481864d0dea0fec22880a305b6007c2658089004e2b948098045004640f47e08fff1e46383c3098ee301be248c71183070bc214040f084171d260d4c5c186890f4a3eac4aa82c70bea3bdc60686bb0202401c80d846d13f202b448c8579016e08140ff8aeb0166312c0c78604815b303463686a112064324265903d17061a242ef80090b4a42342e9817f020e26cc10780b3027607f40ff823311120a0405640b797061a24048847f0a3a1c3c0c3821f07c502b608d83c0813731c46368009003e) (ReplayFast.packedGroup 6 0x1c0400d801d15ca0064707804f1246388c1b785a5074e27dc6048a1b106231c41f08fc10c263b8c06f8e930256310479183310e12178428081e1184a30e41a98c3f207a18c415983431ffa0d64135900711d61654754827a80a7141c0ef405198e200240028c6d0e02006c00e849315ca383c7498c411e46006402789231c46078457a8a1b0b06014c6368c710012160c002837721921c0400d801d15ca013c61f863106de01bc604802700a23ff2029c05318e20f847e086131dc6037c0958c411e460cc438485e10a02309461c835318e20f7c1ec8a5f0b060ddc8648c411e4630fc81e86310e020dbc2d28fc11dc60e841d383a507361f144fb8b110806144c7fe800b06b224bc13581ed200e3bdc24f405383be258442b4051915e0d0c15940278032286c4188c71000a0f847e08e0f0c263b8c06f8e930256310479183310e12178428089231c4607846128c3906a630fc81e8631001216941ac826b200e23ac2ca8ea904f5006e6388005001231b461f86310e020dbc2c1801b096a25d4234850710f9006e6388005001231b461f86310e020dbc2c1805118da31c40048583000a0ddc86487010c6230fc00d83e11f82383c3098ee301be3a4c0958c411e460cc438485e10a020064321804f1246388c0f08c2518720d4c81e8a1b06de1694846806f00ce100c8098ffd0e1a0d643f5826b004e401c4758c09008e11a41d483af00460cba028c3cb099a0d2c4ba83a108d1011e4918005001231c4636870106de3a4c00c85831dc6383c38a897503720d2c19a890307aa0f641d28a5f16221b040d984f909fe1aec77b81ed05e6011c587805f04c9013e6388c3f0c620dbc038849514ce2fdc266839d072e141c011c4fd162100764ba84570625006e189862680170b2426a400598ea31b40048c710b06006400280670016075c03481651706006c00e863114362b2c344853100ca218c60685c30de61e6c027831d02921c3c4c586a90d86132405781cb16de11541f8826307c6246425f851d03be19dc5db88a3113a25840f88c8115c6215a00ec165110230343798b4b097e072a00dcc6d18e2001403380090e020064565858300361a22005cc6d003a05f4298806d18da00740be90c9199205ec0bf800918e2160c00c8acb0e02001403386890036002a00ec00918da31c42c1801915961c0400280670d12006c0018531003a18ac036401d943631c42c185d312320bcc00e8c0d0de6240c15e81fb03ee082c3f28111082a0afc307401b98e203d407b897502221de41a58315006a0fc422b83cd180d001663a853118da00140b2817f02f633240be90c91e46006c036800b8de630340288f230d1200645c1806515961e6c387898b04a619ec3ba800b057224040ea802303f607b448b820a80a33c8c3188c37185a008e7e08fab1c1e184c77180df1d2604ac2f0850115da1e9438182c718da31c4265903d1246006450d8eeb0012160c2d2802311f207540fd81ed00620f4c77b819b115e2ed47808e231ffa30e40f086bb082e04043a240238de630342e18a1b0d122e0c0328acb1162002c2858c51070a262c36a84f50b5e295c0f7401b98da00140b2817d219231b46388fc11f56383c49180f31c4607847d98fc90c263b8c06f8e930256178428080090e0225d44578ffd082e32c4265903d0f4a1c0c1638aed0e5e00642d2826b200e3aa409e40058a62001400d802318da31c400c8863001201a4036868917060194565888116961e6c3fa870f13161dd41f1404f859e0bec027827705b22f4a027c19b00620e42011cc6d18e2006400480690e0225d400081888037006c315806c803731b43448019170601940028acb00463c8c63688b5000a006450d87151812006c0f682f3126a240c0dc401ba11a31b46388019025240f470786131dc61e947d5895501be3a4c09585e10a020b1c7e08aed1246388c0f0872f0c860d4c004870112ea22bc7fe83590e2e1ca42d28ef70d760404803826b00364322011c5d312320bcc2e18c0d0de60c7400e8903057a1e6c0fd870f1316094c105877518cd00763448b8300ca170c18e8acb0016142c254898b15d618240fc838e800b31b400c8f230c1a007461f86310012001441988630de6013c50d8c7117061a2403286310e022b2c2ef88af128225d438380230d4e29644f8404f9ffa31b400c90c91c1e184c77180df1c46248c18385e10a023bac0048c711f823eac5768ef71e020d643098ee30f4a255416385f5207a169475486b517760404803826a800b31b400c8f230c1a00748648e0f1c46248c61f903d0c62002474981e1009e3ff402d8c6d18e2002400c8a1b17061a240328c2d186e1c0456585830e2a03d407b897502221de41a5805900322b2c636860d0eea00240278ffd1c1e248c7118f2303c23a4c50d8b830d1200748648c3f207a18c45b2805103da0bcc49a85d1120626cc3c7850b16da04ec15c80ab077a0014029405993e21ed4005833f11f2220c22b83cb07aa274430b88c100b1016e2e982f300a101665f185ae80a7178c61040519f82383c3098ee301be31b47118923060e1784280841718e21e947d58955058e2bb43978353003200248468ef70d7604048038ea900e61bda027ca1b18e22e0c34480650e022b2c45789750de6008c4f8800b14b2240c353892e8047303450d86311316)) (q (ReplayFast.packedGroup 6 0x1de63688630035019e81e80510e52014c18789f9216a42dc5828b370bca404c80d401b98da02e463a8c0d10760a6c636801b01f223ec3448b830b7a1bcc5758067219200ac0be809b0dae22f44018be5121a1b3c0508c3710d22b1c29b8889007219fa033d03d211a31d441d828f1e463eac707861318da3aa433286db07f225543d1850110123ffc2fa801b015e248c74985551c461c744d7840d00a21ca47d98ef7202601dc00d80f918ea02bc2de8aeb170620ec1478c7318da22bc03880b700ce12c404489750b1a04ec48687f916d2034a044c6f318ea16f45c18c0d008a0aec572836100aa28cc0564067803631d4636883b051e31cc45780f900ce1c044ba406798ea20ec03385bd15d630341938c3700e21bcc5c1868905360aec1388537071e224c44c832b16162c5c3618ac708a219bc51982e90076022203bd0a1003a01c403b8fc1216a42dc7e4852b07ce087437740b998e202e4011cc750b7a008c03540b998e231d40b28ae118e225f441d807100ce2e443b940b782fe05ec0bb80a112ea100c22840af98ea20ec1478c7318da03cc092849502fe05ec0bb8403015d01de8098fab1c1e184c36d83f912aa1e8c28088091ffe17d463a8e23124616f438e89af1f66103440680771f923f04011806a803731d441d828f18e630346368165024a1bcc00d90c900560e041b484bd097625d4022827115ca31741c788730fa6102a00dd03d211a31d441d828f1e463eac707861318da3aa433286db07f225543d1850110123ffc2fa8165024a248c0ac8e230e3a26bc20680510e523ecc00d8c6d18ea20ec1478c7300b20b3c350401ba14201c4033801b14d23f047e48bcf200e014c4fc8b050bca404c80d40af91f62db42038c7318c21c1405040ad98ea01c441d844904e21c1460080b2814f3c8c1d688631d25028e7e48076812322b404840a1970623ec3d4805a81372254379888917060812048c1bb04a20ae2045c25501de183a044c80717061a2414d82b900b609544698ac7063a134c352818080f31b4c37d405b8d1223ec3c2805a80e711ec16b835480e320ec60582f910c1019e3c6806680d703e45b940678da61d9c48c827118520b0a032c7150e221f9a02fc8fb119a291c3a082b880bb25f4562405b85721b4c2854059915e058c4ba40538d5e11b2028d01308d5013e6388ae10de6257c53c8911109a17bc11f85fd16660b52003c4db000e23ba024c2e118f1011e846860714d21cca01ac1fb05cd009e63986310c1a30fc0bd817706f2008601082b280472b845178624804331cc19e83ee803314b400c400598ea0012004c8af02f100160028009172219ac1498af114621b92004c0050da200246a686f3000a2e0c3dc8ae10a821fcc2d94009800a31b400487b918e630343798b5516d212c46a68ae10bbe18c4380895f083216cc3e9814f117604ec28c84eb09ce1a14299833f12ea16d4208400998ea0014004801d95c2002c00d86e70e1e1a5c3c687868037302c578897d17222b844af8b47041a1bcc4a3841b13f61a5c34a852d057209745414019836e012420d869513f5002e5788293128e193a004cc7500162bc4002897d172231b4004884d1882112a005cc75000a31b43e6884d0c3e310422240098ee22e0c306817f0b4d001663a8c6d00120014638800b0272157c04c801d003601a400c8020803b00c431783130bc628cc353401b98e23104318809906de059416787010abe04e449782c3059603d44ba801d05fa1de41a58335024608445eb83da80170024005801b096201b200dc019000a0024638801b18da002c25a804f0e0225d457b8a1b06de008c29883b70de629043508903008e2b944f18a4f148a1a24285402380160024283800918da31c42c18019000a0dbc00d800b096a013c258870112ea2bdc40b81a903be2744037877905b6286c29886f3181a215c52089e310e61a8429c8be3150a293c5228919121e245c48186f10a161f7c5b7867d04821c2a005c0191436008c572800b12c2215a005c0b10032006c0cc8c71000a0f8470786131dc6037c749812b0bc21e9401184951246388c1a9805107be0f6452f8c49077e0b1c7e08009006a309461c84cb207a31b42c18c090926123c572802706ee432400c801b1436169429886f31e461a8453e82c905a6002c28882790bae130c2f48ef70d761b044758fb503c61ecc1358a510ea5014600c801b033231c4004800518da009c2c181df0046125457283770032006c1b789d11812286c379885710e613d4487891704e22a2454287df02fe2bc458a8b74804731b463880090b0600141bb806d0045013e0fd803105b230343904023803200146388027009e0dbc1db8469000a00241d483af0045013e6368009000a31c42c1837700da31c40028c6d0012160c1b783d5004e011c00c83b6808f0e8423440359d26383c491835315b63c8c298402798da31c40048583000a0ddc864801914361c041b78e0f0c263b8c06f8e93025617841f085a51f820dac0798cb112ea007419885011c460d2c18988af0e12248c1a981e1181200d41808ffd184a0d642fa826b200e011c475401b800a00246388c6d0e02160c027801b15ca00740288053001212c48648c71000a30fc318836f18da01bc3bc83431ffa3024013405380a631c4002800900a212c486484b518da) (ReplayFast.packedGroup 6 0x226319863700d20e64044835e812300fc045c59700e31fac39689f900d22c14038863e811301c403c85a5214220ba03bd0bd00ed021654789c0810705540ae80ae810331b43eb812c80f3430c33a4077a1861872039d0c1071901c6860867480d7425439e4069a1920f0a033c5f508d501962c8863880c72efc31c40279882009a02fcc410c19016e30c807280a318c42b140478c9231d2022c0f50685010e6368583115e11e41b7833d0abe01cc04c804313ba119c1e880f500b225d43bc808101060a841848c7c808731d451983fb08061b5c3bc85e3025d00ae4e08a9118f1008663988af0e020082011ca331452247a00dc30718d9006663686131d52199438e8f23014e26ba004c44f18e9000600d81ed18ea0004638897d000a0a6c570801b03f630343798b910fb2010c04e8a010b161b4c3c68673121e245c1ab4001800227ac0024001801231d4000806c8013002400280b68013006c0f680090032001463a8c0d18da03e400d85bd0de62bac0158c73000a006c04482ab07ee1142004c019000a31d46068b8311f61a2407c801b03f616f445f8aeb0d8601c402d8009032e091443a83948033006c0f68c6d020a31d46068c6d000a059400d86f300460064015cad118e6086c10b8219005607ec150853708a221c41fe8394805705a41fb8584804700140388c74803300147ff8f231f56383c3098c6d1d52199436d83f912aa0bbc28088090bea248c0ac8e230e3a26bc2068fb3101a31cc028800500ee40f43798c75181a059400090c91ffe006c0fd81f503ee04448098019003607d4002821904361bcc00090c91ffe31cc38a80f7015a25d4466840321420cdc32e8047084e1b4c44b878d041219ca00cc5d3110217dc29b87b115ca21c4437886710e60e540c58a330cba011c850801b000a085c0fd875902d21a2429b886f10ce142a004cb83000a23ec344850b0d9602ca000c62b01720e0463987691c46423463a8005003607ec636857d02fa008c66a82010406000400d820318da05f42be862b070200140da84470181000607c800918122bc400c85610e2a1c44000825b12ba040c5aa8b1b00de329200ccc75000a23ec2de8067181203e45758b830d123a4c00d807901222b1c022802b0c7a0062022cb830d1231d414d81fb040e0e5445e808b0175008e7d58e0f0c2618ac05c838118e61da4711892318da0c1c36d83f91d52056438e86390e0631d4002829b0b7a40f48468fff003607ec2528c0d016e202479185f5135e008c38a870f008a2b94247849300be404c63a85bd0e1e0c8c38a80b70de630340be862b18e601a403988012142007426d80551f8201942b0802b0fa620dc46788bd0179017e07c868911f62e0c2b08aeb0a5a026c46788bd10ae2f9425486cf014208ac4348ac7032217f4144824e8047001431580b9070231cc3b489231c1e388c63683071d52056438e80b71e4626bc7ff8fab0c261b6c1fc86390e06129440485f518ea303414d85bd207a006c0fd80230c5602e41c08c730ed2001405b86f318ea30340be857d207a423400d81fb1f5601a403983692142021425d807112ea404c00e804510023f04572848f0926136c032802b119e125c26888fb0d361d344e88432804703e4011868911f62e0c5758fc1013601e403580050c560e043b488fb00f231d400d81fb181a1a2404d85bd18da03e45758b830de60a6c0be84b1115e237402f8ac700c631d42de80f915d62e0c47d868918da05f40fd82a112ea236404189d10b8e028c29688bd011618a2031c0450e0a2b941fe80631346233c45e82b9122e2f9401d86ce80d742840488ac7202601ac01588cf117a022c05d84f6818303dc03789f7032612e205ec8690ccd02ee5f286cf057230dc01d40b98dbe001200dc0050036111a05bcc7518820ccc2de87fb0ffa10b2057cfd51fae0fd40d3822d190a320200dc01b000902b638085f88147262c460401b80361b7a03bc4cb18e9006e00d8af118e901ae7d58fff081a3ecc8468fc900ca42d485b852b043a30cc3f58bcf0d5501965768fff1f661034051401b803618ac63a806c8037006c0328c7501f231c43dc852d0b7a01ac4ac897d0d1e2b845c1868911f630245c882af0fb2269c02d82050b762c9a00dcc6d10c6006a032c01b18da31d403b80f911f61a245c18c09015a16f40578aeb00ce432401580650a7e2da4486808b09a21d340ba88750cc502be00d807718ea302405690a11d52383c7498b8311f603e47918fab0c2631b433286db07f22554846903d124616f42038aeb18e63ffc03380b702fa05fc0bd817701121504201800106fa3f042b082b509d201e433d8e23202629a4303818d0e1218e42fa8501015d02de03b801b18da2abc38a81251c4603e463a8c09015a3a4c846801880cf2e0c3448205116216ec0a684d8803323ec03c8a69080e3ffc7918fab1c1e184c6368ea90cca1b6c1fc8955031a18e428088090bea31d42de8aeb1246428481e901300323f0457680af1836181c54c8067014e2fc200ccc0915c2150c4af8b910f720062057caed1836014423a85ed179e1fac7e489bb0aee3eca056cb830d1223ec07c8c6d05e631d40a5888f0b7a101c5758c73115e022455782a30b8e157438a89d1096e163403c88c1027614b436c852301160d3a044c40718e623ec0bf8b6d016d)))) (q (q (q (ReplayFast.packedGroup 6 0x31cc03d85df14660122051ca1b0f5d01ee63980a90bbe24940d5807b0a5d00d663a8af1006901260518497009101fe3798c75153210541e98be713c600e675e80391d7500d663a8c0d03f600f400c80e915323af475d882103ca01fc01a832114c2194463985e3015211f406c842901f6212c3ad80a50862237c3d683030086254c63840a7945231d2049c3eb0e4d00e656a8ae3007100f6053862b000a31d450d8c731a8a28a4519817d05a203a4499857512a200cc01e838b0712246417d80930b9102b663a8c0d010d029e3158005014d021e32880871685029e63a8af114220bfc4d240a39096118c26386eb18e630ac054847d0aa5006e771801a802b003400a80e080a328a4379805081433104083409d950a2b5422e409b89022b844da84a081331bcc305835b14f9006e5d8801b00f1024e3448c71109a1c4438d8ae11726231439f8b8312fa22b2046c11109d1021e63a8c0d048d009e636806705a202a400581370bbe19c411780270126021c0fb828115e2023403382d10ce207ec6368c0d00de05ec0e786f30a6d023601883370d0a138c0658b85011a171c156817f05561fa44a5408d83f630343798536810f0234043822e811f019c0004027811e009a04bc9a518d902560338c730356128c19b8030812331cc19b81aa807b18ac1c583890a8a2f62013c095045d008e0f688fe801707d459d4005800a000600c80010016155c636400b804631c463a80bf0015008e63a8c09000200641b8854f15e21b7c63681d90c5612f425d8975007a23ec34480230686200c0138b4916d2204443c89088117105c5958c1a810b0e6431883ba80f32ecc0488b9f176101c651f85fa80cf050c6364065828631b2031c41700a5016623e87c507f62e8408886ff0efe11a44e88ae510e5015685b8053990e01c2028c7e30afd012e63a8663083e28cc3f0403f9ffa10344218ffd18e61fac2218653007d011e56189f0808b3034391404384121602015c085005500f663989ea804f006400080990c560dca00dc15702ba006c111402195b6122c00ec3e9068a216c3c1401b82ae121c52f4019800a31d400c832d18e600045788c091082310453084790642108405588ed012e2fa432f87110e9a03445c5865480331b7c03c8001182a00640798c7515e220ec3c0801b0c6214fc5308a310a1a0544638401b803231b40008c7515e220ec4f58c150036009c530401b80f20064636800108f22fdc6388b9118ea2bc44f580f30a96009c3b84019982a01e4000847918ea27ac578883b0b7a0cf400c863100a2198412d8a61084a2fa45f280ab0f020c7404d874311922e3c14a401980f20004050836f18ea20ec57889eb182a11e400e8ae515aa2b8c23785f707fa298438a80f71212011c616803d11f631b402180190042000200cc04b12ba184400c8b5316ca2c942e683ab04ba1344277874c8033007456a8ae3000202841b7807915ca17dc38a847908de0ff44848c751076011c60a8af114c230b401e8043207a42344f58fff2026248c7118e0f0c26006c36d8e9300ca0fe47918501077e2b841638fc113822bd400c841700ce1ca402283f718da24dc75488fb01ee0acc1f0805317523bdc43c82f3028a171c01c86891031012e00e8ad515c60004050836f00f22b942fb871508f211bc1fe890918ea20ec0238c1515e22984616803d008640f484689eb1ffe404c4918e231c1e184c00d86db1d2601941fc8f230a020efc57082c71f82270457a8019082e019c394804507ee31b449b8ea911f603dc15982dd07c216f415a831d0cfa014c5d48ef710f20bcc0a285251031010e47d878f0d0600ec3a88875013900f603c800101420dbc23c801d211a2b847e0901313d63ffc70786131c46248c00d86db07f240f4791804b008642846368ea91066056403180190a02105c1df82c700ce1ca40458c7515e2305403c800101420dbc23c801d15ca11bc1fe85f70e2a03dc02283f705660b7441d8a61185a011c4848ae315aa16f43c788fb0d1200ec5c18aeb0e9a233443a89b910360eac18e401d80f231d42de883b15e21bcc60a8055003a1e044ea805907fa2984484804708ba30dc616867d0b7a0c7447d887910f6246c40c809b16fa00f202ccc750b7a1bcc60a80790002028402a801d13aa1e042b080590cfa23ec4f585c500020cf463a84790bbe10ac53d88b1041218d426840539f822ecc5d88053203627e4044894516da197200ed08d0de6305463a80790002028402a901306de27ac7ff85bd1c1e184c711892300361b6c1fc8479207a3c8c0258043214200741fe859f1f8231b4754809910660564201806300320b7428082b50ac20efc359841700b2019c112859700e1007603c80a100864284000847906de012c846901313d63ffc63a8e0f0c26388c491801b0db60fe481e8f230f8a1c5400e8fc118da3aa4419815900c6006428083bf0d66105c033872901161bcc60a8c7500aa16f402c89d480e31ca4038408b844a022a021c043000101663c786910d350076000847906de00746368165115e119c56f805912ea0f1c15086e8814331c43798ae1017e31d42de8c1500aa275204ec51f101d026e47d85bd0ac2290c15a409184fa113203ccc7313d501a63f589f91ffa31cc0488b05176218dc80d8069128a0e64417807906bd024624381550121) (ReplayFast.packedGroup 6 0x8c0888ba1013200dc0309013049a154c7d5811b016e17745768b1916122b6c04590a100a9012e3358c71022203cc113404180320b4463980a9001605ec02589368053006431889a4804b00943188029003231cc01a872511b603a405280ad0f5a33b4636886302ca22045a1807b01c1009600c802500520252012c01905be31cc05480290022010409c85df004a2b0c4c38019005200b40d5833f13e1009623e80e70356249407f833b00fa04340338b8302e2016c1178127016a015c15b804d004a06b42ac88df18fe1eb409a816880af009c02e8c708053019432c801918e6019c251805703ea0fdc0b680290c621c9401a85d3123201643358c7080530064639806709461964014406581d20062023c987008d00565c887488027004c00a400180ca0002031cabf053d00fe0728086807703942dc40278032009c63a400b80ce002a015c0e50f29009639287f7019d001e0038c6c80471784198885c803b1bcc61540078cb20bfc003801d0f9a01b200ec00707ee31cc3218ffd2026031c06480f50cb242340028c6d011e3b8c00e802518da001407a865900460bfc0148926804b009432c82fe804b3c8c3e68681116a249c35f8e931dee0c4421e80df0eee14041df802502fe036400d40259f82066c40b82c7214216240d88c8713b203743df903d079e2b6c3948fab081a210c029806916c642d2011c0cd003a0324636800505a2001c0d285c11e1a03941fb8c73018a031c07a86590e4a00d405f87cd0d020f3c58184770426085424284e509ce043c2028aa50aca0bdc2c384d7102e1074786815f1262084c3d780030451007600e8b9118e1007600e865905fd00766388c6d000e1f3445a817f003725f45c180ba800f02c400280f701ea001c0fd892718d9001e01189d90cb20fdc63980e5156a19ac7e08c710de602742f380051c461f5c07b80671dc6037c1fc80251e46190c7fe9013018a031c06480cd01ea2e8c27b839507a6423481e8477014a006c2f1908d00ce3c8c3218bd707ae13b42af85591f56255400382c1047a2ef2003cba3207a019c7718f230de6039477b8c6d1d52209c17e82ed005614dc0038aa50a2217843df808315b64284280870900c5006e74982f10bc20cc428082c7190e1ca400d82c105e631b200dcef70f7e3aa460e801d1776006c20b8fab0fd612044fc809901122a3404980790d822e0c2ee899d0baa267c19c852900762e2c174401b80ce3c8c321901315da0d643f589f91086006c04440238cb2001407b80e5018a18ac01180ed01a607ec33185e3192d008e07a86f301ee001431580f90cb20fdc06680c9018a388c3358c711f823a4c8098ffd18e6190c3eb80671dc6037c79182f10662178428082c7190e31b479180671dc61f5c06f82f10bc2140431582d1004a31cc3218ffd2026249c011857d02fa12640fd86a701ba3bdc05985d3059a178c81e84771d520bf4645908d183a21642a782e509b61ca400e8bbb0b823eac3608c33007e01e45ce89f901261b742bd86330e7201cc0358077010903e63ed88808187039406140f78cb20bfa00dc01b012502161af808481eb03a400240f395ca2acc23440f1830614f2077c06f06f503b60b983188187030c3ca406780ce0002024c04918e903ae50d8c748143028463a40a3814631d2028c05118e903966068c7480e301c463a404f809e31d202ec05d18e9038e09f8c7480bf017c63a401f803e31d2070c5fd18e9037638c8c7481b3116463a40d7851631d2058c0b118e901b60368c7481ab1fc463a40d395e231d2068c4cb18e9033e2388c7481972bc463a40c3947e31d2060c9e318e902fe4978c74817b1fd463a40bb8b4e31d205cc85718e902de1c78c74816708fc63a40af97ce31d2056cc2d18e9029661b8c74813f001403381f7013d024e80986431759003e00780110716038a028cad900a100f601e8c75109e024a03fc59318e900f601e8c0918e9012e20180908087210c00d403d98ea2adc55d8af10ca100ae01280810f2e388c18881051d2500966368005004a31d46208631134a30340fd8d4d1d7a3aec41080a518ea001401286311882269460681fb1a9a3af475d88210056286c03f8662805700140128c75188218c44d2847d181a07d40fd80e9168a30dc6168d4d05a21bcc0218011007a05a429b807b02220c0c04c804b052200aa021c005004a31d46208631187e269454c847d181a07d40748ebd1d7620840188ba11296100c0618c710f5a10ac4af8042814b31cc50d807f0cc501ee638897d06ce1a4a024c6f3082a278a022c6e70a6d00f60bd8c6c807315f43f64035987e31d2012c02518d900a63e48c74804b00a463a8035007231d451080250eb6011201cc463144217fa014c02918ea00d4047803d00320b4463980a9001600e463a8853174500e601c832305b2100c048803100f500e63f88c74805331d45788c75007a023c00c82d101d2303401a87f30ff200a475e8a991d762084056865108be07ec03d8415003d00d601a804918e231d4606803d003203a404782d10de602943798c75181a2a6475e8ebb104210544f18af100710296639807b015211f42ef8a3307f6002c08880a518ea02c425040a5892e29f42a9875a807331d450d8ab50c962f8c01c404998ea303401e801905a22a6475e8ebb10422b8437980a3011e)) (q (ReplayFast.packedGroup 5 0x5600280e9002a03bc3688c70802b001400680110066004c37980e90c5603e400780e50d0e005457280c10f9600641ca4015800a1a1c006801100660e2c00986f301d218ac07c800f01ca018c013800501d218ac1c580630d0e00340088033001e03945708c710afa01bc15f83c5072a183c50a8014804f03043e580150729006e002801301d218ac07c80e5007a180c028400781a231b4002800f05fe2764074862b01f205f401f85c916862d9c003802e802f001401380070625004e00b801300d9005e0098029000a006c6388043130e036c0208017008a0bec63640458ba625c40bd8c6c80872e0c0028c6d0082006c63882d1008609a449b8045006a005a022c59d18d9010e0098028802f005c003808c8083004c014800501b62d14636403b800a001c1ba8b12803731b4009803b002600a4002801305a209a40bf8b910035004e63680130cb61f32009c0d1002500ce00281fb098a03c2009c005000231cc009803307f6001c0c1804100be31b2020c0010c5631b400280db001e032c01f40138002010400980430001010631580408027001463982d10152002c009800080830014639800101b601041c5816b18d9004e00286310e4a15140098756808700f41c080d718e100c641c8020801f003c0758c72801f003c0758000801f0014315804301d21964053800f008231b400280310c5603a416880e5009e1a82021c0a7000a03a44a8862b01d60002020c0050022005c1c4894a8077140c63a4037833a0d62010cee30f7e0084021402d8c862f22014c0010765009e38081da80130594074888103da07ec37980bd0012012406087cb032a006652280159492301a004cae515c231c40b381110062001c3164001801231c40008b8300b9002600c8001001231b463980a908fa03a44ec80e301aa1fcc3fc803f0076117c2d5802d008d002600c800918e611f400a80b10f89002600086590012009600c89d900da284404b400998e60064054800905a2002a004cc730cb22e0c3fb80a1004a0fec15982d900fe0022012c01918e60fdc048401581d20062000cc6d00321c9401a80e90c6200045a280410ba6246402f802901ca07ec63986891706177c054847d05a202b4052802501ca177c00c80a905a20b8c013813718e208bc570801505020112012c0250cb2254403a84250f5a00b4638833f15ca166c0c889fd06ce223439b826e804b1c9401481ed03f6006401a80e90c6200045a2802518e60b44054800b08fa3b8c7918e9300be174c711891905e2012c33580251d260c4406f85e10a023bdc3df80e500320b4463980a90016177c074847d207a42347ff8c711f82) (ReplayFast.packedGroup 4 0x404c3218c870e5218c401689f91d520204044809305a203a405f81f50e4a3c8c0338b45002a3f046388ef7002e001400380030002003c2f386f3013a03941ca80af07a603a485b8b2d049e02dc5848b830172183c4ca809b149229143d3401780a6428400b8fab001200c200dc0050076076a006c00500060b4407480bf03ea1c947918631168a00d400a80e5001e001c1ca80010026388c7d580090bb6003200cc00f000e13da00ac00300021b42008cc1d004100367e08c7100ce3b8c0098e230fae037c77b87bf05de00da003c005098a07ec074800d0c62001a006c92718d9001e001800f098a0092001c005002603a431580f9001e0394003800d00220e2c01980030032009c00a8c6c803331cc23e84a10186231a001c00501d218ac07c80e50de6001c00680110066082c070838b001e006463680050006001c38f800d002200cc00d801301d218ac07c80b70faa0394379838b030a003c00a8c7308fa26a404c84a110e629dc0b7819513a21a544b080390ab616dc0e5810902422e0c0028c7308fa019c054800f05a2039417285df0f8e154c45e8c8317dd006600c847d18e631b405187e5082a31c4307857d09e1009e00280e90c5603e407286f3001a0044019820b01c20e2c00c847d076631ca00cc6f3001e039404c84a10add))) (q (q (ReplayFast.packedGroup 3 0x4072800711cd00464938b4503ea2e8c00d400980060004072800711ce00140018017130e40f44c58fab002a0004072800f000e0e542f180130022006404f81f50011006600280e5001e001c1ca85e300ce26944b6802b015601c2008c003000200b44fc801100523c8a008c0131c463a4c1788fc118e2000c0008643202642340338ee30fae037c77b8023190e1ca404480931d52004200bc005002a31c40728003001e001c1ca800101d2019c77180131c461f5c06f82d1003218c401a8725017e2d1479181f5003600240068e93002e0bc40114017800a004c711800700060004072800f072a006401a903d211a) (ReplayFast.packedGroup 2 0xc00080e5001e001c1ca80091ffa294400780e50039002e0028003000203940078007072a0b440048ffd0152002c528847d01d22e841c18098801331b400780070012003400a8c7100060004072800711ce00140018007005203a4008400d801a13da004c005002a31c4001800701d2002401480110006)) (q (ReplayFast.packedGroup 1 0xa400180050002276c16881ed01d202fc012400381ca000c0008007001a31c400488e700150026001800101ca003c003839500123ff4528801e801b) (ReplayFast.packedGroup 0 0x31b400280031266))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8900080200000806000a000000000040020084000000820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8900080200000806000a000000000040020084000000820000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8900080200000806000a000000000040020084000000820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 86, 91, 101, 114, 157, 159, 173, 174, 183, 205, 215, 228, 231, 235] 0x8900080200000806000a000000000040020084000000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j13.mp hpred)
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
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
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
