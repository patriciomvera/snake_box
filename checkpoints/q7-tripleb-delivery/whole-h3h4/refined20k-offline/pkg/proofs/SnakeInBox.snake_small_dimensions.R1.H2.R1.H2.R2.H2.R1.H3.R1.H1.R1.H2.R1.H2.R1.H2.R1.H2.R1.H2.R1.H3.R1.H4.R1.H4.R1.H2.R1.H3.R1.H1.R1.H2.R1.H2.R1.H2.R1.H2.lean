import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17aeee2a4)) (leaf 0x1ea2d452835)) (.fork (leaf 0xee17c2c857) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x14224447889) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1ba3446684d)) (.fork (leaf 0xf61bc3582b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x107145) (leaf 0x1e634c59873)) (.fork (leaf 0x15629c51883) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x2023045e8b1)) (.fork (leaf 0xc21742d855) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1ba2744d81d) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x104a07) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x6704e)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xb215c2a819) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x13225c4a889) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1de33c4784f)) (.fork (leaf 0x1e61ec3b873) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1762bc568ab) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x10d1c7)) (.fork (leaf 0x1be17c2b81f) (leaf 0xcd593242))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1d239464869)) (.fork (leaf 0x17e27c4781f) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x15a2444688b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x4207c0e81b)) (.fork (leaf 0x1622bc56831) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 57 7 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x188f0a2ac)) (leaf 0x1722d454839)) (.fork (leaf 0xee17c2b817) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3b83f0700dd1b43506605c)) (.fork (leaf 0x13a2644a893) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1a233c6388f)) (.fork (leaf 0xfe1bc35867) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ca354668c5)) (.fork (leaf 0x1ba1742a81d) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x13224444809) (leaf 0x12e82c))) (.fork (.fork (leaf 0xc214427849) (leaf 0x15222414809)) (.fork (leaf 0x17e2bc5388f) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x17a2b44e83d)) (.fork (leaf 0x108159) (leaf 0xb5563234))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1b62744d88b) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1e234467851)) (.fork (leaf 0xee1cc33857) (leaf 0x12a824))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x2023f47c881)) (.fork (leaf 0x1da2b45588d) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1b6334658c3)) (.fork (leaf 0xee19c31827) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1e23bc738af)) (.fork (leaf 0x1c22844f899) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1f23646a899)) (.fork (leaf 0x19e2444788b) (leaf 0x131832))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x720dc1a833)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 61 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 110 [109, 112, 106, 102, 126, 46] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(bitC h 43 0 3 (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 128 [126, 124, 64] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x181efc2a8)) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xbe15c29817) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1c23746689d)) (.fork (leaf 0x340580a012223846010) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1da1b43584d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ca324628c3)) (.fork (leaf 0x1ba1742d81d) (leaf 0x11e88c))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ee39c638a7)) (.fork (leaf 0x13a2544681d) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ba354698c5)) (.fork (leaf 0x20220438841) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622bc5582f) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1b21e42c857) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ce394718a3)) (.fork (leaf 0x13e2744d893) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x108121) (leaf 0x1a233c668c9)) (.fork (leaf 0xfa1d42a835) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x110a1f)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1b234464889)) (.fork (leaf 0xd619c31843) (leaf 0xd159b244))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1da3946686d)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1b235c64859)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xe615429813) (leaf 0x7e0dc17827)) (.fork (leaf 0x1e22c457831) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 59 7 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 3 (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x2b7)) (leaf 0x17e2ec598ab)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x13e2644b893) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1be33c6584f)) (.fork (leaf 0xde19c2782f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1d22a453889) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ce33c648c7)) (.fork (leaf 0xc217c2b81f) (leaf 0x120890))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1e23a473869)) (.fork (leaf 0x1be2fc5089f) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x15623445883) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xc214426849) (leaf 0xde13c1780f)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xf617c2d81b) (leaf 0xb956b236))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1b62ec4d893) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ae35469893)) (.fork (leaf 0x1021e43a869) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x85)) (.fork (leaf 0x1da2c45688d) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1da374668cb)) (.fork (leaf 0xe21a433829) (leaf 0x124898))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023c4778ed)) (.fork (leaf 0x1822844e891) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1b634c6585b)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x106e0640a))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xda1ac2684b)) (.fork (leaf 0x1762dc598a3) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(start h 3 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17e6f52a6)) (leaf 0x17e2dc59837)) (.fork (leaf 0xb215c23817) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1a224446889) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ba3346284d)) (.fork (leaf 0xe21b43582d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xce12423843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1a631c61883)) (.fork (leaf 0xba16c2a81d) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1d239c53867)) (.fork (leaf 0x17a2844e88d) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e636c698c3)) (.fork (leaf 0x2022043f841) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x2102202402803004)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1822f45d89d)) (.fork (leaf 0x1b21842c857) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x2023846f8d1)) (.fork (leaf 0x1b22644a889) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1762b45582b) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d232463889)) (.fork (leaf 0x1021842e859) (leaf 0xcf597242))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b235c6a859)) (.fork (leaf 0x19a2b44688b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1422741081d)) (.fork (leaf 0x1822c457891) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 58 7 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x18c7112ae)) (leaf 0x10e1b9)) (.fork (leaf 0x1ae15c23817) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1c237c6d89f)) (.fork (leaf 0x16a2744c895) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1de3446788f)) (.fork (leaf 0xfe1bc3582f) (leaf 0x12789e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x10e1c5)) (.fork (leaf 0xc217c2d857) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1d239c728c9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x19226444809) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x13a2340e80d)) (.fork (leaf 0x1de2fc5782f) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x11b806))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1b627c4d893) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e234466851)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xed5d33a4))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x2023e460881)) (.fork (leaf 0x1622b45288d) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3943a86d0ce19832c4504a)) (.fork (leaf 0x1ce1dc33847) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1de39c678af)) (.fork (leaf 0x14227c48821) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ba36c6985b)) (.fork (leaf 0x15e27c4788b) (leaf 0x105e04406))) (.fork (.fork (leaf 0xb215422815) (leaf 0xba15426845)) (.fork (leaf 0x1762d459893) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 62 7 (by decide))⟩,(bitC h 27 1 0 (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 17 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 101 [102, 103, 109, 117, 69, 37] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x185703604)) (leaf 0x1722dc4c839)) (.fork (leaf 0x1ae15c29847) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1a625c49883) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe21bc35867) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x10f1a5) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ca31461845)) (.fork (leaf 0xfa1742a84d) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ba2744681d) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1aa34c4a855)) (.fork (leaf 0x18622c41803) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x14620c11803)) (.fork (leaf 0x17e2c45782f) (leaf 0x15b6af55c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xf21642a849) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1e639c718c3)) (.fork (leaf 0x13e2744d81b) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1a233c66851)) (.fork (leaf 0x108175) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1622b45582d) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x19e334658c3)) (.fork (leaf 0x1ce1a433863) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x3d83f0780ed1d43305606c)) (.fork (leaf 0x1822844f89d) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1c23646a899)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xda1ac1682b)) (.fork (leaf 0x1622b448831) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(prev h 60 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(low h 118 [117, 120, 126, 102, 86, 54] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x2bf)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1be36c6789f)) (.fork (leaf 0x16e27c4b893) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x19e31c4784f)) (.fork (leaf 0x1021c428831) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1d22c454889) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ce35c638c3)) (.fork (leaf 0xbe16c2781f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1d239c54869)) (.fork (leaf 0x1be2fc4f897) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1be35c69857)) (.fork (leaf 0x19626c45883) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1622bc568a9) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1b616c2981b) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1d239c718c7)) (.fork (leaf 0x17a2744d895) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b635469853)) (.fork (leaf 0xfa1ec3986b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x5602c)) (.fork (leaf 0x1da2b45282d) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x19a32c4684d)) (.fork (leaf 0xf61bc3686b) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x1c22844e821) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c23746d8cd)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb215c2a853)) (.fork (leaf 0x1e62dc59893) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(start h 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1538f6)) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0x1ae17c2c857) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x14224446889) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1da3446684d)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x19631461883)) (.fork (leaf 0xba16c2a84d) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee3a473867)) (.fork (leaf 0x1ba2844e895) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021fc3d86f) (leaf 0x12c828))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x7506a)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1822f45d8b5)) (.fork (leaf 0xc21642b849) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1722644b889) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1e61ec39833) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1762b4558a3) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1a232463889)) (.fork (leaf 0x1021842f85d) (leaf 0xce595242))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f23646b8d5)) (.fork (leaf 0x15a2744688b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1e22c4578a9) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 58 1 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(filled h 52 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1578fe)) (leaf 0x1722d44c839)) (.fork (leaf 0x1ae17c2b817) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1aa2744a893) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1be3446788f)) (.fork (leaf 0xde1ac3382f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ca35462845)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x19224444809) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1de2fc5788f) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1b61742d853) (leaf 0xb6565234))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1762744d81b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1a233464851)) (.fork (leaf 0xfe1dc2b837) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x2023e478881)) (.fork (leaf 0x1da2b45582d) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1b633c658c3)) (.fork (leaf 0xce18c23827) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1822844f891) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1b23544c859)) (.fork (leaf 0x19e27c4888f) (leaf 0x105603262))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1722dc1c837)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x184f022aa)) (leaf 0x1722dc5a839)) (.fork (leaf 0xee15c29847) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ba3546689d)) (.fork (leaf 0x1a625449883) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ca2b452825) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ca334628c3)) (.fork (leaf 0xc21742a81d) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ee39c53867)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1aa34c62895)) (.fork (leaf 0x12622c41803) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x11620c05803)) (.fork (leaf 0x1622bc5382f) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xc21642a849) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1e6394718c3)) (.fork (leaf 0x17627c4e89b) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e2344678cd)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x1298a2))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1622b4558a5) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1d236464889)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x14227c4e899) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1b235c4c859)) (.fork (leaf 0x19a2744680d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xee19c1b827)) (.fork (leaf 0x1622b454831) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 60 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 43 [41, 35, 59] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x2bb)) (leaf 0x1762cc5589b)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1be36c6b89f)) (.fork (leaf 0x16e27c4c897) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1de33c6584f)) (.fork (leaf 0x1021c436851) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1722a452889) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ae33c638c3)) (.fork (leaf 0xfe17c2d857) (leaf 0xca58d240))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1f23a4738a9)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ee3646b897)) (.fork (leaf 0x15623c45883) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x13a2540e815)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xf616c2981b) (leaf 0xba56d236))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1422744d895) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1021e42c839) (leaf 0x12b826))) (.fork (.fork (leaf 0xde14427847) (leaf 0x87)) (.fork (leaf 0x17a2b45288d) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1da3346588d)) (.fork (leaf 0x2d03a03c0700d219832048) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023c4748b1)) (.fork (leaf 0x14227448821) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x19e27c4780f) (leaf 0x10760740c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(start h 5 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(low h 52 [51, 50, 56, 60, 36, 116] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1548f8)) (leaf 0x17e2dc4b837)) (.fork (leaf 0x1ae1dc2c857) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1a228448889) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1da3344684d)) (.fork (leaf 0xfa1b43582d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ba1742d84d) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x17a2844e81d) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b235469895)) (.fork (leaf 0x2022043c841) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x2402803004003004)) (.fork (leaf 0x1622bc558a7) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1b21642b849) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e639c728e3)) (.fork (leaf 0x1b22844c889) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1ea1d439835) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1762bc5588b) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b232462889)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x122894))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1c23646b859)) (.fork (leaf 0x19a2744888d) (leaf 0x1308b0))) (.fork (.fork (leaf 0xb615429813) (leaf 0x7a0d416825)) (.fork (leaf 0x1e22c457891) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x2b3)) (leaf 0x17a2ec598ab)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x19e32c6388f)) (.fork (leaf 0x1de1bc3584f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x15229c52889) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ae324638c3)) (.fork (leaf 0xc217c2d81f) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1d239c72869)) (.fork (leaf 0x17e2844f897) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1b235c69857)) (.fork (leaf 0x11e23445883) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xf617c2d853) (leaf 0xb8569236))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1b627c4d88b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021e43b869) (leaf 0xeddd43a6))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x20238460881)) (.fork (leaf 0x17a2c45688d) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1a23346584d)) (.fork (leaf 0x1ce19c23827) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1de39c5786f)) (.fork (leaf 0x1c22844e899) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1be36c6985b)) (.fork (leaf 0x13e23c4580f) (leaf 0x106605408))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xde19c27847)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(start h 1 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 17 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1568fc)) (leaf 0x1822e45a899)) (.fork (leaf 0x1ae15c29817) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1fa3746689d)) (.fork (leaf 0x1a62cc49883) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1a233c6584f)) (.fork (leaf 0xe21bc3582f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x107147) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ba1742a84d) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x18624c41803) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x12222408809)) (.fork (leaf 0x15e2ac5382f) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17a2d45689d)) (.fork (leaf 0xf21642a819) (leaf 0xb4561234))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1d2394718c5)) (.fork (leaf 0x1b62744d893) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1c234467891)) (.fork (leaf 0xf21dc33837) (leaf 0xeadce252))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1da2b4558a5) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x19e3346588b)) (.fork (leaf 0x1ce1dc34867) (leaf 0x123896))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1121ed)) (.fork (leaf 0x14227c4e821) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1f23646a8c9)) (.fork (leaf 0x13e2444788b) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1622b41882d)) (.fork (leaf 0x3603c0600b11582a048030) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 88 [86, 84, 96, 72, 120, 24] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xb215c2a849) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1de37c6784f)) (.fork (leaf 0x1e61dc3a873) (leaf 0x128820))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ce33c63847)) (.fork (leaf 0xbe15c2781f) (leaf 0x121812))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1e23a472869)) (.fork (leaf 0x1be27c4b81f) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1ae34c4b857)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x13e25c0f817)) (.fork (leaf 0x1622bc56891) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x2023045f8b9)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1de3a4738c7)) (.fork (leaf 0x13a26c4a81d) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1e635469893)) (.fork (leaf 0xfe1ec3585b) (leaf 0xf15db256))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x5d03a)) (.fork (leaf 0x1da2f45682d) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1a23346284d)) (.fork (leaf 0xf61b43582b) (leaf 0x12581a))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1ee3cc69873)) (.fork (leaf 0x15629451883) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x11018f) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x20238440861)) (.fork (leaf 0x1e62ec59893) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x153876)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xbe1642b817) (leaf 0x2023e440879))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1a224447889) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1da3446688d)) (.fork (leaf 0xf61ac3182b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x109145) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1c62ac51883) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xc21742d81d) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x17a2844e895) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b635c69893)) (.fork (leaf 0x1021f43d875) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x6a054)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1b21642b855) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1422644b889) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1e61dc39863) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x112a23)) (.fork (leaf 0x15e2b45588b) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x19231c62889)) (.fork (leaf 0x10aa13) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1d239454869)) (.fork (leaf 0x1be27c4781f) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19a2444688b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xae15429843) (leaf 0xba16c0e81b)) (.fork (leaf 0x1822c4578a9) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 58 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x15787e)) (leaf 0x1f22e45a899)) (.fork (leaf 0x1ae1dc2f857) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x10e1dd)) (.fork (leaf 0x16a2744a893) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1de37c688cf)) (.fork (leaf 0xde1ac3384f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16e2bc538a3) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ca33462845)) (.fork (leaf 0xfa1742681d) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x15224444809) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xe214427849) (leaf 0x19222424809)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xf617c2e85b) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1a233c48851)) (.fork (leaf 0xee1cc2b837) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x2023f470881)) (.fork (leaf 0x15a2ac4682d) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1b63346588b)) (.fork (leaf 0x1ce1dc33863) (leaf 0xd4da2342))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1e23bc678af)) (.fork (leaf 0x14227c4c821) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1f23646a859)) (.fork (leaf 0x15e27c4888f) (leaf 0x1318b2))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1722d41c835)) (.fork (leaf 0x16e2d4598a3) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1558fa)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1ae17c2b853) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x16625449883) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1da1b42682d) (leaf 0x12681c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1aa334628c3)) (.fork (leaf 0xc21742a84d) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ee39c63867)) (.fork (leaf 0x17a2744a81d) (leaf 0x126645488)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ba35469855)) (.fork (leaf 0x20220430841) (leaf 0x12d82a))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17e2c4578a7) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1b21642b819) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ce39471863)) (.fork (leaf 0x13e2744d88b) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c2344678cd)) (.fork (leaf 0x1ea1d42a835) (leaf 0x129822))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2023f47a8dd)) (.fork (leaf 0x10f1ab) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1d234464889)) (.fork (leaf 0xd619c31823) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1da3945686d)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1f23646b859)) (.fork (leaf 0x15a2744680d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xde19c17827)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 60 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 58 [42, 26, 122] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x2b9)) (leaf 0x17e2ec5989b)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ae2644b893) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1de33c6588f)) (.fork (leaf 0x108a0f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1622a452889) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ce35c648c7)) (.fork (leaf 0xbe16c2b84f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1f23a4738c9)) (.fork (leaf 0x17e2844f81f) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1be3646b857)) (.fork (leaf 0x19623445883) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xe214426849) (leaf 0x7a0d40e815)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1b6354698c3)) (.fork (leaf 0x1021e43a859) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x7)) (.fork (leaf 0x1da2c45682d) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ba3346584d)) (.fork (leaf 0xf21a433829) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023c4768d1)) (.fork (leaf 0x1c22844e891) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1b634c4d85b)) (.fork (leaf 0x15e27c4780f) (leaf 0x107607262))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xde1ac2784b)) (.fork (leaf 0x1762dc59893) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(start h 4 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x154878)) (leaf 0x17e2dc53837)) (.fork (leaf 0x1ae1642b847) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1fa3746d89d)) (.fork (leaf 0x16228448889) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1da3746684d)) (.fork (leaf 0xfa1b43584d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1a632c61883)) (.fork (leaf 0xba16c2681d) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1422744681d) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e636c69893)) (.fork (leaf 0x2022043e841) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x610a212422843084)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xf21642b849) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1722844c889) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xea1cc2a835) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1762bc558a3) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1a232462889)) (.fork (leaf 0x1021842c851) (leaf 0x122814))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1c23646b8c9)) (.fork (leaf 0x15a2744888d) (leaf 0x130830))) (.fork (.fork (leaf 0xb615429843) (leaf 0x14227c1081f)) (.fork (leaf 0x1822c457831) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 59 0 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x18ff1862e)) (leaf 0x17e2f45d8b3)) (.fork (leaf 0x1ae1dc2b817) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1aa2744c895) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1a233c4784f)) (.fork (leaf 0xde1ac2782f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ce2bc53827) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x19e324638c3)) (.fork (leaf 0xc217c2d84f) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1d239c728a9)) (.fork (leaf 0x14227c4d897) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1b235c69897)) (.fork (leaf 0x1922a444809) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe214427811) (leaf 0xda1341680d)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1b61742d81b) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ea394628a5)) (.fork (leaf 0x17627c4d88b) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1a233448851)) (.fork (leaf 0x106a0b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x2023c470881)) (.fork (leaf 0x1622b45282d) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x10d1cb)) (.fork (leaf 0x1ce1dc33827) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1de39c6786f)) (.fork (leaf 0x1822844e899) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ba36c6585b)) (.fork (leaf 0x19e27c4788b) (leaf 0x106605262))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xbe15c27847)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(prev h 63 7 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(bitC h 36 1 0 (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x15687c)) (leaf 0x1822e45a8a9)) (.fork (leaf 0x1ae1dc2b853) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1a626c49883) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xe21bc3584f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1111a5) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1aa334648c5)) (.fork (leaf 0xba1542681d) (leaf 0xc4581300))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1aa3144a855)) (.fork (leaf 0x14624c41803) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x18620c21803)) (.fork (leaf 0x15e2ac5388f) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1822f45689d)) (.fork (leaf 0x1b21642a849) (leaf 0x11a804))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1e639c718a3)) (.fork (leaf 0x1762744d893) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1a233c64851)) (.fork (leaf 0xf21dc33857) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x2023fc7b8df)) (.fork (leaf 0x15a2ac5288d) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1b633c668cb)) (.fork (leaf 0x1ce1bc34867) (leaf 0x123816))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x10e1ed)) (.fork (leaf 0x1c22844f89d) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1c23646a859)) (.fork (leaf 0x10e18d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xde1ac1782b)) (.fork (leaf 0x1e22c456831) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x63e)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xc21642b855) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1ae27c4b893) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1de37c6788f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1d22e454889) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ce35c678c7)) (.fork (leaf 0xfe17c2b84f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1e23a4728c9)) (.fork (leaf 0x17e27c4b81f) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1ae34c63857)) (.fork (leaf 0x1962ac45883) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xe214426811) (leaf 0xbe15c0f817)) (.fork (leaf 0x1822c4578ad) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1ba2744d895) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e6354698c3)) (.fork (leaf 0xfa1ec3585b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x5702e)) (.fork (leaf 0x1da2f45688d) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1da344668c5)) (.fork (leaf 0xf61b435863) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x14e29451883) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1c23746d89d)) (.fork (leaf 0x10d18f) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1b235c2c857)) (.fork (leaf 0x1e62ec598a3) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(finish h)⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17def42a6)) (leaf 0x1722dc53837)) (.fork (leaf 0xee1642b847) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1ba36c6689d)) (.fork (leaf 0x16224446889) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1a23344684d)) (.fork (leaf 0xe21b43584d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xae12423843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1a631461883)) (.fork (leaf 0xfa1742d855) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1d239c638a7)) (.fork (leaf 0x1422744a81d) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e635c69893)) (.fork (leaf 0x1021fc3d85f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x79072)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1822f45d8ad)) (.fork (leaf 0xc21642b819) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x2023846f8d9)) (.fork (leaf 0x1422644a889) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1e61cc31833) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1762b45588b) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b232463889)) (.fork (leaf 0x1021842f821) (leaf 0xced96242))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1b235c6a899)) (.fork (leaf 0x19a2744688b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xae15429813) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1622bc54831) (leaf 0x14d8ea)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 58 6 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩,⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x18bf102ae)) (leaf 0x3703e0600b916c2a04c038)) (.fork (leaf 0x1ae1dc2b847) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1aa2d44a893) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1be3446784f)) (.fork (leaf 0xfe1bc3584f) (leaf 0x12781e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x10815d) (leaf 0xc758723e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f23a4738e5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x15226444809) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xc214427811) (leaf 0xba1340e80d)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1822fc5d89f)) (.fork (leaf 0xf61742d81b) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1d2394628a5)) (.fork (leaf 0x17627c4d893) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1c234466851)) (.fork (leaf 0xee19c2b837) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x2023e470881)) (.fork (leaf 0x17a2c4568a5) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1b633c6588b)) (.fork (leaf 0x1ce19c31847) (leaf 0xd55a3344))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1c22844f891) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1be3746d85b)) (.fork (leaf 0x19e2bc4888f) (leaf 0x105e04262))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x20230440841)) (.fork (leaf 0x1762d4598a3) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 62 6 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 45 [46, 61, 13] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1857032aa)) (leaf 0x1722dc54839)) (.fork (leaf 0xae14c23817) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1ba3546685d)) (.fork (leaf 0x16625c49883) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x10616d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ca354628c3)) (.fork (leaf 0xc21742681d) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x17a2744681d) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1aa34c62855)) (.fork (leaf 0x14622c41803) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x12620c09803)) (.fork (leaf 0x1de2fc588af) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x17a2ec5683d)) (.fork (leaf 0xc21642a819) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1e6394718a3)) (.fork (leaf 0x1b627c4e89b) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1a233c66891)) (.fork (leaf 0x103175) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xda14426845) (leaf 0x2023f4768bd)) (.fork (leaf 0x1da2c4568ab) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x10a163) (leaf 0xd259d338))) (.fork (.fork (leaf 0x10413f) (leaf 0x1da3345686d)) (.fork (leaf 0x14227c4e891) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19a2b44680d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x620bc1682b)) (.fork (leaf 0x1822c456831) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 60 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(bitC h 57 0 1 (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x2bd)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1be33c6384f)) (.fork (leaf 0x1021c434851) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1d22a452889) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ce33c638c3)) (.fork (leaf 0xbe16c2b81f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1d239c64869)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1ee3646b857)) (.fork (leaf 0x19623c45883) (leaf 0x12f82e))) (.fork (.fork (leaf 0xc214426811) (leaf 0xea1541a815)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1b61ec2d853) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1ba2844e89b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1b635469893)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x4f01e)) (.fork (leaf 0x17a2b45282d) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1da3346584d)) (.fork (leaf 0x107169) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1822844e821) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c23746d8d5)) (.fork (leaf 0x19e2bc4780f) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1a233c2884f)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(start h 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1816fb2a8)) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x1ae1642b817) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1c23746a89d)) (.fork (leaf 0x1a22c448889) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xda1ac2682d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x19a324628c3)) (.fork (leaf 0xfa1742d81d) (leaf 0x11e80c))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ee3bc73867)) (.fork (leaf 0x17a2744a88d) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b235469855)) (.fork (leaf 0x20220438861) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x640a813024043084)) (.fork (leaf 0x1de2c4578ab) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xf21642b819) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ce394718c3)) (.fork (leaf 0x1b22e44c889) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xf21d42a835) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x10ea1b)) (.fork (leaf 0x1762bc5582b) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1d232462889)) (.fork (leaf 0xe61ac33863) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1da394668ad)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1f23646b8c9)) (.fork (leaf 0x19a2b44888d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x15a29416825)) (.fork (leaf 0x1622bc48831) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 59 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x2b5)) (leaf 0x17a2ec5989b)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1c237c6789f)) (.fork (leaf 0x1aa2744a815) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x19e32c6384f)) (.fork (leaf 0x1de1bc3582f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1622a453889) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ce324638c3)) (.fork (leaf 0xc217c2b84f) (leaf 0x120810))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1e23a4738c9)) (.fork (leaf 0x17e2844f88f) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1be3646b8c7)) (.fork (leaf 0x13623445883) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1b617c2d853) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021e43b839) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x5)) (.fork (leaf 0x1da2f4588ad) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x19a32c6284d)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x124818))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1422744c821) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1be36c6585b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xee19c2b847)) (.fork (leaf 0x1e62d459893) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(start h 2 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1887092ac)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xbe15c23817) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ba3344e85d)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1be344678c7)) (.fork (leaf 0xe21bc3384f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ca354648c5)) (.fork (leaf 0xfa1742a81d) (leaf 0x11f80e))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x18628c41803) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1322240c809)) (.fork (leaf 0x1de2bc5582f) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1fa2f45689d)) (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1762744d88b) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1c234467851)) (.fork (leaf 0xf21dc2b837) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x15a2ac5282d) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x19e3346584b)) (.fork (leaf 0x1ce1bc33863) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1822844f899) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1b235464859)) (.fork (leaf 0x15e2444788b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xea15429845) (leaf 0x1622bc1882f)) (.fork (leaf 0x1101b1) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 61 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xf21642b855) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1be35c6789f)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1be33c4784f)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1288a0))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x15e2b4558a3) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1be17c2b84f) (leaf 0x121892))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1f23a472869)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1be35c63857)) (.fork (leaf 0x13a2444688b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xee15c1b817)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x2023045f8a1)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1de3a473867)) (.fork (leaf 0x17a2744d81d) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1b635c698c3)) (.fork (leaf 0xf61cc3585b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x6604c)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1da374688cd)) (.fork (leaf 0xf61bc35863) (leaf 0x12589a))) (.fork (.fork (leaf 0x105145) (leaf 0x1e638c698b3)) (.fork (leaf 0x16629451883) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x12223c46889) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xf61cc35863)) (.fork (leaf 0x1ea2f45a835) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc3c226842e8487262c12142a396fa1d143fd88388543238409d4035806a2de414e429fa00615a4802429d96fa214c5be87410caa21bc41d429b871a2e0214ccdd11bcd0a5670f82931c410a2651c89f484f7304436842798e8a1c2c38241539fce054c7f442779e82110c7a142759e263ca20a8cf8102a23e0a138d00704e109ce5c0852b071905560aa901084e30554807426f954e2a945c9426d948a12fc5c0426b966a2cb45c942699312097a133cb3510ea2d7a132ca99189a2a7212eca450be20972131c7e70e0909865bf89111882243a0aad00b02aa403212dc5f104b5097e3fe87fb027509763638c1b0d91096e43786550d8d09663fc87f70275095e3d58c290f5909561e0847e848f228458e8a6e848b21bc41d4243931204ea120c391170108fe3fa8b86847b224c488423b86720ccc09c422f868a08ba11cc16f050d08de39287aa846b110421e813c8467296452d813a84632ce45c3422f867a04e2116c72514b61c12115c7b5184a1eba114c127025204f2107c89f155229c2106c9491701082e1e683cb027108261cb839d0279081e815903a830f061c7404205830e39fa101c1871cf908060c38e7a83e7061c73c416982d236420f8c1691b1d07be0b48d8c83db05a46c541eb82d236220bbc1771b0507a60bb8d7e83cb05dc6be41e182ee35ea0efc1771af105fe0bf8d5e83bb05fc6ae41d582fe356a0e9c17f1ab107460bf8d56839f002c6a741cd831233e20dec18919ed06ee0c48cf48373062467941b781d2334a0c1c183198506d60c18cc0830b061465a418b830a32ca0b8cca5031605c464b41b38316324a0d8cb710e2d06be1eb8138835b1c7c3d941ab9702148c0cfc3170711065637286e71725064e44e8aa911ad064674c8e9b031f22f418c8b80830f39d40008e768303332c666862e82ff354c0a58d5482ef35d46bb872a82db35845e78d6282d336140a78d8682b719945be40fb9a7e34f45e48d1281d7349c07d400b801634e46938159001605f40c48d3901d633a467c8d0b001606240748d3901d634ec68f8d211a26341c67b818f19c9056667e8bc719fd03ae6938cdb177a3372005c19101d6062467d817d19da061c66c8183199205a40ad816d02ee05fc0ac800b207240dc62c400b8016319a0acc15918e905fe0bf8c7e82ef05dc646416d82da32720adc15b195905a60c08cba81d706240be80e9030606146878d1119fe33e46748ceb19ba33546618cb5032605c40b48c95192e324464280eb1905064e6528ca10d6906460c4817d01d2348c6928d13031a342c67c8ceb031f334c6658bb5199906366898cfd178a33fa0c5c18b1902051c641418b82d232120c4ccef029a33c20bec0e9030e335a074c189031605f40b88169194e32a46508c95192e324464280e91905062e0c28cb68313060c6624187830e06140c08cb8830f060c6634185995e000c6584183997a052465f418182b605f4655415b82da056c64d416d82ee05b4645417782fe05dc63e417f82fe060481b903518ad06060058c6482ff0564639417d82b605c464c415b82da056c644416d82ee05b463d417782ee05f481a903318a905f60058c6282ef0564638417182b605a4643415b82da056c63c416d82da05c4819903118a505c60058c6082db0564637416982b631dc0b4816d205e40b4627416d801631720b4c15918d5056e0ad8169206240bc62841698016317a0adcc6d02b32dcc634400b96de316a004c009180e002a0abc009180a002a0aac0091806002a0a9c0091802002a0a8c00917fa002a003c00917ce002a002c0051746001a0a7c0051742001a0a6c005173e001a001c005173a001a000c0011736000a0a5c0011732000a0a4c001172e000a0a3c001172a000a0a2cb7516e22e3a09ecb7316de2e3209dcb7116ea2e2a09ccb6f16e62e2209bcb57001504d6579800a8267291c005413191a2001a096c8cb000d04ae4638006824723140034121910a000a08fc8810015047639b800682371ccc00341198e5e001a08bc6fd00050456326800682271924003410f8c8e001a086c643000d042630b8002820f183c00341058c1a001a081c60b000d0406304800681ff181c00340fd8c02001a07cc5bb000503de2dc800281db16dc00140eb8b5e000a074c5ad0005039e00385ab0009039600385a90009038e00385a70009038600385a30009037e00385a100090366001859f0001035e001859d0001030e001859b000103060018599000102fe0018597000102f60018595000102ee0048591001502e62b98008816f15c400440b589960022059c32f000902c6196800481370ca4002408d864e0012041c3210009020618f800480ff0ba4000407d85c6000203dc2d9001101e60c9800480ef06440024075831e0012039c18d000901c60c5800480df061c002406d830a0012035c153000101a6061800480cf02fc0024065817a0012031c0b90009015605b8004807b02d400240398166001201bc0b1000900ce0408004805f01fc002402d80f60012015c079000900a603a8004804f01cc002402580de0012011c02b000100860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e0028017000d005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x383420ccdf9082f37941abcdcf03d736ec0efc1a51b4907466a1818a834b0cbc0d281eb03be35946a081d0834b06946cb432f9a560cae6808d14830332440c04207991e06020e6c207039a0cac81041cd839a40a2103c207065e0cac80f432f839a409a0a9c1531fca0cbc7ed415382a63fba194c3291fc60cbc7ec432982a63fb2102c20506623dfa102c1511f15080e10183311ef9080e0a88f88840308041988f78840305447c241ef83de08040c88ea484030ce475941ef86663b020f6c1ed03de064475141ef86723ac20f6c3331d7d07960f281ed03223a820f6c3391d5d07961998ebc83c307840f281911d3d079619c8eac83c30ccc75d4187830e07841b28e6483c30d1473941d3840a074c1b28e6283a70d1473841b9840606e41b28e6083730d1473741b5840206d41b28e5e836b0d1473641b3836607bc0668d6b03c906ce0d28d9a8317062c0f681e103a6359a0c5c1a51b3106060dc8329030206d40c581b306ad0b667ee81cf1fbd029e0a480a705b10d7e7a08f4306060d7a1acc00111ca22dc446432396fa21bc1ac431f80020c8a063cb790f7a0c7a042c149018e029c04242e7851a059417382de85df052416c42b385de2e1a133c16f05650026004826685ab06dc16a4193800a064a116c14b0459104e69f86dd1a79104621b8bbb086107163508c150d4d070e5bc81c3179a0712207c83b16f903160a680c4881b0004446440b800a235a204c9431701101e41e8b7c880b20e45be42ed80020bb2201c91916fd100648b8b7e87fb25345c043fb928a2e021fcc947170105760a5815c87ef0524042436986d22dfa1fac1470061065e0a78196839307245bc43f383862de20dfc1bf16f10fae0e28b78838f071c5bc43e98a0a2e12170c14b0e09001e00382e087170e2c5c0437186e22dfa1b5c36b16fd0f964888b7e82af055c5ac439387262e021c4c38917010f8e5838b8687c32c2c5c343df96062e1a1eec83f16f90e1e5868b8683ab2c245c341bb960a2e1a0c2c1490c3d056641d8b7c809720dc5be4049809601245bf85d716f103360ea80cd1a8e34f469f86dc819b0e1c0dd8d2702b206ec6938387019a061468c8d0103720ca40c081b503160d5c0d98c8f175232420accd131a2e05640c240cd99fa033467f43db96fa20e4616883c85472df442982a2838307045bc43d186920d4409c43cf970e2cec3fa8300879303540698138878b372c3e08dcc877b051c46e85ef0b7906b63dc81ac871b08ac08c87bd028900be5c08389071a0c2c017813c87232e145fa850486af0d5c65141bb837634c2196c32d20010e3e1968ffe870f06ec69941818302333a194c32919bd0e160d081a3035d0e0e5bf804500660daa1c0c0ad059a09f21bfc91316fd0df645089a686f73bbc1cf8ef086eb387c40a8e2086df3d044e48f4286db2dfc1b4808d06d50d9e3e7821d028a001409e43659cb606dc72c43639c5a38bc70f8e211c262f9470543619dde2564778435f93b62e4a1aec36d16fd0d6e437883686b319bc41b41cf8a5a2bac5c041bd85160a120dbcb7d10e5063639487aa83132de40b382bb038105fe1c78b8082fb051c2de416782ce1c545bc417792ee25cc09d416d887e10ec5c841699dde0ebc77840e993fa280c5bf823b056d002e0b6835902d205dc0c18d7302fe06f40db800b01d205f40c48d4f1a7a354467e818d039e33fc69f86751999073e6698ceb039e33fc69f8cdd0d55073e67c8ce519ee343468f80eb1a6906de0db8d07039e03ec68d41bd839e03ec0de8d1f1a6e002c6a84359834a367a0b6cdb51b660d646d0816d1b450d660c18d6f03d207c40eec1a51b39060e0ee8359037634dc0c181bd1a410d666a681bb1a62349c6a58d3f179634f20ddc1831a3a346c0c6818582e2340a0c1c171036e34220b8c1bb06b20d6c0c1818506ae05c21adc18119a10d661948ce086af32842f98c9e868b399c0038e6886733a9c0028ea886673ad41998eb506863ada199cb7f06663ad41a78eb686672e0446f8eb686633dd41368f76865f0cbc7ea8ad11fa50cbe5bf832f1fa62b4c7ea432f96f23f4c2898fd4865b3ff417d8ffa8657406c0ab901c839b408c0049024837b06dc68681cd065205f467441b7837a0cac0c081b686570ca467241a59b2606946c98b7d0e9236520d2cb791b2a06945c24259970e09641218b028653336c0578cdc864f05140a6813c864b2dfc5038b7f0ba22384488432386220d241764321970e25d4177431f8b961e2218ec3bd12b22dfa083c7af0232041c0a2431b933a31144d2431994e630ec53a430d843e2e4208cc7ab02321eba184c3bf076a04f2037c06f060b029409e43039e823d0c4f14301970e2c0c6228b0a835f0f4c0d742ff90de1b1a17ec78316f10bee590854d170d0be636b814485ef0884111813885df2c745268b0c85d7215c15f8b7885d3122c24686a485cf2edc12842e596f20674171cb7902ca07dc0e342df851a059412942dd81ea214c0238b7885b7153c148824e85b3088c04242d3851a08840b0825285a314242868b9085972e041c9826c859325944b58144858b22844fe897505872c744cf42c1934630ec4d2410d8d96043436342b784120daa159c28d050901be13e828300de0abe147813c85573ee45568fba8553277c4f28144854f09345d98250854b)) (q (ReplayFast.packedGroup 6 0x10ae16c842a8667142c19941e58a1607920f6c50b03d91156285846083670b640d9418385b2060a018c18105b200c2066c2d9019907ce0c0850b05b207cc79841b585b2142c0c081b48323060416c850b032108ee0c0850b05b208ea0f0c18105b2142c0f08f0a86cb060416c836483d70b640c081ea83bf0b640c081de834b0b640c081a483a30b640c081d081f70b640c080fa8853002c22a4207840e10a20a9c20702a50ca610383288663081c19844918a7e1242243c53f090d080e29e8202840b14f47b382048b0714fc7c945818a7e3e522bcc65b0cbe04ea0abca1d02ad05e60bc815c8aef04e40d78315085900ae0e0802b038d0d6e1ad8b7c8aeb04ec2b78893133d0bf614a8e2c818f2de406385cb0f7a0bf22b9c145097e22c454e4519916e14622b8c9a1186e268a2b7c97b12fa04ea2b6cb3b074b2c741d2456b889e026c09e42fd98420bf2193ceef064e3bc2227c447089e2e4219dc33b068204e22b0cd3f0dba34f22aec56702f609fa2adca4d097e29d22a9c18105b2069414c83c48aa3239c51889f48133025c04c899e8a9f2e14287819d07d11536048828f04a515265be815907ba19ac12f454786f63b8c2a2cec31d99095624482548a7705541c782710a7514e646c88dd027507c625983c10859002e16c81f10a8a36dc2a08539001515160d9800a8a8314846d0453f9f1a294c7c742d99ac2059c6b1420785b22e120c0c53f0302174c103453f96f214fc0c085d5040d14fe5bf8207009a060229ecf6b14363da229dd019039914e60c180cc830b19a431c81848a6f0f146d1443d93ca2672029c053006a0fd2187c30f087a104229ac88f115e1032299c317096610da297c6690cda04ea02ec05d0a5b00ec1fa44018d9a03f436343e5982a269a028c03500a20fd21bfcb7f0802100c2ea8ad1038104b61bf812d07c9145618982ec874b29341f1418b8a2a100a04fc3a50279021e04f808682e33cd47a540fb82e203ec0c545299d9a3b8a290cdcb03fe373228fcf4108a63d0a28ecdcb0f9e373228dcdf71bfd0aa67a082a91e85044e4d38113133d1466449840c8143028406245179b961f1c6e64515981a1002170c2e10275143679c8f4e810f021c1fb450b9d06229474244a780be129a283cdff1c2514162e4813a89ff170c0be44fd8da23064365410187ca040420144f78c760612279c56702f60e02067c0cf01a204e2278c89906b113b65bf850f008e0da2275c28117a20a0a274c13b09b605f2272c74f0095138e0258c2b080d13862e3817c89bf0bac20344dd851a05bc25a44db8e9a1d2c09d44d7834204e226ac0af015a1b1a267cb9304de2b1c539410788120fe40918106899b1d1c3a2813a899717240be42ef87ae033c17744c982c606640ae44c7851e029414044c5949e294409d44c3912a1032257ca4f095d13062b1856907bd12fe5548aab028912ee5bc81fb008a070a25ac285177e0a1a258c54b05f606ea257c89706b112b64338847081d12ae17982ec894f00ec068819b07e9129618a82ec894707dc0fd813c85df02ac04582ee89432de415d81630381127e333818486a70d4c1aa8138893b295452b813a89333d3c7a882771e6a3c5c790449793fa267a213cb7d0e9a19cc02542019f223db410044259e8e3d62211cf1d1e6d108678e8f30883f3bd4785419183223b7a20ecec91dbd0d167648ee486670d14199441b9c4a38e220cce251c7d105e6fd8e0e877f37ec70a41df83be379a018c0311b850d9e6d38dc286cb00c46de43579b4e36f219cc23b084e3d2211dc1f3084a3cca0f9c1f308463c7a0f9c1e108423c320f0c1b506ca3bda0dac19106723b820c8c191036a07840f98e8a8323064476541b583d606d420f8e5083d707ac20e8e3a83d707ac20d8e2683d707ac20c8e1083d707ac20b8dfc83d7077c1ab8de883bf06940f58dd2834b00c40ef8dbe806307440d28da8801b003c006814700ba08ec0184327877e256c4b183b5064d0cbe3e3821506cd0cb65be874d10de19ac41b42638e9629440a587250e1a098a13cc14b14ae1fec13c432b96861c6a16bc53309ed07a62c082d682e305c40f4418b82e234b40c5832f1a8907460b881d1065634ba0a9c153065910a6214832c892b3edc7e144939f6a3f0a248cf971f51121e7cb8fa689033d9410244799e7a3d52237cf3f1ea511b679e8f5288d73c4c79544699dd63c02233ceed1e01118e7768f0288c307bc76a41879c8a061a22fce47030d117670e8e3088b7386c71844599c3a38ca22acdf31c0d002e0058dde83e3002c6ee41e99a5a07420b8c1e902e234120f4cd011a31073680981cc83bb404c80b40cd819a371a0d9c0cd1b89002e066800b1b91060e0d98daa819b11540ee81f103d203340c18d7088ab06cc6d8442b836636b20e6d015039905568048154865b3fdc196438f9fe60e3a0a9cfd102a510a67e7815286533f3419443319f960ca2102cf730409080e7b8820282a33dbc0a883311ef505460a88f86884f3cbc212cf1b08473c24210cef306cb3b7419cc1911d8d07be74a81ee83db3a440f641e59d1a0792199ce8903c106460f9833306723a1c0c88e9c86730ce4755433386663ae20c3ce57030d074e72a81d28373394c0dc43459c9e06d20f9c41f03e60d1472683651cb90d161a28e6a883f38dc20ece230837) (ReplayFast.packedGroup 6 0x2e345800b1be638220aac29f02a909c614f82708d471844787469f8d1637ba34ec68b1bd50fd63088f1084f709ec366404f809e0fd2006c139079200fc0064699807e0354006405b807e016a0f0cb7f091613b20dac68b0c22195c0da841f0b3a078229dc29f02a614ea34ac1670c0d00960128394883310640dc468f947212aa0afc8a10c9d05760af815c8b3b3b641d68eda86c738641b142b18b3a2e02156c2b1055a04f2345cde1044e378a17ece0b1c2e0bf2344c04506d51a165be815910dd1a0e4378548843701141ce821a8cf7011415b46798b523ec224dc8e511ce04ea021c49b0085135e0d184d68cef0b9c33b45d388360cca026c5d3009a2de2021c04306e519de157813d012a094a33acaa90b2519c6259866d886a2efc21b466985761532333cbf508fd19960b281ca8cc3032c23f464d8cc6193232ecb810a560d2c1c4465b8cae349c2b081a48cb30abc14341d183a2195e67e815b19fd194e1dc8ee68ca304e4055842c83a307442b0464f93fa269a326c85302b1192e0b38a6e8a7b11344ef853c804f2de40208027037d192618b85670a7d191e5be884d07b50c2677783091de1191605686408c8706e47148e3c8bb33bbc2ec8ef08c8310b45fc842e861f08d41878433014604f20a8c58102a20b64285818106723d7a0dcc58103710cce2c0833283a716040e9445f8b02117a0c3c581030d06d62c081b4832316040c841e18b020782239c47308ee10b22dac6570b6918fe32b8a0713e918f617d83868a7b14f409e43c3878618ee18382ec80b7035402d83f48c732df43a5832280ab10dc02a842c8c6b2e1c4c083de8c67195442688428a370dbc79643759c5a0d8c1ba851a8c5b17a427043198a220c62083c8e7020d18a62f8886f0231189e77789631de114462888ad116fd188e54b8c49153105a67778ef102d2027a310ca0313fa13b230fc09101e913be29184ee8c3b18ec36340a181220282148c29105162e4230dc28d02e60a120bfcb8107262ebc0bf42c99dde0b247784619970214c430bc0610711185605684b70859160672582bf1c9103362c080cd0c263702066c0cd1bb1184e6e58dcd17be36da308cf0707b23c12270c65f09c1183e5368c4914dd05e611084d302f1092604b82bb04962f84124460d96f2012415d81c88c17009c01281c88c13238c27f405d83460172303ca71187229d2302c6670cd604ea0fecb8100c212e41c4406583fa07e45c84063827a0abc04a803d80c6019401e80c48c07368c1b38b791baa375c2908db706ad180654a8faa891b12345bf45ff912605dc20645fd8be217da2fdc655108517e67a58f4d06de3cb421045f790f206322fac251176e094a22ec97508b9121e0a782f888bb2c74243445988ba116470f8e211c2e2f9470545ed93fa25d44fa410f8d42043c34f4491802200540d78311096610b2243cb87037630d41c34205840a12420f2c205090d06e60dc81e4836706cc6ec4581819a376a248c581092117862c08fa483df05447a38f5e83db07b428581ef1dad160e0f68ed2877307b4768415182a2160a101cf6304050d7e15487cd0f920d7a15fc2bf10c22de2064c8af07710176064805c8a33236428c45dd89660cd423f43a5874a2e1a2b6c56d170d13c652784f0895b12b45be45db970e2c745268b048aab0bec2aa45bf869216fa18ac33d09a20c5227bc98309ed17664ad830912c614f22c4c9890b11138e2718b7c895f25cc257436788560d9a2ebc3c30871173e1e085328b972ce41c345c989a2134c09c45c38fd606ea2e0cb1d170d16fe26885148b7b3d8410141078bde041a096c12d028916ee4b78b8688c3118424343a99d8a3b3218ec3a9063a2e420efc1a503be0a642908db6807b00dc01e824e80d33d2c033c5831eba0542032c06500d2093a031c06300ce093a050c01f003a005c15780a0863b3bbc18e8ef087731314448840c87533bc477783a9077216e65c0836116fd0eb67778bf71de10c7618e83ad1701109621282008543238c15043f9970228e42f883f88b6f28e436345b5947228044fa434f96fa012c60e83dc86870d3c1a18b8111be2dfa2d9c0b1027916c67098e288b5f01040fd81ca814308a405042af851a0aba14dcb8102fe2fac14d45ad96720aca2d5c2f306e50d760b181ca84372dfc1ae8be906d5085e10b821b172102a605483f687070db41c1813c8b5316047d145a7815a167a2d2cb79034207022d1c0970589168633986710275125e04b862f092d167e2198beb0861167603082728b37063c18b8aa1184a2a6a2ccc0ad0865165e58e8a4d0b251656429816316f107065bc850f0381164e5388c2114ed1646001844d0279070602381c0856f2dfc19b82b68b1f058414682a68b1b1d045bc458b917210322c4ca5509850a161428bb90501130e47084c28807085c10d816c848b1d0412242eb96f20bac0b1802a82633b645c08ef91df60d84762841c8203100c0808131028913de33484f68b0f2cec1ef45859b96373410a821d027914fe25e80ad08590be636a82f880e3070403883f280e7092c039824e86e32dfc17a8370895717c4365431587860c5425540b3816604f2265c66b0e8e17ac26542458cde091229ec14f028909565fa825487cb0f944d0448196fa198c1ed44618a7a1202100c53f0a7a08020a8c53d02a1))) (q (q (ReplayFast.packedGroup 6 0xa423a4c19d094607d23a3c05d02711d1618583928e7f1cac31141258966018405682cd0792049239ecb870fd62c8c393403d855e00f409e473b942a1744130440590a610122fdc8530bf51c2e567870b14ae091a2bcc49b0b6910162bc84048e7319bc51a82a10bd911fe067847e8b5b2e1c4b785ac8e6f214c32a840e8e6b063c2064733827a082402c8394834f06a40d3418b83162dfa398cfc7066100f6048803c8b6312fc2c94195954a2a9c0ca41b99bfe16c40dc417f86ce1b241e2408d810202340bf472f8ede1d9c537472d80de1ca602c829b873a0a6a0d3c1a70271146652c85188e4f075462681ba87bb101460f83dc8e472e1c52683ce83a738a40e946ef82ca04f219dc33b02711a861dc86ee8b9b173436b86a086573cd4767832a895312fc5384483890612a433341cf839e2e12390cefd07e91c761b08ec48e372de415d81c0868f0d1c176471997023b641b0868a8e2f05a40a682c88e2b037c154471396fe28542e382608e23122c2ee470d97023b6c1bd86e087c71fd41f14089811204e22dbc4b70196199a208c5790c8d0fb62f885b686573b8c357425d87820fb421b841104ba10c20e6cb790cae1afc02081be83630cac0d8415582aa0732384c7cf0f590dce28783728e0f17c4086461d90de1d2c26d86050c390dce023837289c317bc27047058a121444148864b04a517de07680f90bed085e2268216851319bc14442039e96080a381cac5154a29da380c27104051bb643786ec8dff160c77346fd8082070a262cf4d0405106e20d82c8831b21a43a685e903190b8626d82e089871314261813a823b04ac0a241018a22143c53b8a6f023a0402156c1a105591bae05a86ea8df7136c09d85ef10d2063237cc071027907865bf833f03c11bde5be87eb109a12021dacec516fe1b143518eef1de20ed420e46f58c4a267a027c04f02891bce3e187c517251bc607d83568ddf3b9c2a5cefd0c5911262a58097049d085e2298449042d1b4e76183b68d4f3cec7a7469f9b9608646e643b7868a1b1435183611db610721d8c291076e0ec212dc0af04b50cbe1978dca8bff3ee45568fba88bf372c1c78dcc88ab238406c85fe8193030406b80c883db117c0f64187830e07b2214c45f08a907760c3845482ab05540ee43f587ea10a234ec3f51e4d18b61fa8f24836706cc34f40cd819a1a7a0e9ce4303a5177e6eb869c81d305340748112820f041c5c042dd857e0b72106c20d170113fe3538b7c8437086c5bf44cb8e9a18b221cc4410ace0f0425980a5062e10e222ec45d170d0f0e3698b7c85e30bc41e1434191ba132a0d8c1670361066e2a582488333177c27f40858116021202dc34100b5029e04780a6813b2de40cc84a081130274044405b8336016a04ac09501891066714841887630ec415743bf82ce092a14cc299077d1bb62f487aa82e305c410143eb838e2e941f546038c061a72351cefb0d451b4e32a886b0da50dce24583728dd702e45c845158ace0c5c2598515068e1942152c2a50a151ba61e0848508fd0976057825c8dcf0bec4cf46e58bc61b4210bc2170279106e0a781688667106c19946e38392059c537420d91620832330c4b70cc1166625b85988c4f17847d843b592b60ed4199843308371ae420d43ad9d8a2dfc5c08edb06f61a2a16cceef1de2189c16c41318d460eb409846e19dc61b1236fc15b00951b6e7a08f43089211445c8416d878205b421b46d9808207220dec2c703791b5672081d28da71f8442684068a7b114c29e46cf806616ca364cdd50d391296263820887ff0ffc140433b86761292328c1af0ca10dc61cb83708d8f028c229842e8a2b0c5c0d785150ca10cbe1978dcc8d8b3be43514195832a12fa1d8c3b105211b061ab82988d7f3d047a1865708a2112410b427f97c209fa1c0c22102ea0e02126c24d179a093a35dc2991c011ae614c84168d6f0f0435ac23506091ace7a08f430a3e14f220fc41d0bb2107a358cecf1dc514f64f2853c858318ac4f282c08d5f3be43518f208aa72c742a946ad8c5627944d444339b9637342c2814d071d0c1621b843306160c120dcce3d0371022604483f6816710dc02a80b285db0c4417641eb83d60cca2fcc8a1163a044a138cf231e6a17e41388f4a8d57181409d86a98bd605f2304c5df0c111a9e437835b185e05620c8c191036a107c352c37b1d851a2e20e841e841b256c10645c3970e2c8c2e14181830208ec796836f08490e3626e806e835b06b40a285e307190fee458895b07f514ee6db853a8b23267c44b85788a770d942c84329865214ea137ca43145e09ba32bc51f027a18467a0844d1e85164614c853703bd16067a08f430a3e1644154415d82d605722a9c8a1133d10f6315843c8a17114c09e43fd8ad2158c159438f8f8e1f3c0a242ad82c605e207ece1f055a3882027c0fd02061eba01ac035009d0ce60c8841e841b2e041068c1107f90b664ad814484e309dc78b4201871e09c20efc68b0cae077a0a8c6110d16195c0a841818c22195c34585810402142c0c082d906723d62235c68b0cae154a20fc611083d10a6308846a84eb184413a40318cae00c20f9c6110cae1a2c2c081f28323195c34581908477184434586570b0208ea1b2c65706c907ae32b868b03d5069632b81a481f7195c07d42998d160a6214fc68b0851) (ReplayFast.packedGroup 6 0x349c00088e511c204845c08b7f06da1f34245867b055e0724042808b079a1b9c12641c996f2143c0e88d1301f6349c1c483d0826b1bdc14e8b7916fa19fc34b83230d361a4c15f89f504da28e451d86bd145228d45c0805d05de127c139800105ee0f4426b816303822dfc09a83c105ce225439a81c8826b2dfc06080d90d2e1a6c34982bf0aea08f44498b13031604d4233449f8ffa127a191c98b131227c4139cb7d0fd20c8a093c1270c3d07f63e3899e81072e040fe834b09720184041827286db2dfc023850f09160cfc1b647f996fa097c191434997020c441a4438989ae1e921a4c34907111fde6db83c50c791fce1ba86d48c6f271c31b473f970a2ffc2a74659846a1ad42b4865888d711ac20b4659860a19b45df818f06161cfc32c454394a615a42a1875488cf212442c8b9288c7118c233859d1dcd1fc6030852b07111fbe5c085f115d21d2c26d8b81147222dc24d84088bfb2ba42fe435783a20d5a21bcdb70c7907fe0ff87b68103020404d84368c7b37043644245848a2df2224c097049e112431e4771949a1dc2314cb81003e008431445a38c5e168a144c8db051115c64d085710f8d1f2e15681388b1b056c15d858d0f751b8670b8e2c8c172e0476c83610dc117ee6e58dcd0f961f445c941c98cda110411a860b07161b3c0e444cd899a17ea3d0c3c10f4118a625986288fdb37dc14a81ea8fd31fec396415790b2055a3f2c8e70e891f8e3fa83e084cb2aac38f82648fc315a42b183e086770bcc19d41f5878a2de202cc05903f607d21b8cb7f05ce143c33d837102791f7e38f86ec899305d426447dd970e1fec3b84239851a08e23cfc06d03951ade25986b68c532e0419a879e847b285411e404f8c52013a1f6c86f0cde0fb23edc13b0a7213823eccb7f0a1e0cdc10d4105821a1b2c08281448faf12fc5268a708fab2de428781f703851f4e4ba85da8f9b089c1968639048608942ed45778ace15da3e4c26d1472199a3d2c7a516f11cee39d8b7e8f8f22940f047c58bc61ef411547c3844a0a9a3e0c4b70dd11e665bc819d0e3519ce51c88db0c7d0ebe5c3897b075d18661aa80348b8b2dfc287804706d9156e5c084bd062e18622a8ca7f1f5505f64c08a3111ce19cc0be89f4864f0074193427f8ab605120becae90bde19cc2a88b7f11ce09fc5c2833f140622ec518817d073e143c2e28b7884ff2df43a6427d84fe09f21cfcb7f0812253c0be839f0f3119ce3398b7c8aa32df44c08673140e154204ac0a5012919462b386508f7f17c457482368f770afc207400995ca00223c3ca390f0d1e5e31c82428b8712cc182400994860022026c04d16fd14ee5c3856f0b8511560c78a5908a906ae3cb81aa88d7074429d41df88d6077c5bc472d827617a427441b38366372c06681831b4636845ee8dcc89eb2ab427a451396f22dfc2898ad886ff1cb45c0433b835e0cea0c5c18b06fd10162028b7c8f171e2c5c24397872e2e0239bc73716f913863a684e08e531ca45c04373867e0dca1fdc3fb17011ed65c383e1188e06ea3aacb0d170d08b63a5822c830b262c0c2454f8a9e2e12301c26d0ea9129e1a684a687bb0f745be451992f61462042c223010901761a8805c88ab030422a417f82fe180a3d9c01b002e161200ec021003a16123d8c567085d1e9e17b86588f4b011c250475d84861d723bcc4cb0ef11e8611a866c8ef3090c31f4029872600a41c44259970e2cec12c46d38da62dfa161c8a505e60b0a393c727170d172e52685ca8d831de45c3453b8a761b023cfc20904811d163a28b8684832e041208bb107251e763938b868d071a0c5be41c9805a0722208cb7d0fd61042194cfbd1fe20ca23cdc28d03ee065a2adc70f0ab50bfe2f4866b05fd1e66026836a8f2f0d2c5c041fd97020d2c29581fc8f2b089c3f582de818f2de44298741018d1e4e24e8b868f232c743bd43e3970e2cec1f141ab970212cc0d542cb970209b41658bb104811d1e5be86550c8d1bf63a78b7c8d8336dc5bc8da1078a1b020c2c7f9030908b63fd822c87773d3403343b3815a13aa015c4d700550ec6146828f07620ecc1dd813c8cf72dfc2878017003219ea1d0c3a1052100ce019838a88a31bf409e4359846604ec1218358842f114410b43d187a21d1a3a4c16f0e911e3e28886e28a9f14ac19b854e81e703c407983f287d31d3c1f44617970212f430b478d95a20fa2191cb7d09b60c8a15ac2b504a11e2e292854e8f130aec157803d02ca0a9a3c3c8db0bd90dd66ff82fd1c320dd2269c5f30be206aa246ca170919134626984d1019d1e162b382ef055a15da3c1c50f0a22091c5bf4781970a15fc391476387b2032c24587628eff15fc180477b970e25d40dd47198ba22b3c3c546e396f207ec02086e2832b12fc0ca85e50d9518de51f863713810fae1f58b7887ef3b0c38c438b97020e2c5f98240811f023c1fb45858b0a2de41e24587970e1fd42c347798fea0f7a3bac2270fd609323b8cb87167218d23b1c975096e199a3b0cdf71c160a540f9475f82b6103a1d7cb87163a0eba3aec25f09811cb626e83970e591d6e150863e8eb30d0409d43af893a06ea04fc3af013d1d5e1d684208eab063c49b83888ceb227c33a45fb90d61fd42fd474584be06ea1a3c3d3068d0e5e1cb87448ea709d42364751841e05121d3c2af074e)) (q (ReplayFast.packedGroup 6 0x3b641b086a08abb2e142bf8b8689333b34305435f859a1572181cf2d093202ac79c426f9e5a11e42368f3904ee3c5c1c540ab899202ac2654129860604a41af419584de06521afc6f306bd19ce76c8b810dfe0f8a2cfc0a50882167a314c30b0c51191613686ca82633b3c771813086731c7419c430f878212dc18742939c420a4c70f46338042007c0b4463181be038416440e781ca039c164462d802e00640b443e38a961c741c5434587c62e1a138cec30da60d14265406784e2019a043c0cf010d17ce2f98e128c3f349c07d46199dc6172a14bc57f0c26101a003c297000d185e0fe8f208aa737042a946138fd62e1a1e4ce0b079117ce1b385410d75177e3a4813c8bab1aec27e45cb8d8a132a096c2a1025916e620d868a8a6f1bfc270438b9d9a0e2a1e4c6bb0a6d0a6635d8298871713041c5426787921f02119c233079d06b613685f3127e06b2037c56904ce01ba144ca0704860a222c1c50f090a16aa193c1df0ba63b145bf868b064e06d218fc31f0e45069e1e381a686cb05943cf41a79b6e349c689856106ca069a199ce0b052a0cca270c54b0a8e13820dcc295037114de70984bb852a190a25cc36f1e5a3cd2078cdcb1b9a1a7c078858489573b3425c44139d9e0d12184c1df0ac1013e2f8804f0955069e6938413034d0b665bc819d0a1e12ea138cf2d04e10b2616482d916fe0dec5c0416982d20c242dc44f78e4202ac1fa44158caa21bc272440583a21fdc6d143d5862e159c25e8644878f36dc27b438b8a961384055c59d1dc5023e05583c7011d07164be86f4809b01340e241ad86160e2a016c86f0e8206b2012c02d00490e061778138834f1aec29b83668107030c06b87fd080900d61668b7d07aa2e1c1ec80350fea15b201acb8516fa0a745bc83d707a6069c1a583d5170e0f6403084bd0b960e042c180d5006a016c3fe87fb0baa2dfc29c80830cba10541c645d5970a2df414e8b790a560d2c1ea8b8707b20f5c1e987fd0702051c02d825f04662dfc44985190e6a185a2e5c2270b05157605684f317c215722c1c3d507b2176a1c0c13907fa0e02026c5d5009907460e886c90bbe184c1ab45778d7210622bac5d30b0a1ae22a9c6c90a8203ea225c4b300360c2c3d0444589660cd437443ab8d7215040ef41f783f607dc35b4065894611142258064874f1d3437643a187420eac15743a187420e9a285c42b05f914061ab86b889fb382c14a8e1303a503ee07d86c90bbe184c37844f787ee37042ef87f71b461bc21e1c29f0785061e20b842b08b20bf40c34185830a2e1a018c3f70061138677f862c89973bfc34e43f59dfe0fd2264cefd0d39118e2c184628983160c77443b98772118a25cc3b91dd106ce0d98e02894306cc702400b8366002a066c0cd1c0510ae0668e04882f033400541df83be105a1b3c1df1c0107460e883668677074421540fb81f60d9a044c3c90111004e009833a83931f9c0e4449f8c0a1cb217ac2f516f9123e2e58b8689071dc45c343b38f222e1a1d7c0d7075d06de3e98b8681a715a41d940a781a6029a088c1b7015e0444368444f8442132221bc0d50c3110760ad87ba821b2374270404f821a013a1f1ca4d07c50f0e22c83c2830f1b540c343c38fe6061a1d1c41d1b46060c06683a3078638d40ee43a3874638d40ee43c3883a368c0c180cd0016116470183c31bed10765be87410caa21bc429815887ef03ec21543cd9c160a5437043a39c16002c14a845a842703340058e0508b1084635f821104261b6a1c4c2ad0aed0c8e52687e0863f15fc5c2431b80ca0fca174c74b05d10bd63a5835a85d321bc3df42df87ee2dfa053c3cd014d09e6392827885bb1fc45c042db95d21bea161c519027509ce45288a103c109563378786849b12cc12a423d96f20bd428786f8845317a443784fc821f1744087417782ee280435641318e1a04c43624095851e110404a42178e9e0e42044c1af011107f636286a30b3a10720e4c74b0c65067e58e8702830b29343c8417f85760b7a0a4c09705b504d60ad804a81db03e4076822a82533d044ed8f4281e73b6c5c0846308d21a941dc40f1843e113a042c0851b46214c5be40ef896a0abc054c3a3074102665c084b3033d02160428b850afe2e1a046c129008203d2042c09907b202140bf80fb1a4e074468980cb0cfe12dc5be886f170a095424185b712f625f426d804b0d261a3434b867f05d22dfc622897d12de25ec24780ef10a62de442684b707b2032c34d82bf044e1fec57f825f0f2a02a43ed872d028e0d0c2be88a1015a2e040778b79063603c45c084d70a02140c188831f005219b4046850a81e31c140788b7901e6128410b8139062210d204cc08502fe2e1404c8b7901f6349c0e88d1301961a6c34984b704aa04862a98b1d03f902664298b7c810b2934042408b91c6132a042c17f03a2344c34b867f0d361a4c07d8d27170a0c8c14e86f716f204d4042808b01322df433988e317021fe412f84f7093e02bc260849081332dfc16181e0811705fc0e88d130d261a6c5c280fb1a4e19fc34b8323053a1bdc09a808516f22df40c1808b0ce6238c5c087f904be01740a48185093e0bdc09c863102c613043348381065e10da045cb7916fa032c5bf81e106da1f3424588a50116026458e408b857e0b7416f8228810b2de40e88d1301f6) (ReplayFast.packedGroup 6 0x384c693856103be1064766833b0a1613f426083030b7a10ac1d08429077213dc79682770c360ed47918f9b1e6a17fc2124025862e148c2b384b30af615f45fa817b037a1af42598bf509a621bc2bd857d0caa2e1c5bf810d0d922de40ce83170a46159c25981f70b9e19040b68443015e14240c986d103860be4012814f0d6d1b2650a8b1d1142071424e85790d7d1af60d580290726079c077423790de04342f88519046d145e6938d130ac2077c2e98ec30a2e2dfa2cdc16f0b351a762e886988a2f145c1da4699970e2ce45268b1d12de1d52326c1ef0c650c965bf8acf112a0c922dfcc4b03a90f2e1e585be86fb2c741be40a3814605340b44635862e00a2319c6270475145e345801d0a2e1c5a318c13f1c25186e3d9801d0f4117462bf8b8482e33cb413b81708b3705943cd4587883605422bbc295083110d671a80fc814712f4318841b097e028c220859b086915d614e8da28a631ee438787410e31069e2b08d271a2637fc01881a68757005c00f84c717a20e321a6c05b011102666fb8e0b052a0eac2e9405f970214c402f834d01310ad668981d1053a368a149c2930c850a2e14582b48a8b2ce431a87dd0ffa0e2651a89810eb50a8e79a862d0d5d07ce0a881f31e2e09dc0f741f5819a0e820e3c3850d320e22096c2bf10a6071a087c1f903ea152a041c5d116fa214c50380830546043c096450196fa1fd44348587084e012c3a5824281fb344c07e44e18b0a0ed21d4c3d912de1922073cdf70da61b1431980e7075106d62ec849081fb37dc34586330c5a03f40da44958a961384319862d01fa190a235cdb70a010ed66898d2707691096237806908c212520dac56103690ea62198332864f37dc28f8611052615d2187c72109ee0dec2a241f59bee18cc31680e701fa10cc2bb413182622e1c2bf8b8483030a5471a864282632df418f81310afe2e12098c13117022df45bf886f0af21b2a098c5ad055607d45c08b7d05d23cb476c8df71a2610146ff833b019a0dd427e82951c16384c2b08d2708d6106437f83a103da16a43268e350ba604c41d4844b1d9e0c0c14e8da310de3f1c6db86cb0ffa15e42128ec5064e3d5c791870103023cd41028f1704ee01a411d85371f363e7a0fac1f50afe2e120facb7d0d7a2e0418785ad03e90c3e2bc8b7e83eb07d45bc829c83eb1af45be87fb0ffa2e040fa8f57084907d65c286bd0dce159c113861b061e3c5c0fa8da3053907d676c8df71a2610146ff833b019a0dd427e8b8116fa382c14a86bd0d921bfc2bc8ec51d9a38d46db835703ea0c0c1d081ed0b5219341378f2d0db608141558fc70d3a08ec29b8f9b1f3d0c3e05684b7014e0c54187838909ae10da373c6e71b460a72373cb8116fa38d435e85ad1a2637dc70582950d9215e47628ecd1db210146ff833b019a0dd427e86ff074207b42d4864d04de0aac7d58fc71b6e0d5c0fa83030db60814249820702aa08041988fbf1f3619e234ecdf71e423cd403483bb1e823d0c28f842113ca1a7236dcb8116fa1af43fd87fd0b7a3d5c21246c9880a37fc7098e350c8514065bc8da1078a140211bc4db046d1af65c2857f0d791afe58e834f05721b240dd46bd96fa1afc36546a1821a285445085190d790cbe6fb850d082e3d047a1851f1e6a279419786a11e411b2e15c85db069e1b264be84da8d7f2df4437449989323c82350c33302610a962b380ad096e186c3d88641054a0f922ecc5690ac60c022bcc7fb0ffa14643ed42c38fb63b1211bcae9046e0b0a212c9750af106062118421077611642de8205084a1a847a08f430a3e18444f285d90b0a060235ec1c502751aee796826f084211841dd84959f3e1252193cec51db22e046db83268d732dfc4508acf0e751ab651c88db0ef11a762ec869c8c7329342c34289821a0a243fd86388d473e6c2f044258a1a16f41028421084a3cd403486a0876b15840da41f59db23b147668ee3052a382c5c08df702620ed40fa83328d433e8429b82ab04750c2614a8e0b1bee344c2e983088d3b0cbc199868a864f06d428b8326892b14dc11dc49504750ce676c8b81067206d220fc0690776147c20f84208bcf179c384440586761012194cfbf1f3e3eb423c83288cff3c5c30545e19e5a09dc2f04043873a010a24cc1310931178623685e08b073b0c7968b8109323b341d484f70606112c2c1454184020552264c54103a10eae2b083aa875313241d480aa8c9b1c8427b83a986c20ea22f0c4610bc1160e0f285828477081c11d45418a8218f2314cf350c621aba018c0fb0a8200c22f0c50d0b05116e7cf845a8b533b645c084690e3a0ee22c1c4930b7a081c33c823b82aa3efc198820082a308ec7a6815083df3d2c0f744958bc2125229bc5e11f6511e62d4849488b716a47d944599e763d42225cf3908f1105e79c8f50875f105c22d429f853e116a1d0c41708b1002e0058458840f3fc410341539fe2054a100cff104010cf633f8b7c84670cf42c1401584662e1a009c015002502a605483a086cf19345be42c78042112a041c08316f9072643781c8844718a45c0408f8446023a15cc0c1075d07e629b8672827f07441b3400783f20ae4163813f000d00c601886c88d2709d4237449996fe3b0c24c45b592ea16d20c9c8b112a2064a2aec55d0fd61d1a33fc4db06b5182e7618b7f1702)))) (q (q (q (ReplayFast.packedGroup 6 0x1c84225416d84ea112a0abc72108d904fe1fa846c82570fd42374129827e0d8a092c1fd099503f63628f2281cf064419c40138022004a06cc1ed0b51035e6e58dcd0d3e0c32006c4d7014e0032018c0310809034e32483d7097a02b40e340c7862e12cc32840c385b204f2054cecd0c31022679682770a1900960128089170d028e6898d270ac2077a012cb7d149a009411382250d7e21ba044c57f1709017e02f85c880cf2e1c2df83de804b2e145be80250ba2019c3318b870fd6191a041c639170d019e0128b7d0ba2019c5c38663149a1402033cb7d10de00945bf808b1a260cec6fb81f5019a028c04185d1170e00d45038ec31c160f3414a84291c6a0a2414e86d517023b6c6d183b90ca612f41a581d11bfe384c3218ecd061e3b8c0338b7f16fa00942e88b870106028c1448b81011629342a283c101520f0416380ad170e2934053829d10de198c06b87fd1316022420a84df090212c42cc849105ce018c21f843b086e04e42ca82eb0afa0a2c16840a98ff226242c4818f0a7e0ff2033cf17058a25d458e862b0c4a0df424e87f90eaa03642c4856907121d6c0c7812b04de1b1c51d86c305ba117c0b685ff083636dc7d586c506ae2a4454683331f8e1eb4345812900cd028e2e88b7d004a028c5bf8b870cc6022c0638b870186035c05440c7893a1402055c5670a460c5c01486b48153293412c40a396fe17445be802501162e1c05187eb163e07241218726814700945bf85d116fa028c23d8f2d1c1615846938b87140e3b0c689833b1bee0a5406681f5034e1b8470984fd08520ee405580d901ae23844c4858914aa0c94356875b031e368c5c08edb0302194c766830f04de0aac29a8fc701a62df45bf80251f8e02ac47085d1170e262452a85350556028c689833b1bee033470582950dc2069c27e83251b46384c0c08ec301b21ab45c081f508520ee476d8653061e09bc76680d70eb609b42c4818f112a11ec796886f0116158469386630af609dc1e0861b0cda11040638fab015236dc3f68435076e3c8c1818f3502e208143198b1d02ee07bc20d8e350ec1034e78b85f90642117c5498fab01a615ec05440d39b6e1fb41db83031e423cd471a80fd00ce1c0428f82050b0e18ca033cf231e5a0e2c2868066815309b45c0857d0596197405481e703c612d2063cb810ace148c26981f1005202bc35b84870da102ae5bf85d116fa00945c3808b04be06da051c08b170e260451a863f11c2097c241408396fe17445c38b7d004a198c5bc80c710a62b3c29887410105022606180bd0eb9019e38084210846081432640258ba22df40128b870fea293459d877e80b30ae42084035962e2b2c0ab402f9f8e3e6c0c9402596fa15747618d1306760a746d181d108560e8428584291c161a742e88df7052a37fc27e8e130772009471a864304761a74689829d1b46074419d850b1bee37fc27e82951c16384c5bc80251c6a190c7618ecd098210ac1d08429077213dc1378f2d1eae2df42e88b8716fe05b47d582ab00ce15ec2be8b7d0ba22e1c5bf8025149a0d2c05684b70a560b3403084dd005e009416684dd006a15ec2be8b7d0ba22e1c5bf829d16f21a740b68a4d05563eac1a58ec3052a382c6898da303a237dc6ff8e131c6a190c766833b0a1613f4260842b074210a41dc84f7096e3d5c7e38089014e0b3426e80350a5606745c38b7f02da293405684b7021a2ba432c843700b205d409c80010922097c2b4877e81133b6c1588ee30152034c05186c501561a8a017ca15163a22840e281bd05620d2405480d3050e1dfc15981750ff625ec092813b005e051c04440679b6e0d5c0338d131b6e0d5c1558fab03a20cec2858df71bfe13f414a8e0b1c2638d43218ec31d9a130421583a108520ee427b8f5716fa17445bf8fc7037a3b6c77180e701563e6c2f040679e2e285458e88a11f8e06f476d8ee301ce019a11dc13109e63d5c7d58ec31d9a13041558fc71f36160a0bdc56f0e89019e1818f210b7a3cd4102863302f6019a0decb870af21b2c437417b80d23d0428f8327087a16e2075c33306121614075809482db1924156831707b20e140d78437163a228415240259d86344c19d829d1b46074421583a10a1610a46fb8dff09fa0ee47058e13052a1a747ab85d116fe349c2b081df08323b3426084f704de38d42e983b7060616f410281bd1d860a547058d13053a368c0e88df71bfe384c693856103be1064766869d0676142c27e84c116fe38d42e983b7060610ac1d08429077213dc1378f570b7a08142e8823b1d860a547058d13053a368c0e88df71bfe384c693856103be1064766869d0676142c27e84c116fe38d42e983b7060610ac1d08429077213dc7ab85bd16fa3cb42e880251b6e05ec76d85171e463cd416f85d116fa0a7434e8ec3052a382c6898da303a237dc6ff8e131a4e15840ef84191d9a0cec28584fd098238d42e9827116fe0edc0128db702d90b7e78b82ab1f8e3e6c35d423b9f560aac2498fc7040e055410083311f7e3e6c33c41bd85be019c7e38f9b03273e7c29b82ab047505ee2e88b7d053a1a7476182951c16344c6d181d11bee37fc7098d270ac2077c20c8ecd0676142c27e84c11c6a174c1388b7f076e00946db8b8702da285458e88a1038a08da0b6cfc7062e12cc7ab82951c16344c0e88df71bfe) (ReplayFast.packedGroup 6 0x31e1558493061e3e6c12c4023812a2e045c28025062a06ac1568023018d04461878327170d0036248828502d6029c5c2800d00490256187809516fa0cc204ac09516fa0c3c5c387f5167629343bf8b84812b025414e410b9db21bfc1444095970a00940888131061e2e1c085835f096e0b341e08a4d16f20b6404a82c70a5601842ef859f163a1f841138ae9047102560128d1306762df4085855d1bee03341e681f51c6a1b540f682951c16368c0e885070c86118c0888ed90dfe0b045c282d9026215ec1af8fab061e2e1c05682cd078209dc2be8a4d05563d5c7968b1d02de08d42cc83fd0bb2157c4be897b0ff602547cd8461092606040aa8201032619e42de850d0b9614a41614131853a2e1408581310a56044416384b3004a0cfc5bc819d02f63eac18b831508720ab4063829b0e6505ee5be830f170e19540bd87fb05e905ee0128d1306762df4085855d1bee03341e681f51c6a1b540f682951c160c3c5c382b50a0e190c231811116f214846d1865b06660644160813106f609dc52682ab1eae3cb458e8f9b08c2124c0c081550402064c33c85bd0a1a172c2098ec50a3204340bd41c78b3604f20d2c069061904c614e811116fa042c5bc8025170a0b641e0833f02623eac2b3878b09ce13642cd82350f4210c4136825a82633b647ab81111c6a0a547058b7d021615746fb830f056a141c3218d13067603341e686d50dfe2de42908da30cb60ccc0f180890b7a00940fa81ed08c60b0410282ab092606040aa820103263e6c33c411196fa0c3c5c381110ff61b2c4374111821604441af8fab16fa157415582cd061e2e1c58e80ad02de2e14012829d05b2195c7968f1702623b1471a8d13067637dc06683cd0daa0a547058da303a2141c321838b0a1a07d40f683b90ea63d5c2de820509263e6c33c815302aa064c10041119e2e38d414a8e0b16fa042c2ae8df7061e2e1c15a85070c860a745bc85210ac2349c6898da3034a0ccc43786cb0ff604c47628275067603341e686d503220f8c7968f3508b207d40f6846302da3d5c2de8205044e2e1401282d90caa0aac7cd81ef1f56159c017811100d1042e187810b16fa2e1c3fa8b3b170a071c52d877e838f2df45c387f50ada052e4be897b05b504c658e86a0809b0aa410886d7009a070a085ce351a26101419d81871b6e06f417e86d5052a382c11d825d065237dc283864308c604c41ea8fab170a00942bd857d058e12141e08445061e2e1c13b84b306f629341558f9b067e3d5c7968b1d02963b1425582c108c2124c0c081550402064c33c85bd0a1a172c20985d308d62e14012850f16fa0c3c5c38329015a2ba4437810b0d96089c3fe823703be086c14181c707fa25ec26d414b96fa0c3c5c38025015a2e1419f8519021a1d1412f856f0bb2052c248826684bb0a740128b85047604c45bc80d31f5636dc6898da306ae38d4202833b030e06f417e86d5052a382c12e8df70a0e190c231830f170e2c7478b8b7d05563e6c7ab8f2d03de3b1450a88a1038a08da0f7c38b02da1184249818102aa08040c981ef0cf10976187805996fa098c02c423b826200947cd8e351a2610146db81bd05fa1b5414a833b030e382c7ab830f170e349c2b0829d1b4618c4321846304760c9c1848191058211845c280250afa0b1c1878b87053a2de42bd848507822df4287886f06f60aac19f8f570d961ff411b8ec503be104c2e580890b7a11e40c081550402064c33c8fab062e159c299825d07de1dd211dce351a2636dc0de82fd0daa0a542b08e0b1a4e0a746d186310c860094098837b1eae3c5c11d8b8516fa21bc32a884d052d08ee6fb83090322152c7cd8f2d1c6a344c202833b030e36dc0de82fd0daa0a542b08e0b1a4e0c3c5c3829d1b4618c4321846302da11845be886f05561b2c3fe82371d8a09d479a8459047611e40c081550402064c138845a826304c4194405996fa2e1c3f58058825f3eac17c409582d20c74097809486632e1c5268975163a12bc3f285b4864b3eac192432b8926096633c818104b10ca61878b87064d09660aa81930401081e78b82591e6a081a193cb7d0fd61d1a192c6271f360aac194430f8afe2e1214dc03f0fa9015e5c08057053503c6308842101e2039a0f5c6af03d61ac2186c45b03250c1610184c50a3e1844210858501cd0c0e2de82f98cf2064a175c50d082e0c9c195400b8366002a16fc4a1001506f60de84a082231844359838d055e179436b811109d50a6614c84ba85833cb413b828906f6055a13ec50d06dd08e626e865882df05bc11c827d044e0c8a103cf17040d071e1ea886f02161074173865882a311dc0e3815084773cb4101823b0989071e3d9801d060a071c160845e85a33cb403483bb05970c9c3ab42b9889a0aba0f7c5bd0a1a105c19381ee854b1e8c311428b9c160a541d742899db22e0409f81570e3a14a20f1ced917021ac40f142758826185a138c069077608ee28f861109c21082103c23b01c6081a137c5fb13c2117a12cced9093108ee78b80690e2a081e76c841f170107fe0ff87aa83fb1b5c37241f18a7a26720f7c4130c2e3cd20f1c5cb0e3a0492095c2770255077e15783b10d11072601885f2838f227c4ef83e4837b0cec2648404834f0f1c1fb855282a73efc0a941939f7e1cc20c8cecf098106067e3820682ef)) (q (ReplayFast.packedGroup 6 0x24e5be855c80bf1d3408340398a523cb402f403788a610bc01c803701e9023e1ec89750bb901be0b5828480c32a1453b405f809a038402dcf2d1e2e143420b82a30d65015e1178382809b3c5c1c585291e2e143420b8629055101163788298805f024c22b802e806328e4383402f82820312011c6a709721162006cb7d063e02545c08025170a008c25e8337001a00c401782cd0ab60b740c7852b072e1ca45be885309021d04113836700de1ea41524031812a00945c08023001a12f45c2833705ba0c445bc852b0e520e5c03082cd009a177a017c023015a00341668095170200945c284bd066e0ac41cd839905ba0c44018844504ce15f42bd80d502ea0a4417b8286801b2df418f829d004600c41878b87004a2e1404a8b81066e2de4287802f07821214053857b001a015c1ce80450a4e16ac26b81c3080625d41fe85a6801b00c404a8b81058e00bc5bc8023061e2e1c05682af12ea06dc1fe8227001a1ada017cdb71a26368c1ab8b791e5a00c413b80951db600945c0837b1c6a06f42028023065237dc1e1846906ea1b547058507052a190c37f815705560c3c1ea8fab1eae11141638f9b08c2124c0c0802f0b7a14342e580eb0d6100c65be831f170a009404a8b8100620a745bc8023097a01842958349066e0e5c39482cd0bbe013605682cd00b60bdc3d38175069900c61878b87149a00c422e804c80b33c5c175404d80622df4331804d10a61d04342404d9e5a025476d802517020dec6898405067638d40c384691e2e36dc0de82fd0daa0c3c5c380310dee0a547058df70a0e190c0fc816d1f362de46d18357065e079458e8a4d12ea2df43aa8b2d166a15a43bd87fd0ff6198c01180ad14020aac5c280d31f56124c0c0802f009a22840cf80350c9e0a844fa813308ce09ac432815909b61154239404d9e2e3b6c76285290d5e3cd410182cb098900c61878b87149a00c41e78b7c80630a7414a80951db600945c0837b1a26101419d8e35030e11a46db81bd05fa1b547058f57061e0aac7cd8f1700463cb45c28b791b46034c1ab8fab00620c3c02c40319bee141c32181f9065e05b40f285bd092619e40a9802f804a008c5c280951702034c7d58f9b0cf20aac18781930a81008e14e830f170e008c5268b7d079d008e0178025012a2e041bd8edb0ac2349c689833b006210ac6d181290cb62de405185210baa2e1471a83c90dfe2df42ae80990d62172c044821303da03cc160804d012a3b6c6898da30cb6349c2b0803116f2028c2908b81170a38d41e4802504462df42ae80990d620c3c5c380230a560cdc394837b01fa0eb44ba81850642089c3fd87fd00de022c0f3875b0c06130a026c171040a0c3c15580231f3611e42a7818108fa0554047820100be04ba011c02f004a02545c0837b1db615846938d13067600c42158da30252196c5bc80a30a42175471a83c90dfe2df42ae80990d62172c044821303da03cc1608f570b7a081422280231f56031a017c30f170e00bc59d8b85149a2df43fa877e805f3e6c1878b87004a028c5bc8b7d012a2e042a78f2d1db63c5c2b08d271a260cec018842b1b4604a432d85210baa0a5470581c91c6a190c0fc837b0aba37dc19986b10d5e3cd420b86ff042607b407981770caa0aac5c2819d0a560cdc394850f03ca00bc4ba818507fa12cc11383ab06fe0e5c251813d059e053c0b282e50b3604b415e84d9009a3eac101832a805f0c3c01280a316f22df404a8b811e5a3b6c78b85611a4e344c19d80310856368c094865b0a42175414a8e0b039238d432181f906f615746fb83330d621abc79a84170caa2e140ce852b066e1ca42878f570afa15ec2de802f00d20b4432b86b3042228540b2812d0b99028e0518879061e2e1c5be87f50d95028e087809517020b1c01283c10222382c6d18df70146349c68985610c6215dc078833b006210ac0948213052a074c0f680f31db61bfc1608e3506120dec35885cb01120c3c5c38b7d149a36dc796897507660c841fe87fb0ffa167c2c280e701fa3cd40b882051f360aac6db85611a4e009404a8b8106f63b6c1878f2d1a2611e40c081550402064c33c845b1f5618040f98a93151e0e9c2618ec4821f344c79680951db600945c0837b1a4e15846d18db71c160a540888df70c622de405185771e2e196c19d8031085604a40e986ff021e05bc10981ed01e605dc1878b87163a03c44ba8a01149a0aac7cd81e516fa38d43bd87550ff61ff4184813109660ff435884790d5e060479a81550402064c33c845b1f5618045478a93074e130c762815082df143420b851f0c223cd42c281ea8263344c6d1865b012a3b6c70582950ac2349c19d8031085604a431881d302222de46fb80a30aee1bfc78b810f1b6e00945c0837b1e5a0c2419786b10d5e3cd418240f1812a3b6c14a85611a4e344c19d80310856368c0948e0b0c62074c0888b791bee028c2bb86ff042607b40798025170a2e0419b837b1eae12cc07886e9058238d418486b10b9602242de820500463eac06340f19f363cb404a8edb052a15846938d13067600c42158da30252382c31881d302222de46fb80a30aee1bfc10981ed01e600945c0837b0cb63c5c08781771eae0aac6db830f170a118471a8309065e1ac42de86af08f23cd40c0857d0af60554100819308b601a41dd80f11e81) (ReplayFast.packedGroup 6 0x4742064005805e067c2bf8b8700ce0aec3fe87fb00a201bc1f68b8110de19bc02d84b3004e007c002836d061627f41508b1d04e60b141be85f90bda113433683850d220c8424f8589151a07f4343802d01421b4438d81ad013e062a013c57f170e019c3f5819f005e016c03783ed1702089c437866f08f600dc4fe80270576005c0a68091051e19a4052803d02ce0bec139837d08a603140a186d1149a178c2544027827a2c7423d805100de0fb45c084b3033e0104001857f170e019c3fd87fd054200bc4fe82ef057609cc1be85f9149a0404050802708aa0c440a9802a804f00a40e7802702a603240164027837e009c01940a182ce1f5a031cb810a4618d201bcb870fd60bbc15d822716fe0784287848b008e229433d836b056e00f433480a505f6058c01b814702720ff42484037970e1fac113866902c60bbc25982bb0ffa097c24e8001070e135c09c80cf0ad214b41f28377006d016e0cf857f170e019c3f582bb0ffa1fec113806f07da2e04437866f146a1ce417f86cd16fe097c287848b008e000415b80910cd2050c087402f833e15fc5c380670fd60aec3fe87fb044e01bc1f68b8105ce00bc39c81e106da1f64031402f8afe2e1c033819f163a3e6c3f5857b0fea089c15d82e7029212240378d2707ee01441e3850b1b6e0b7c14a8e0b1bee141c0e981ed07da03cc3fe87fb1db62e0423d8f2d005e12cc1e08277015638d47d58643149a0aac15983fd0dfe031c03b86b706e205a4001808d06661ac4069805b03ca124c0c081550402064c33c817101fa1a2c761850f00860fc40738a81150629ec1d384c280c70fc4031408d8de20a746d140778b3e0a3c2b48448805f0b1c6e58dcd0f661a7c2c2821f0d6e0abc052802f0aca2e42033c57f170e05842bf8b8700ce01dc0dd8b1c80ef31345c3406f81ea15fc036c19f05de028426b82bb01962e1c23d89750f3a066c3fa87fb0ffa044c0368b87096e067c17780a112ea1cf43ce819b02261ff43fd82bb015a032c150849700de146452c858b17020e1c1e884550ad2058c21786150c82094c232864f011a0ae2037cb8712ea1e7412f808a80db2dfc287848b008e049c0368b7f008e143c0cd8b87018229641ac8387170215a41e882b7051a01ba036c25f028e04e41ae838300da01dc0ae85430509044e139819e8143067c5c3847b07a625d43ce80a10c5e025c0898273033d044e4cf862100fa16b41fe8614814325d4000819f0576032c23d87fb0ffa1e5412f85a109b6044c15d80ad096e032c244808d046a028409e82f1060e150c2eb4113822602342458b7f0115044e4ba819f096e044c4ba83d3033e0db418389fd054218241be85ed0a7a26cc3364113827a0284139845307c903d62bf8b1d170d0146028857f170d03a636e80f480a303840cf897500a20bec0cd80e902ca05fc2d1818e81d304c40cf897500a20bec0cd83fd075609cc52680e90282067c23b815112ea0ff402882fb00360db40af8255089a170c5c040e9827a0a7425182bb033a05f2028c15112ea05040988051033e0bbc23b8a4d04e62c740d4816702ca058c3258139033603a41b6830702be09542268671170103a63378b1d149a29c45538aab0f0625d41fe80e1057600f41d5800303f6010425f80e90266044c5c08765159a27dc00484ad099d06a60cf80e1057606ac5f081a9049506ae15387c3044e06da0cdc227044a1e720b0c86f084e1e5a0a8c141033e0aec526819d04e62c740b08151002e07ec14e817c82a3067c070814102a20aec04b81650f2a066c0db415182c225d41fe81ab0d6e05420d5c0e1033e0aec0f0818f0f9a0fc40b2803c82fb1e3c0994161833e0db4163815184aa2e02099c2bb033a0b94228413192ea15fc526815080a315fc0cf84a7170206ac09987cd02ca067c2538b8101a201440a382bb04aa0db409e817d02c2295412f81308357063c12a417d81c204f401e816107560bec1918269070d05060a0857f1176067c5c38483130205f43fd87fd04be130c27881e081870aec0ce8b7f018605940e040c396fe0db406141a98b46063a0a0cb8102821cfc34c414196fe06a45268981167228d42bf87dd02821d6a0bdc17b170d06a62bf8b86833f00342bf8698831f2dfc023836d01260aec287819d0396128c2a682250f9a2e1a02dc08900b5055e5bf8b8106c23b647618f2d0ca6055c0bb82770cfd061e38583410add01c6038818713ba17ea074c0e90ea1061e038826e830b2e1c09f8b1c82f72604247416f970e0e1c0dd822702c315a459d83aa82a7141424f4151970e2cec360413f827e2e1a0a0cb8713161ff41ef413f96761f8a099cb870fea2cec4ba806680d7058403584a4826312744c58066825f0afc203404581f636dc1e28044825b1bc42668da28253090401485b2824b04ec29786a882231a5c34d8260821f058c06780f4820f1a3413d405186aa06a402840f18e8203c2053c04916f20aec053860c81e31d3c38d40eb96f2143c02381be80e3275c4ec845e80733b0c76c8f2d1e2e182c0b68461092606040aa8201032619e42de82930071015e5bc82bb16fe011c28787a500e2015c0e140e78c0e168c1df40e18aba2df2069c6b101a503560fc859d0a95034e2e586a50249031e0ab8547027d029e5ec81be8147179c2b94099811200e204ac3fb009d))) (q (q (ReplayFast.packedGroup 6 0x22e0728554807f0394045403b81ca184a012c03b007e009208cc7730ed6183a082c3c7080a349c1e88d1280bf1f3c3de8b79057603aa022cda11b6e37dc02286f10716017c01140ff9e5a3c5c359875281f312540b6404b9db22e045bf8ec306c214a402540f796f21eac0ff819d07e503b653b8a71026e144c08d81b115b901ae5bc84a300d503a62ba80fa81cb15fc5c24045808a2de2071c74110de1cda038c63d00e20f92054c0b50151037e349851b02ed035e253838081a73cb432b850c8193170404340c1819e11fc0748644817f05b428d8692817b143402dcf9b0b7a07947d58f9b0556016a05cc5f110de08aa016cf2d1db219cc04c816d0059012e2e5804a81072de43a08082816b382c0dc409f96f20aec0b185a480f72ab40e3406f9b46060a034c2bb03f61b62016c4610059016e249805a805b124c016405b85f2016a01ecb7905760674023850f063500b6181805a801b2ba42f580c1017a02fc0068b85000a2de43a18069000a2de43a1832d048a2df44158154801b00342bf8b84801b00b407280e301be0aa414a814d15d200345c28b7d031a01bc1778f2d053a2dfc76283a31c6a024c6fb8db703660f3436a83b9067e122c7ab8147018202f45bc8da300ae027c2e281e109ae3e6c036843305e60aac6938f17007a1bc41c587530666143423082750b7a11e479a81a500b50036006807b117616ec31b409f96f2068402b4031812e00c45c3405b82a6016c0c040958f0a0032035c13316f101a624d8124805f2df40178b86809f158c1918b8680570d44015404d864e2e1a025c27d011100ce06981e2805b2e145be802d006601ec5bf8ae90bd6030405e80bf0cd60b6c437874d074e13a43ef822b15162a0c54880ff028a012c28780690631012e19f848b00f601242b48b7f0bd6051c1b4839f06d622941368a3f041a256c205837913be19b40d7840f044201ac15f876d0b4900b607c80f716fa21bc0168227009500b6019807b01f22df457485f710de1f7c07680f7081e0afc1d3872b0ad2131c02680330ad22ba42fb80bf017a126c03d857f04622df41d3872b098e2dfc07b80f910de103c15f82ef0192122c1a185eb028e24c426a84910272170404a804f005a19845bc838500ad013604f80330afe170405f80bd093601ec5bf80f701f22df4437840f057e03242458343028e025433a81af00da013204fcb7f005a05141c78b79000603ac1b686ee812b19d410781670b4901ee0068b850afe08c2019cb7d170a15fc01940698ed22de2019c11f00ce2e142f5874d10de08ac3358b7f0b8202443aa83d9020a027c207804d0ede00cc5c3404d90de19ac3a6806f00ce2dfc05f80c1017a2e1420782bf1eae0cfc24582db05de17ac5748119074e051c5bc80470a1e07841b6827306d6025413687c90dbe15f42bd81df044e2de42e082c90e56024c25a815f16f23e6c7628db7012637dc00581b3079a10a476c84691e5a38d436a8653052a382c69383c70a0e190c29485cb02ee11842e083f11e2e013435785bd1e6a01a46db8d271b461bc45bc8093052a38d46fb8e0b078e141c32180911d8a2dfc05a80b901ae15541998557040e07a419282d5151201ec0ae8a7080d33d04336806900fa1f2c192415f84a21e2400180a082bb059c075409595d2025208fcb7f017e030405e8b85067e019c245806f00122ba41d3872b0bd61d34437822b05b619ac04984b30b8202443aa83d9011e04142be858d0dbe1d7c2bd8227053a047c5bc80470a1e19ec1b6827306d603bc3c4839b06f219b4375807b01d6059c3258a71026e06520aac76d0f5d01166d0804482a7055402d8200807b00f45c34151830e2e1a050c0a1170d009e0138b86829f2cec5c3408f811e2e1a0a5c14b170d050e11b8b8682830ea45c34131838a2e1a096c279170d048e58e8b86824309945c3411d963a2e1a004c009170d04563418b8682271e545c3410f8f062e1a084c22d170d04163b18b86820314645c340fd8b2e2e1a07ac56f170d039e2a48b86819331345c340c792fa2e1a062cb35170d030e3fe8b86815725ec5c3409f92ea2e1a048ca4d170d022e3fd8b86810f2e1c3fe897d0f39020e5be886f0e6d01be02d869880db06bc33040678d32003202fc6af04ea14a419985fd1db5016e2bf8b8480a7021c09c404f90de013a028c74106b500f60d38e3516fa190c14c8507025a382a01bc0c316f100ce58e86750f8a09fa013cacf048d007e12f8b86800b2df42bf801f0bb600cc013819f16fe122c33d809306da15fc00f8b8701060abc52682bb008e143c00280af08f6089c3c482fb02f60e1c2b482ef09220a0426b83650d6e00da019c57f170e007c00280af0bb60acc34c85690116097c22a847280630aec0b2879509620922013c027000a00c4437866f02122e04347819f0d1a101a018c051004e21bc3378b81006228e4019805f0afe2e1c01e803300a22e042f8886f0fde046201ec03d11ca1fe201ecb810be228e41fc840902460412019cb8115d100be3fd82f48057068c0294027804e15fc5c340278afe2c74036401f92ea15fc5c340058afe2e1c03780670ff600144f682ff048500160cf857f170e019c3f582bb000a1e54317802f02ca089c14682a705f615c40a787fd00de21bc3378273024227ac4f382ff08021b3412f849d022a) (ReplayFast.packedGroup 6 0x106097806709663cb40188f17170a2df432b813d0ea60c2c02d866d01a61b3c04d80408043019c110800700420a340b581970b1e12d405b808b0ab2155c16b81e909ea02ec16a4045825e019c2598f2d00623c5c5c28b7d0cae04f43a9830b00b619b4069809b016201061c58ec306e6020a01ec12f00ce00dc7d58b85055612cc796802702ce38d46fb80071b6e06cc0658d27034e0dd436a83c316fa21bc2c6815b01a200c40998f171f36033c0d78001062215f4336857b027e00bc0648e0b016a136c09d84630ebe17a4115876716f2368c37881931d861c6c0758503043e086410a856b068d00de0338b850966009c068834b16fa001c43784d3006e06bc03380d1170a13440038b7d10de009c259834b09a600dc28a8567062e059c09980550192020409e82af02e613bc556807900ce13445be886f0b1a056c06880cf0a2a0004452833d0b2629dc113851104a6036c0df403782ce0ab40bc8b790e9e1d7c3b3822a804f019c0998b85006e019c0978e351bee001c6db81b30196349c0d383750daa0f0c018813316fa04fc05a8463031e12cc78b8b85069621bc01e83c50e82009c3af8b7f1d8a1df43b787c506f6011411580ff09a6016a01ec067170a14440c784b302660d2c5be800710de2de41398a71007a3eac2a8852309a2134c54482170f5500f6033812f0196349c0038db71b461bc471a8df70366069c1ba86d5078600c40998b7d027e02d42318e0b02b600bc7968f17170a3e6c01e874d01ea05f400080cf013e3b0c1558192807b04bc03380cb1a4e001c6db8da30de238d46fb81b3034e0dd436a83c308c6056c5be802f1e5a00c478b8b8510de3e6c09a80c30556064c7628ec3121a23dc04f849f0002033a01bca6f04e60a745bc4031831e0014033803101222e145be800710de0b1c12683c102b6033c01b800500ce2df43a08b79170a093401880cf01a20b1c437816305ee16340268676806f13fc09a841d044e025c15785f5049e0b4c0b182fb027a2de40a68077132e1f142d8403180ce00140488b8516fa21bc026818f0966093418887a102b600bc018800500ce2df44378b85049a163404b8113010500c636f803116fa1d3407a4007800e2de414e4007970a019c1398133053a067415d8091006e144437180670122063c003827302660d2c28884fb14ee014403d403780ce00dc033857b0afa129c2598007053a0394099819d0a560d2c1ec81af0336058c2278175007a019c0fd8041033a0aec22784fb06b900f627d806b07d60c2c0eb81d901de0e5201bc57b16fa03240c7857d09660a740038037033a14ac1a582bb05c601ac185866d00ca04a41f583f30202059c02484db021214e4355400780ce04bc05280e10966129c0038b7d031e025479680910afa147c14e80e51b46060c14582951bee033470586e11c6a1b540f681331e2e03240b4816f0cd20eac1ec80ab02c6157c26d857b01ae045418880850cda02d42238463007a1d4c761838b01790146033830b0966129c22781af01ae19b404d863a800f2e140488007031d010e033803f0186181400f84db04521a3408a400780ce0674295834b000e2dfc070809705762df41638043044e014408984b300020c4400f87a1021a00a2028c0d702c6113c33b84fb0b5d010e16380430fc2048a021c00500ce09340658b7d02b612cc295834b0086058c0b280d70d6e0c442488029015e21bc08383da8087001403383c10b3e03845be824d02b612cc1a584a7057609240218067033a2df40288068808719dc17b83110cda0f9c176886f09f6138c035400780ce129c15d8335008e001c11382f705e604745c2819d0a1e0604021817b024a15a40fb86650d6d001e03380e1012e05fc0298b8500ce038415d81490af608241cc839b000e15f45c8405380ce011c25382bb053a2e140ce823306e6027c16c823d0416014a003c00700cd0616042840e82d3089c0da82f682bb1d2c01f834e8297197c07a814a824f019c5bf848b01962de438d82bb0b8a011c0b281270279052e03381330cfa1a042c8401596fa0514063832d002904be7ab800480c3018402d40998132016a00dcb7d02ba061200bc067002e006c03540e596fa05140a7818b02a501ce0a2814f02d20ba40a5403180ce04bc04b84b1006201cc5bc822709c500160028b79053900160028b8481930394064408781ca021a033c0e500cd0406072810082a303940a8403181ca00c20b7c0e502dd04fe072813e81430394050402781ca009a017c0e5005d06160728184829f03940a7408f81ca023a01cc0e500710136072804c829703940a5419381ca07ba01ac0e5006a2e1a0a1c0e50285063e0728698828303940a0418d81ca0d1200ac0e50029062e0728a4d170d04c60728130825b0394096412381ca048a090c0e502410476072811c830f039429d418181ca29345c3400981ca002208ac0e50229044e072811282fb03943a2417b81ca1ed20bbc0e50ea9043e072810e82130394084417181ca1c8a07ec0e501f903d607280f481cf0394073416981ca0e920b0c0e50ad9057e07285da82bb03943c9415581ca0aca0a9c0e50601007e072801e818f039406340c581ca03120a2c0e5047d030e07280c2826f03942dd40ab81ca02aa048c0e5012104ce07285c0824b03941f0411f81ca0e1a08dc0e503a9)) (q (ReplayFast.packedGroup 6 0x2d429c8605027607e40cc80bf0552143402d401b9d8a006c003806704e617c4048813315d20074055811f01fa2a0c08c87b6803b039c3bb877d0c1d006e07b8f9b0e4a00b405a80850296056200cc73716f100565be800700ce0f640be81470682027c0d7401396fa21ba008cb7d00221d04437873680230014033800716fa122c1e085b710de17c404b833f16f2027c15d8655008e00bc060800105e613b409180870fb5003e003800f03050036005800c801f1ae46d1400d879a0a7403780cc801737dc049400980063b62003cb81000701340978067000e36dc00584a100122df44378e35170a1ecc00c80031f3637dc1ba83c30daa003c06880cb0b1a349c14e8b791b461bc414c846300223c5c09982730026019c099800f01960a745bc800902b600bc5be886f01a22e141a58523055a033c2388313005217c40068067001e032c14e8b79170a0d2c29182ad019e00040048471062600a42f88b7d10de28fc30e80430269003604a80af09aa1b44498893d002a019c0008b79001a0024003886f170a030c00f84db09d20e9c3d7821d014e02445448694802b1a341ed40139f560aac0c780151e5a382c19984b30326064476180d5073a027c2878373017e033c0d7807d00b615f4336850d0af63d0c0e689e501410046033829d16f20034004800f02b600bc5be886f170a0d2c25980110a460ab42688063019e000400983cb114a1f6c06184e507b61e34088401196fa03240338e350016001c6db84a11bee0dd436a83c300121ecc00780cb1a4e0a746d186f10532118c5bc800d0022019c00780cb1a4e001c6db829d1b461bc40048b7d1bee38d43d98333028a0cb400d40118322004476d810116fa003c0ad802f053a2de43ed800c802304bc01986b10256016c0c78088801f00140338b85049a0a740488067170a2de4139813316fa04fc0078137023e26dc1f2400f9c6a002c0038db7094237dc1ba86d5078602d42318b8500122de4015800d1e2e2df4259800f16fa1952007c02f001e349c0568095019200440338005170a0d2c245809f00d90046761803d02863b6a007c067025e3cb471a800b000e36dc2508df706ea1b541e180b508c6382c5c28b7904e60024015800d1e2e04cc5be862d0f660234199819101aa037c50a8131001e12cc0068b85069600240318317055a1f6c0008650801f016c0a18edb00b100360338b8500122dfc245867a80172df400487b3000e36dc071806f0c790026004809116fa00ec1968263030d00260338b851c6a37dc1778009001e004400a8021016a019c5be8b85006204cc020818f0012051c048800705d203d40068e351b6e37dc0d98015079a1b540058f170716034c011801d04ea0ccc041808d00ba349a010cb7d000e038c0828b78801b3b14080817c8013019c0068b7d01c600245bc400d8016063c0208021000e36dc6fb81b3006204cc78b8b851c6a024400a83cd0daa00340bb8569004e0f4c0d782f7016a00d41c58ec3053a027a01acf2d01a61434146816b07fe3d02013c067000a001c5be871116fe03240a1400d800e2df417480f5021a0032005c12f00ce063c17784b3000e2df402085f102662e14437800b00ce0bbc02080071b6e37dc0d98b8516fa38d40a3800f00220114024805d020a349c1ba83c30daa009c03980b4801700d4033818f1e5a001c5be80410be236dc6fb800b036600c478b8b8510de38d40248051079a1b540f68009016a118c07f875302da195c1c581651d86017c078822a806b016c02283170ace17243a6866b012200dc574800d02ee1eac14e83bd07b21cac27780b300ea01e4053400980ce00c45c2827300820d2c5be886f01d2038c6938da30caa05740c181850dfa1d34004812701ea00d2028c00700e5009e0c78f2d004237dc0188f1716fa38d40038db708c603fc0b6851d071603547618191011a009c199404996f20a72022c12f02662e14003805b012200dc17480f502ed010600280671db600840038db71bee002c0d9803102663c5c5c2834b16fa21bc71a8015079a1b540f680f300820f6409b80ab018e136c259871101ce199c5bf8ec3091a2284042803d0a460c5c26981410ace0e4c3368055085a02c409e80af012200dc115877f0e5e089c4178b7902fe1b44317810303e101060038db71bee002c71a81b3002a0f3436a81ed01e63b6c0998b8516fa02440c78177018a00dc0208067000a04bc1778f2d1c6a001c6db8df703660f3436a8e0b004200c478b8b85057609cc02287110a1e011c2be857b07a601240338b7d000e038c04f8104809302d428381f90dfe03e402d80d30a1a059410883850395011678b8e3516fa2dfc761803d01c601bc01a404196f20a7201ec12f000e36dc6fb81b3079a1b543298f2d1c1602d428381f901f2026201ac133000e36dc01a8070806f019c17784b3012204cc1a5800710de148c5428a8f152a134c3d582570dfa2de41398a7114ee14440c483e9004a172200acb7d028a00540b0402780ce05140a781330916023c08d40218122063c23a8067000e2df4437858d004e059c01e82210a9a00dc71a8df71b6e06cc0658d27034e0dd436a83c3006204cc5c2857d0af604fc05a8463008a00840338e351bee001c6db81b30196349c0d383750daa0f0c05a846316fa21bc2c681670442153402080dd05a5) (q (ReplayFast.packedGroup 5 0x14e42e38b7d093d000e005829500ce000c0978b7d031e0bbc155800f1c160a7c71a800d0daa03640028f9b0012001c5be815f02a100265bc8011008e00940ab85c900b63eac00480850caa0f6a004c0090016000c0978ec30ca63cb470580b50a0e012c01c4011800a13ec14a8067026604bc004800b0006057c1ec800514a604940c7804f16f2067415d8da305de3cb40078e0b053e38d400686d501b2005c04e818905ca181c32b8a850022001c0998b7d00ce0014529812516f206740c4860715060324080814705c1004609c807f0c2a349c07d80b50dfe042c02d80d303f23c5c0258010801f2df40028a53029e05143bf4005800a2dfc0c78000800b00140c78000800b001c5be812f000600240058067000a004c5bc82bb1b460d847618e35001e03341d081dd08d200541ec81370036149400e851105ca005c0b8800d0daa194c0ab805b01a6182c2e58f170a52122400c401d8036004c450813300ce02445bc864b033a13e41f581da80372df403381330006001c0058009002600540488b79089e04dc1778353033a0aec1b08ec31c6a003c06683a103ba11a445083910f1a043c3c086e314ee003455686d50b36055c389800716fa04cc097800b001238d400686d50ca60244055813711420d8407a801f022e04941ee8061010a02a40694015800e2df4099812f000600240058067000a004c5bc844f033a368c1b08ec31c6a003c06683a103ba11a40c78091031a3cb40bb800d05de1b541a9865302ae005402d801b155a2aac2cd85810a1a182c2e58f170a5212241e080188037019c099801316f20674048844f05de0d4c4508a7114ee059c288878d07d6076a00cc0b50b6e187a00ac133012222842928a850f1a29da009c6b9000d00060338b7d0126001c09982ef0192024400a8b790576143c02382730002019c0038b7d002a2de4023850f057602440648ae900262a24542815302aa00fc05580f509b617bc43780f6800329c453b8167031203c4075879909ae000443780b90f7e039c30287d101da04ec48683bc802b2df4071401396fa019c0038ae905de122c06481330122004c00a86fd0e961d343a080f109b603d45bc8167179a22dc0808897023e143c0238a7107e6048402b8a83029a05bc05140158026006414a800700ce04bc001800b16fa17c4009801102e2382c14f800d1c6a1b5406c82ab15d23eac78b82bb0a1e011c00d8b7d000e03240808015025a1d6200ac2950016001c0048b7d00060014033812f091600440998091020200542db8d27008e143c15d85f1002605c4705829f001a38d436a80d901922ba478b8f2d1b4603dc07d871f0e4a) (ReplayFast.packedGroup 1 0x5c2800300022dfc0028b7d019100160038b7d028500060c780008007063c0018b7f0001000e5be80070202000c061803f003e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40004a00020000000008000a0000000080000100880000004a0000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40004a00020000000008000a0000000080000100880000004a0000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40004a00020000000008000a0000000080000100880000004a0000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 55, 58, 87, 91, 100, 123, 157, 159, 175, 213, 229, 231, 234, 250] 0x40004a00020000000008000a0000000080000100880000004a0000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j9.mp hpred)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
