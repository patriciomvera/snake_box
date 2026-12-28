import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x116a2b)) (.fork (leaf 0xe619c31843) (leaf 0x1428d4))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x121812)) (leaf 0x14227c48821))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x15222414809)) (.fork (leaf 0xee1cc33857) (leaf 0x2b7))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x103e00260)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1de3ac5786f)) (.fork (leaf 0xe21b435865) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xa611421803) (leaf 0xe7dc838e)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee3cc5b8b3)) (leaf 0x19e2bc4888f)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x11ee36270)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0xdc5b124a)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xbe15c27847)) (leaf 0x2022043f87d)) (.fork (.fork (leaf 0xe615429843) (leaf 0x134838)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1e61ec3b873) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xd212422809) (leaf 0xf75e725a)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xbd5732e4)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x13e84c)) (leaf 0x1c23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(conC h 10 (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(inc h 23 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 15 7 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 71 [72, 87, 103] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 31 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(inc h 12 5 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,(up h 64 [63, 62, 128] (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 20 3 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(prev h 3 6 (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e639c718c3)) (.fork (leaf 0x1ca1a432825) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xd45a1246)) (leaf 0x16e2bc53827))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xee19c1b827)) (leaf 0xfa1ec3585b)) (.fork (.fork (leaf 0xe214427849) (leaf 0x109e0c264)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xe21bc2782f) (leaf 0x14e86c))) (.fork (.fork (leaf 0xae12423843) (leaf 0x12b826)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xb4561234)) (leaf 0x3485909a12c25049812)) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x13b8c6)) (leaf 0x1e234466851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1d61bc3686b) (leaf 0x149862))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xe2dbe24e)) (leaf 0x17e2bc5588f))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023f44087d)) (leaf 0x19224444809)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x11562326a)) (leaf 0x1da3746688d)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x5b036)) (.fork (leaf 0xea1cc2a835) (leaf 0x15587a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xfedf625e)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0xc4d82302)) (leaf 0x17e27c4d81f)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x1386694d0)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 10 3 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,(up h 61 [62, 53, 45] (by decide))⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 25 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 1 2 (by decide))⟩,(low h 73 [74, 75, 77, 89, 105, 9] (by decide))⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 14 4 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 68 [72, 100, 4] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 28 7 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 22 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(prev h 5 7 (by decide))⟩,(up h 79 [77, 95, 15] (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(prev h 38 7 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d6394718c3)) (.fork (leaf 0x1ca1d432863) (leaf 0x144e82286))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x122894)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xbe15c0f817)) (leaf 0x1ee1dc33857)) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x106e06262)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ee3d4798e3)) (.fork (leaf 0xfa1b43282d) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xca13422843) (leaf 0x12a824)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ee3cc738e3)) (leaf 0x16224447889)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x12363f272)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xe21a433849) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xdf5b736c)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xea1cc2a853)) (leaf 0x12622c41803)) (.fork (.fork (leaf 0xea1742a853) (leaf 0x111e1c268)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x153876))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xfb5ef3dc)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xc157b2f4)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x13f84e)) (leaf 0x1be36c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,(up h 59 [51, 43, 123] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 24 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 72 [71, 68, 88] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 32 7 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 13 4 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,(up h 65 [69, 73, 1] (by decide))⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 27 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 21 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 4 7 (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ea394628a5)) (.fork (leaf 0xee1a433827) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xd85a9248)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x7e0ec1b833)) (leaf 0xf61cc2d83b)) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x10ce12266)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1de1bc3384f) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x12c8a8)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xb8569236)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x12ce52278)) (leaf 0x1e636c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1d61bc3584b) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1288a0)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x17e2dc578a7)) (leaf 0x15626c45883)) (.fork (.fork (leaf 0xee1642b817) (leaf 0x1378be)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ea1d432855) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1308b0)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xc8589310)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x13be70280)) (leaf 0x1be36c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 11 4 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,(up h 61 [57, 45, 29] (by decide))⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 26 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 2 3 (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 35 5 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 69 [65, 77, 85] (by decide))⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(prev h 6 7 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 39 7 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e639c728e3)) (.fork (leaf 0xea1b432863) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xce595242)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0xbe13c0f80f)) (.fork (leaf 0xfe1dc33857) (leaf 0x2bf))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x105603262)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1fe3bc678af)) (.fork (leaf 0xda1ac3282d) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xe9dcc252)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ee3cc6b8d3)) (leaf 0x19e2bc4f88f)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1398c2)) (leaf 0x3b86f0d019e3286308e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1da3ac7186b)) (.fork (leaf 0xf21a433865) (leaf 0x14785e))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xdd5b324a)) (leaf 0x1d62ec578ab))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xbe16c2784b)) (leaf 0x2022043e879)) (.fork (.fork (leaf 0xb615c29813) (leaf 0x110e1a268)) (leaf 0x38c3986b0c818e30843046)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1e61cc31833) (leaf 0x152874))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xf95eb25a)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xbf57723a)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x13466127c)) (leaf 0x1be3746d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(inc h 8 5 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(inc h 24 3 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 16 4 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 71 [79, 87, 103] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 32 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 12 7 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,(up h 64 [62, 60, 128] (by decide))⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 27 5 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 20 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 4 3 (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 37 6 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1e63ac71863)) (.fork (leaf 0x390360680ca18822024) (leaf 0x14968b514))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xd65a5348)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1622b41882d)) (leaf 0xfe1ec3583b)) (.fork (.fork (leaf 0xe214427811) (leaf 0x10ae0e41a)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1f23d4798b5)) (.fork (leaf 0xfe1bc3582f) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xf15db256)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xb6565234)) (leaf 0x16e2644b893)) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x12a64d276)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1d61ec3686b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xe3dc037e)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1de33c5788f)) (leaf 0x11e23445883)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x117e2826c)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x2102202402803004)) (.fork (leaf 0xfa1d432855) (leaf 0x185703604))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xffdf825e)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xc6d8623e)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x13ae6e280)) (leaf 0x1c237c6d8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(prev h 10 7 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,(up h 61 [63, 53, 29] (by decide))⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 25 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 18 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(inc h 1 6 (by decide))⟩,(up h 75 [76, 73, 91] (by decide))⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 34 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 14 6 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 69 [70, 71, 65] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 29 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 22 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 6 4 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 39 5 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e6394718a3)) (.fork (leaf 0x1ca1b434865) (leaf 0x145e84506))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xd259d338)) (leaf 0x16e2bc538a3))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0xda19416825)) (leaf 0x1021e434839)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1328b4)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1e638c69873)) (.fork (leaf 0xe21bc3584f) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xca15424845) (leaf 0xeddd4254)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0xb255d2b8)) (leaf 0x1a22c448889)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x125e44274)) (leaf 0x1a233464851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xe21a432849) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xe0dba24c)) (leaf 0x1de2c4578ab))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xea1cc32863)) (leaf 0x18624c41803)) (.fork (.fork (leaf 0xea1742c855) (leaf 0x11462126a)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x154878))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xfcdf225c)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xc357f23c)) (leaf 0x1be2844f88f)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x1376674cc)) (leaf 0x3e86e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(prev h 9 6 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,(up h 60 [64, 52, 28] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 17 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(prev h 0 5 (by decide))⟩,(up h 72 [68, 88, 104] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 33 5 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 13 7 (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,(up h 65 [73, 97, 1] (by decide))⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 28 5 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 21 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 5 4 (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 38 5 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ee3a473867)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x12581a)) (leaf 0x1d62bc568ab))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x20230440841)) (leaf 0x1021fc3b83f)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x10de14266)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1e61dc3a873) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xb212423809) (leaf 0xf55e3258)) (leaf 0x1ea2f45a895))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xba56d236)) (leaf 0x16e27c4b817)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x12fe5827a)) (leaf 0x1be35c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1de3ac738af)) (.fork (leaf 0x1d61ac3182b) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xe6dc6250)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1de3ac578ab)) (leaf 0x19a2344580d)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x11c63126e)) (leaf 0x1de37c6784f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x14620c11803)) (.fork (leaf 0xf21dc33837) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x102dfe260)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0xca58d240)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xe619431823) (leaf 0x13de74282)) (leaf 0x1be35c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,(up h 63 [64, 59, 31] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 26 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 19 6 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(inc h 2 7 (by decide))⟩,(up h 75 [79, 91, 11] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 36 4 (by decide))⟩,(up h 107 [111, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(inc h 15 5 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 70 [69, 102, 6] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 30 7 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 23 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(inc h 7 4 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 40 4 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1c61cc33863) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xcd593242)) (leaf 0x16629451883))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xba1340e80d)) (.fork (leaf 0x1ee1dc39867) (leaf 0x2bb))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x131832)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1fe3bc738af)) (.fork (leaf 0xfa1b435865) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1298a2)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1de39c678c7)) (leaf 0x19e27c4788b)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x11fe38270)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1d239c728a9)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x15069928c))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xdcdb224a)) (leaf 0x1d62bc558a3))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xee19c2b847)) (leaf 0x2022043f861)) (.fork (.fork (leaf 0xb615c29843) (leaf 0x110619268)) (leaf 0x1ae31c61847)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1e61ec39863) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xd214424809) (leaf 0xf85e925a)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x11d80a)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x133e6027c)) (leaf 0x1f23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(inc h 8 3 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 71 [69, 79, 103] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 31 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(inc h 12 6 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,(up h 64 [63, 48, 128] (by decide))⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 27 4 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 20 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 37 5 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1e63ac718c3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xd55a3246)) (leaf 0x1161a7))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x7e0ec1782b)) (leaf 0xfa1ec2d83b)) (.fork (.fork (leaf 0xc214427811) (leaf 0x10a60d264)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xde1ac3384f) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xf05d9256)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xb5563234)) (leaf 0x16a25449815)) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x12964b276)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1d61b435863) (leaf 0x159eac292))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xe35bf24e)) (leaf 0x1de2bc5582f))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1da3345688d)) (leaf 0x19226444809)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x13683c)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x6a054)) (.fork (leaf 0xf21d432835) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0xff5f725e)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x11f88e)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1408d0)) (leaf 0x1ba36c6685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 10 5 (by decide))⟩,(bitC h 18 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,(up h 61 [62, 45, 29] (by decide))⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 25 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 18 3 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 1 4 (by decide))⟩,(up h 74 [73, 90, 10] (by decide))⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(inc h 34 5 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 14 5 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 68 [76, 100, 4] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(inc h 22 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d639471863)) (.fork (leaf 0xea1b434865) (leaf 0x145683504))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xd159b244)) (leaf 0x16e2bc548a7))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xee15c1b817)) (leaf 0x1021e43b859)) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x107607262)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ee3cc718d3)) (.fork (leaf 0xfa1b42682d) (leaf 0x14d86a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xecdd2254)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0xb155b2b4)) (leaf 0x16228448889)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x13a8c4)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xf21a433849) (leaf 0x148860))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xe05b924c)) (leaf 0x17a2b44682d))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x20238440861)) (leaf 0x18622c41803)) (.fork (.fork (leaf 0xea15429815) (leaf 0x1358ba)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x5)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xfbdf03de)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x11e88c)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x136e6627e)) (leaf 0x1b634c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 9 4 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,(up h 60 [59, 64, 44] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 24 7 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 17 3 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(prev h 0 3 (by decide))⟩,(up h 72 [68, 80, 88] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 13 6 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 65 [69, 97, 1] (by decide))⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 21 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 38 4 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xde19c31827) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xd95ab248)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1722dc1c837)) (leaf 0x3f03e87a0e81b02e03c)) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x10d613266)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x108a0f) (leaf 0x150870))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xf45e1258)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xb956b236)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x12de54278)) (leaf 0x1ee35c698c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1d61ec35863) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x10ca17) (leaf 0xe65c5250)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ee39c5b8a7)) (leaf 0x19a2444688b)) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x11b62f26e)) (leaf 0x1de3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x11620c05803)) (.fork (leaf 0xf21dc39867) (leaf 0x1578fe))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1025fd260)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x120890)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0xd619431823) (leaf 0x141852)) (leaf 0x1be36c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 11 6 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,(low h 62 [61, 58, 54, 46, 30, 126] (by decide))⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 26 5 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 19 4 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(inc h 2 5 (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 35 7 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 15 4 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 70 [69, 72, 102] (by decide))⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(inc h 30 5 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(inc h 23 4 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ce394718a3)) (.fork (leaf 0x1ca1b432863) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xcf597242)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xea1541a815)) (leaf 0xfe1dc2b837)) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x105e04406)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x2023c4778ed)) (.fork (leaf 0xe21b43282d) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xca12422843) (leaf 0xeadce252)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ea3cc728e3)) (leaf 0x19e2bc4780f)) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x12263d272)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1de3ac7186b)) (.fork (leaf 0xd219c32829) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xdedb624c)) (leaf 0x1d62bc5582b))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1a233c2884f)) (leaf 0x2022043c861)) (.fork (.fork (leaf 0xe615c29813) (leaf 0x11161b268)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xfadee25c)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xc05792f0)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x134e6227c)) (leaf 0x1ba36c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(inc h 8 7 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,(up h 59 [63, 43, 27] (by decide))⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 24 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 16 6 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 71 [87, 103, 7] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 32 5 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 13 3 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,(up h 64 [60, 48, 128] (by decide))⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 27 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 21 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(prev h 4 5 (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 37 7 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x124898)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x720dc1a833)) (leaf 0xf61cc3585b)) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1338b6)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0xfe1bc3384f) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xf25dd256)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x11b806)) (leaf 0x1ae27c4c897)) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x13c8c8)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1d61b43582b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xe45c1380)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ee35c5b897)) (leaf 0x13623c45883)) (.fork (.fork (leaf 0xb215c23817) (leaf 0x118e2a26c)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x2402803004003004)) (.fork (leaf 0xfa1d42a835) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1005f93f0)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xc758730c)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xce19431823) (leaf 0x13b66f280)) (leaf 0x1be36c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,(up h 61 [57, 53, 45] (by decide))⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 18 7 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 75 [76, 79, 107] (by decide))⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 14 7 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 69 [71, 65, 77] (by decide))⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 29 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 22 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(prev h 6 5 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 39 6 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d639c718c3)) (.fork (leaf 0xd219422825) (leaf 0x146685508))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x123816)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xea1941a825)) (leaf 0xfa1ec3986b)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x10960b264)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xe21bc3384f) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xee5d53a8)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xb355f2bc)) (leaf 0x16625c49883)) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x126e46274)) (leaf 0x1c234466851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xf21a432849) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x12789e)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2023c440871)) (leaf 0x13224444809)) (.fork (.fork (leaf 0xb215422815) (leaf 0x114e2226a)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x4e01c)) (.fork (leaf 0xea1cc32855) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x12f82e)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xc3d802fe)) (leaf 0x17e27c4d897)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x137e684ce)) (leaf 0x3e86f0dc1b63486505a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,(up h 61 [62, 57, 53] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 25 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 17 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 0 7 (by decide))⟩,(up h 73 [75, 65, 89] (by decide))⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 33 7 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 68 [72, 76, 4] (by decide))⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 28 6 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(prev h 5 5 (by decide))⟩,(up h 79 [77, 75, 95] (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(prev h 38 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ee39c53867)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x14685c))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xdbdb024a)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xda19426845)) (leaf 0x1021fc2f83f)) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x10e615266)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1e61ec3a873) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xa212422809) (leaf 0x12d82a)) (leaf 0x1ee2dc59897))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xbc5712e0)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x130e5a27a)) (leaf 0x1ae31c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1d61ac2582b) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xe75c7250)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ea3cc5a8b3)) (leaf 0x15e27c4888f)) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x1388c0)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x12222408809)) (.fork (leaf 0xfe1dc39867) (leaf 0x2b3))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1035ff260)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xcb58f240)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x13ee76282)) (leaf 0x1fe37c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(inc h 12 4 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,(up h 63 [64, 47, 31] (by decide))⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 26 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(prev h 3 4 (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 36 6 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 15 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 71 [72, 79, 87] (by decide))⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 23 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(inc h 7 6 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 40 6 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2023846f8dd)) (.fork (leaf 0xe619c31823) (leaf 0x14167b284))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x121892)) (leaf 0x14e29451883))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x19222424809)) (.fork (leaf 0xee1cc33837) (leaf 0x2b9))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x103e003fe)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fe3bc738cf)) (.fork (leaf 0xe21b43582d) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x129822)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1be35c678c7)) (leaf 0x15e27c4788b)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x11f637270)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1d239c728c9)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xdc5b1360)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xde19c27847)) (leaf 0x2022043f879)) (.fork (.fork (leaf 0xe615429813) (leaf 0x1348b8)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1e61dc39833) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xb214424809) (leaf 0xf7de825a)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xbdd742e6)) (leaf 0x1422644a889)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x13365f27c)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(prev h 23 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 71 [69, 79, 87] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 31 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(prev h 12 5 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,(up h 64 [63, 60, 128] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 20 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(prev h 3 7 (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 37 4 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e639c718a3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x148689288))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xd4da2246)) (leaf 0x34c3985b0a814e28843026))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x620bc1682b)) (leaf 0xfa1ec3583b)) (.fork (.fork (leaf 0x1a214427849) (leaf 0x109e0c416)) (leaf 0x17e2dc5783f)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xfe1bc35867) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xce12423843) (leaf 0x12b8a6)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xb4d62234)) (leaf 0x16a2644a893)) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x128e4a276)) (leaf 0x1a233448851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1da3ac728ad)) (.fork (leaf 0xf61b435863) (leaf 0x1498e2))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xe2dbe37a)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x2023fc4087f)) (leaf 0x15226444809)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x115623444)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x6704e)) (.fork (leaf 0xf21d432855) (leaf 0x1558fa))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xfedf63ea)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x11f80e)) (leaf 0x1be27c4b81f)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x140850)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 10 4 (by decide))⟩,(low h 83 [84, 81, 91, 67, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,(up h 61 [62, 53, 29] (by decide))⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 25 5 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 1 3 (by decide))⟩,(up h 74 [73, 76, 90] (by decide))⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 34 4 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 14 4 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 68 [76, 84, 4] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 28 7 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 22 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 79 [75, 111, 15] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1d6394718a3)) (.fork (leaf 0xca18c22825) (leaf 0x145683286))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xd0d9a244)) (leaf 0x16e2a4538a3))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x13e25c0f817)) (leaf 0x1ee1dc2b837)) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x106e0640a)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ee3d4798d3)) (.fork (leaf 0xda1942682d) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xca15422843) (leaf 0x12a8a4)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0xb0d5a2b2)) (leaf 0x1a224447889)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x13a844)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xe21a433829) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xdfdb824c)) (leaf 0x17a2b45282d))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xee1cc2b853)) (leaf 0x14622c41803)) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x111e1c436)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1538f6))) (.fork (.fork (leaf 0xb613425843) (leaf 0xfbdf025c)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x11e80c)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x13f8ce)) (leaf 0x1be36c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 9 3 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,(up h 59 [43, 27, 123] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 24 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(prev h 0 2 (by decide))⟩,(up h 72 [71, 68, 104] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 13 5 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,(up h 65 [69, 81, 1] (by decide))⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 27 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 21 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ea39462865)) (.fork (leaf 0xee1bc33863) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xd8daa248)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xf61cc1d833)) (leaf 0xf61ac2d83b)) (.fork (.fork (leaf 0xae15429843) (leaf 0x10ce12422)) (leaf 0x19a31461845)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xf3de0258)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xb8d6a236)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x12d653278)) (leaf 0x1b235c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e23bc758af)) (.fork (leaf 0xf61ac3184b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xe5dc4250)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1de39c578a7)) (leaf 0x3285509a11c2304580a)) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x11ae2e26e)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ea1d432835) (leaf 0x15787e))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x101dfc260)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x120810)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xd619431843) (leaf 0x13be704de)) (leaf 0x1fe37c6d8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 11 5 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,(up h 61 [53, 45, 29] (by decide))⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 26 4 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 19 3 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 2 4 (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 35 6 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 15 3 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(low h 69 [70, 71, 77, 85, 101, 5] (by decide))⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 30 4 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 23 3 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 39 7 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ce394718c3)) (.fork (leaf 0xda19431845) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xced96242)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xba1540e815)) (.fork (leaf 0xfe1dc33837) (leaf 0x63e))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x105e04262)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1de33c5786f)) (.fork (leaf 0xfa1b43582d) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xea5cd252)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1da3ac728e3)) (leaf 0x15e27c4780f)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x121e3c272)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1da3ac5586b)) (.fork (leaf 0xd219c32849) (leaf 0x1478de))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x12689c)) (leaf 0x1d62bc5588b))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xde1ac2784b)) (leaf 0x2022043e841)) (.fork (.fork (leaf 0xe615c29843) (leaf 0x110e1a432)) (leaf 0x1151c7)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1e61cc29833) (leaf 0x1528f4))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x12e8ac)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xbfd782ee)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1346614c0)) (leaf 0x1ba36c6989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(inc h 8 6 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(finish h)⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 24 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 16 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 71 [79, 87, 7] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 32 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,(up h 64 [62, 32, 128] (by decide))⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 27 5 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(prev h 4 4 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 37 6 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1da39471865)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x124818)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1622bc1882f)) (leaf 0xfe1ec2d83b)) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x133836)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fa3d4798e5)) (.fork (leaf 0xde1ac2782f) (leaf 0x14f86e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xf1ddc256)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xb6d66234)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x13c848)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1d61b43584b) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xe45c124e)) (leaf 0x1de2bc5382f))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x17e2dc4f897)) (leaf 0x13623445883)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x11862926c)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x610a212422843084)) (.fork (leaf 0xfa1d432835) (leaf 0x15687c))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xffdf83ee)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xc758723e)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0xce19431843) (leaf 0x13ae6e4da)) (leaf 0x1c237c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,(up h 61 [63, 45, 29] (by decide))⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 18 6 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 1 7 (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 14 7 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 69 [70, 65, 77] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 29 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 22 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 6 5 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 39 5 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1ca1d434865) (leaf 0x146685286))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xd2d9e33a)) (leaf 0x1ce2bc538a3))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x15a29416825)) (leaf 0x3e03c8760e81a02c038)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x108e0a264)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xe21bc3582f) (leaf 0x168eca592))) (.fork (.fork (leaf 0xca15426845) (leaf 0xee5d5254)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xb2d5e2ba)) (leaf 0x13625c49883)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x126645274)) (leaf 0x1c234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xe21a432829) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x12781e)) (leaf 0x17e2c45788f))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xee1cc33863)) (leaf 0x18628c41803)) (.fork (.fork (leaf 0xea1642a845) (leaf 0x114621440)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x87)) (.fork (leaf 0xfa1d439855) (leaf 0x1548f8))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xfcdf23e2)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xc357f2fc)) (leaf 0x1be2844f81f)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x137e6827e)) (leaf 0x3e86f0dc1b63284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(prev h 9 7 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,(low h 60 [59, 58, 52, 44, 28, 124] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 25 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 17 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(prev h 0 6 (by decide))⟩,(up h 73 [75, 77, 65] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 33 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,(up h 65 [81, 97, 1] (by decide))⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 28 5 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 21 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(prev h 5 4 (by decide))⟩,(up h 79 [80, 111, 15] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 38 6 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ce38c63867)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x14d693524))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xdb5af24a)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xba15426845)) (leaf 0x1021fc3783f)) (.fork (.fork (leaf 0xb615429843) (leaf 0x10de14426)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0xf61d439863) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xd212423809) (leaf 0xf5de4258)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xbbd702de)) (leaf 0x13225c4a889)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x13065927a)) (leaf 0x1ee35c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1d61ec3584b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x10210418821) (leaf 0xe6dc638a)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1722dc5a8b3)) (leaf 0x13e2444788b)) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x138840)) (leaf 0x1be33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x18620c21803)) (.fork (leaf 0xf21dc2b837) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x102dfe3fa)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0xcad8e240)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x13e675282)) (leaf 0x1fe37c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(inc h 12 3 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,(up h 63 [64, 55, 31] (by decide))⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 26 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 19 7 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(prev h 3 3 (by decide))⟩,(up h 76 [75, 74, 68] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 36 5 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(prev h 15 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 71 [72, 69, 79] (by decide))⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 23 5 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(inc h 7 5 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 40 5 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d639c728e3)) (.fork (leaf 0xe61ac31843) (leaf 0x14267d284))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xcdd94242)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x7e0bc0f80f)) (.fork (leaf 0xee1cc2b837) (leaf 0x2bd))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1318b2)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1de39c678af)) (.fork (leaf 0xda1ac3284d) (leaf 0x14c868))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xe95cb252)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1be36c6b8d3)) (leaf 0x19e2bc4788b)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x139842)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1f23a4738a9)) (.fork (leaf 0xe21a433865) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xdcdb2362)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xa213c2684b)) (leaf 0x2022043f841)) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x110619430)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1e61ec39853) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xd216424809) (leaf 0xf8dea25a)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x11d88a)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x133e604be)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(inc h 8 4 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 16 3 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 71 [69, 87, 103] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(prev h 12 6 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,(up h 64 [63, 32, 128] (by decide))⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 27 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 20 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 37 5 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1e63ac718a3)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xd5da4246)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xf61ac1d82b)) (leaf 0xfe1ec3983b)) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x10a60d418)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f23d4798e5)) (.fork (leaf 0xde1ac3382f) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xf0dda256)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xb5d64234)) (leaf 0x13e2644b893)) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x129e4c276)) (leaf 0x1e636c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1da3ac668ad)) (.fork (leaf 0xf61b43584b) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xe35bf37c)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1be33c4f88f)) (leaf 0x1922a444809)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11762726c)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x79072)) (.fork (leaf 0xf21d42a835) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x10c14b) (leaf 0xff5f73ec)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0xc658523e)) (leaf 0x1be27c4781f)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x13a66d280)) (leaf 0x1c237c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 10 6 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,(up h 61 [63, 57, 29] (by decide))⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 25 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 18 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 1 5 (by decide))⟩,(up h 75 [76, 73, 79] (by decide))⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 34 6 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 14 5 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 68 [84, 100, 4] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 29 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(bitC h 36 0 5 (by decide)),(prev h 22 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(inc h 6 3 (by decide))⟩,(up h 79 [71, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 39 4 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e6394718c3)) (.fork (leaf 0xda1a432845) (leaf 0x145e84286))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xd1d9c244)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x14227c1081f)) (leaf 0x1021e43b839)) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x10760740c)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ee3cc71873)) (.fork (leaf 0xe21bc35867) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xca13424845) (leaf 0xed5d3254)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0xb1d5c2b6)) (leaf 0x1a228448889)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x125643274)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xf21a433829) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xe05b9370)) (leaf 0x1da2b44682d))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xd219c32863)) (leaf 0x14624c41803)) (.fork (.fork (leaf 0xba1642a845) (leaf 0x113e2026a)) (leaf 0x1da344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x85)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xfc5f13e0)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xc2d7e23c)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x13766727e)) (leaf 0x3e86f0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 9 5 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,(up h 60 [59, 64, 28] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 24 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 17 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(prev h 0 4 (by decide))⟩,(up h 72 [68, 80, 104] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 33 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 13 6 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,(up h 65 [73, 81, 1] (by decide))⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 28 4 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 21 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 5 3 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 38 5 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xee1bc33827) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xd9dac248)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x17e2ec1f83b)) (leaf 0x1021fc3b86f)) (.fork (.fork (leaf 0xae15429813) (leaf 0x10d613424)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1508f0))) (.fork (.fork (leaf 0xa212423809) (leaf 0xf4de2258)) (leaf 0x1ea2f45a8a5))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xb9d6c236)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x13d8ca)) (leaf 0x1ee37c6b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1d61ac3184b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xe65c5388)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1da3ac568ab)) (leaf 0x19a2b44688b)) (.fork (.fork (leaf 0xae14c23817) (leaf 0x11be3026e)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x12620c09803)) (.fork (leaf 0xf21dc33857) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1025fd3f8)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0xc9d8c240)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0xe619431843) (leaf 0x1418d2)) (leaf 0x1fe37c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 11 7 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,(up h 63 [64, 59, 55] (by decide))⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 26 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 19 5 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 2 6 (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(prev h 15 4 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 70 [69, 86, 102] (by decide))⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 30 6 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(prev h 23 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(inc h 7 3 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e63ac728e3)) (.fork (leaf 0xea19431825) (leaf 0x1438d6))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x122814)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x7e0dc0f817)) (leaf 0xee19c2b837)) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x106605262)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x2023c4778d1)) (.fork (leaf 0xe21b42682d) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xeb5cf252)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1de3ac738e3)) (leaf 0x14224447889)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x122e3e272)) (leaf 0x1e2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1d638c5586b)) (.fork (leaf 0x1d21a433865) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xdf5b724c)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xb215c2a853)) (leaf 0x20220430841)) (.fork (.fork (leaf 0xba15429845) (leaf 0x11161b434)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x2023f4768dd)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xfb5ef25c)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xc0d7a2f2)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x134e624c2)) (leaf 0x1ba36c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,(up h 59 [51, 43, 27] (by decide))⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 24 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 16 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 72 [71, 68, 80] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 32 6 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 13 4 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,(up h 64 [48, 32, 128] (by decide))⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(prev h 27 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 21 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 4 6 (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 37 7 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ea3b472865)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x14585a))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xd7da8248)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0xea1cc1a833)) (leaf 0xf61cc3583b)) (.fork (.fork (leaf 0xc214426849) (leaf 0x10c611266)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0xde19c2782f) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x12c828)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xb7d68236)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x12c651278)) (leaf 0x1e636c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1d61ec3786b) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x128820)) (leaf 0x1de2fc5782f))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1be36c4f89b)) (leaf 0x15623c45883)) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x13783e)) (leaf 0x1be344678c7)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x640a813024043084)) (.fork (leaf 0xea1942a835) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x130830)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xc7d8830e)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x13b66f4dc)) (leaf 0x1fe37c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 11 3 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,(up h 61 [57, 53, 29] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 26 3 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 2 2 (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 35 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 69 [71, 65, 85] (by decide))⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 6 6 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(prev h 39 6 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d639c718a3)) (.fork (leaf 0x1ca1a432845) (leaf 0x144858))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x123896)) (leaf 0x1ce2dc578a7))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xde19c17827)) (leaf 0xfa1ec3983b)) (.fork (.fork (leaf 0xc214427849) (leaf 0x10960b414)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xe21bc3382f) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xeedd63aa)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x11a804)) (leaf 0x1a626c49883)) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x13b846)) (leaf 0x1e234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e23b4758cd)) (.fork (leaf 0xf21a432829) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xe25bd24e)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x2023e440879)) (leaf 0x15224444809)) (.fork (.fork (leaf 0xea1642a815) (leaf 0x114e22442)) (leaf 0x1da374668c5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x4f01e)) (.fork (leaf 0xea1cc32835) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xfe5f525e)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0xc4581300)) (leaf 0x13e26c4b81f)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x13866927e)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,(up h 61 [62, 57, 29] (by decide))⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 25 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 17 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 73 [77, 65, 105] (by decide))⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 14 3 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 68 [72, 84, 4] (by decide))⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 28 6 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 22 3 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(prev h 5 6 (by decide))⟩,(up h 79 [77, 75, 15] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 38 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ce31c53867)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xdbdb035e)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xea1942a845)) (leaf 0x3f83f87a0ec1b82f03e)) (.fork (.fork (leaf 0xb615429813) (leaf 0x10e615428)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1e61d439863) (leaf 0x151872))) (.fork (.fork (leaf 0xb212422809) (leaf 0x12d8aa)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xbcd722e2)) (leaf 0x1722644b889)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x13165b27a)) (leaf 0x3d86f0d81ae34863096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1de3ac678af)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x9611421803) (leaf 0xe75c738c)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x17e2ec5b8b3)) (leaf 0x19e27c4888f)) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x11e635270)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1322240c809)) (.fork (leaf 0xfe1dc39857) (leaf 0x2b5))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x1035ff3fc)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xcbd9031e)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x13f677282)) (leaf 0x1be33c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(prev h 12 4 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,(low h 63 [61, 59, 55, 47, 31, 127] (by decide))⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 26 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 3 5 (by decide))⟩,(up h 76 [75, 68, 92] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 36 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(prev h 15 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 71 [72, 79, 103] (by decide))⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 31 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(prev h 23 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(prev h 7 7 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 40 7 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15f666a857c81b7237c13480da8b2b0fec266459392a213522c8c6cf11c1163e1f884ce8ac7158c66f457d8ac633721b4c36911c90f763ff83dd11c515e626e84d68ae3135c49784cc8adf1dcc3b3456d89ba13422b5c4e109a50da61b3893f06d115a643f88548acf321c2278c888acb33242788cca8ac733641668cda8ac31d643c0455d8f5a15722afc8bf11e515763d582b68ab7238436789810d8d15663fa87da8aaf1e343c788f28aab10a449f842a8aa71dfc4714551887e2514220454f8f4e1fb43ee454d8f5e0ada2a5c8670c7221fc42a454991c60c4c4a1830e86270c4c47145478d46239a28dc2cd0a35151613482548a8713444734541884a10b4065844b057114f647088c50d8914ee09584388a7306ec12a453784aa24cc127451d872a0e4415c4519915a21b446845178dca141228ac8dd010e030a289c82110460ada282c7910f160aea27dc3e909b113963f387ef11e5136e33e89730ced132e28185050d95131e07280e7057113163c188e289830cfc19d82b4897f01f405f434186860d0415a431b86320c6c15c44bb99f6342a200c401172112e62008b8e896b10045c644a188022e2a175c2eb1575126e1758ab8892b0bac55b448f85d62ad2243c2eb15650c161828aac89030c145554473860a2aa2233c305154d118e1828aa486130c24547445d86122a3222cc309151511561848a8888a30c2454343cd879a28d221ac3cd146510c61e68a3088430f34517434b8696285a1aec35d140d107e1ae8a04873f0e7c4fc4307873e27da180c9e906020c1c4ed441b8602275a20cc8db0e91105646d862280ab236402a441391be026c208c3db01b1103e3d387ed0fad10362e986fc88170d2415a440985620c2a203c5fd0bfe23ca201c0db11bd10065c3800117110f8e36986d50dae1b6415d879b0f3e23ca1dac8df01b200cc06e435b80fa01ca1abc825104e0ada04fc5b9013e2382184ca8305822a12182caa1154604b6310812d11c10bde548891b1525056e55e815b157d0bae55782c51561002e51c800b07820f3453582eb144e28d4522800b14da292c52a42eb94ba296c50e8913143d002e1f18401079a28dc1e08a29076a286c1ae8a0d06b60bdc182830906ae0bac0058d091a0e2672005c00b13550bae17589b886af0d5c4e1430986122742182c30513c10bde17b89f086b70d6c4ff4401947229221f1ca4b14b10c0618089c5057a271a180c30113910f3651582c314590f061a583b514310d2e1e083cd06960c1c18089eb13da27944ec89db13aa272410289c6879b0e7c4fd43c186ba28221dac3b5073e0d6c4fe43b586ba282a1cfc9f3000627d21aeca01057e280a1adc2f7069627ba17bc30505ee277a182c309060a273a184c357061227021abc35706b6341c682899a86b7002c4d4435785d626da1a5c2f7060e277217bc30505ee2732182c309060a26fa184c3090696341468189988697002c4d3430985d626d2183c2f70602272a17bc30505ee26f2182c305060e340c6808996860f002c4d2430585d626ca180c2f713760c041828cff19fa264a182c00b13410c0617589ae85ef0bdc1808d0119fe2652180c00b13450bde4d882eb91b226b2005c8d5133d0026004896300150b46004896100150b36004895f00150b2e004895d00150b1e00489550015001e0048939001500160028903000d0b160028901000d0b0e00288ff000d000e00288fd000d000600088fb00050b0600088f900050afe00088f700050af600088f500050aee46d88d711dd0ae646c88d511d90ade46b88db11d50ad646a88d911d10a7e401800a851f1d34003428b8c5a001a143c62b000d0a1631480068507189c00342818b8e001a13fc5c5000d09ee2e1800684f3170400342778b7a001a139c5bb000d09962cf800284b3166c00142538b32001a122c597000d08c62ca8006845f164c003422d8b1e001a103c56b000508162b480028403001c2b3800483f7001c2b2800483f3001c2b1800483ef001c2b0800483c3001c2af8004839b001c2ae80048397000c2ad8000837b000c2ac80008353000c2ab8000834f000c2aa80008323000c2a98000831f000c2a88000831b00242a5800a82ef00242a3800a82c300242a2800a82a300242a1800a828b00242a0800a828714ec00441418a6e002209fc515001104f6163800482770b0c0024139857e001209bc2bb000904d615c800482670adc0024131850e0002097c2850001040e1408000820309fc00040ff84f6002206ac1450009034e0a1800481a3050400240cb827e0012064c13d000902ee09d8004816f04e400240b5826e0012059c135000902c60998004815f040c00040ad82020002055c0b7000902a605a8004814f02cc00240a581620012051c0af000902860568004811702ac002407181520012037c0a7000901ae052800480d301c4000406780de0002032c06b0009018e034800480c3019c002405f80ca001202ec0630009016e030800480b3017c002403980ba0012019c05b000900ae02c8004805300ac0004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x115625c84550e7a2dda22ac6cf1705108625a84210e7a2dd2210c6cf1701107e250841f0e7a2dca20fc6cf16fd106e20d8495073e2a64239441b82b62b1220cc419091e119c22a8a968833056c561430788421a6c359841f060e106c36e43e1807e23721eec3dd07c2237a20ac12d107e0acc20a862508311e6e0ac824c8f330afc03d80728e5b22bc458872d08591cc628087308d230004348410585820fb408681048adb0afc04a807289af239c19a84dd0ada24cc26b46638ada239a01dc03b0cc5182643c888110fe182422141bf857e06fa309c44d0c251e2615f807d066e01ca3c3c2c102be049c08240098012234a2b0c56111c51e161c3894507111a5e15f8097066e071434b4783871624441c247818fb225bc3ee477f849a24941284147858a1134090819d0226051a395c729001222243fe88d289a3239c26b893309a102e616180b889ab135447344cd899a239a366c6cd11c11b2636488e08d971b2c47046c78d8e2382003c0070e550d8e1b188e4859b0b34466477b8efe238a29ac2d10a69030e06188dc8b930b0c2e4428980020a223bbc78711c51dd63c088e287cb0b04082436186c223921b2c36511c90d9e1b388e486d70dac47242c7858e0f92318c2c50c611dce15f8072817b02f446e40c5818a237205fc0bf11b9030606088dc805b0af401642c9800a0b2225bc2c5028d0b2e16584b680db000c036421384262382108c21111c109f6003827c842b0854470430d861a238a3b7c2d111a10c5618a88e286170c2c47147638012234a2f9c89f11cd036606c88de899f133c47345ef8bde237a2d0c2bf0b4117c62f988de8bd317a446f45ed8be2237a2f5c5eb11bd14fe2f688de88b3002429f443191c21b542ad439f88b210c453c8a7b14e229bc52588dd01da296c5308a4f14720e7a218c4311496293c51c839e8ebf06ec3adc26304ad179e60f85e718411d5e16c82df05691d56287812b07811d4e577868515e11d461fa82b48e9f0024294853e81bb037446f4573857a161c2b946dd8dba279a2b2c565199d1d362b28ccc886310c453346b38d66284a34dc69b14411d2e65584b1195907c60f6891d03e11d26256849d11e10c765f1831d17c91d165a086db16851d0e34581b705761d0600282b88e7b2dc41338b6e8e6f2d345a78b4116862cd449a8b2c8e6b2f8c3c98be48d8b1b144704733817e2372398c2b108851cbe09584408e5b0a6c472472787720f1c2a687d88e4b14c412b4723915a22a447945a58b4a239446e83b9017d1c76473855f11e622a444f4707853613bc2124701852e112c21446f191ba031448280c28ddb238404d850f041d190647085b70a7918f6255814f08fd09be31e8641056d099e133826f11c21c9c46f46e983ba076c15a46e78b6e17a22b8c57111cd1b9630f867287370e6c47243118622238a36fc64f0ca20ada1e0c4af0cb10d2e15e85728613192c32282b6860b11242aa40e191be100c48880e085ef0e4c1c788f085d72f8c1968be480170bdc36f82eb060a0d7454f8309001628e41a58a411496294a005ca4b07822954534800b15011b7e0ad8ac885ef2b6c56c86df05ee2b2a36fc35d1536120424d845d82b62b1a1aec45d0dbe10c4534835d0782295a36fca7f0862299452d8a5d14fa29c448b8a6e88630d745258a52873f0c0451e435d86020d2c521430188621b7c372835d073e1b7418046e58d66285236fc69b14451b7636e88df13ca162c4f146dd93c6014c4f246cf96f6001c5be46bd975600145d646bb8d76237c62583e118911aee62483dd18951ade6508869194510d667582d119d90f36679800919e90f061a58a47079a1a6c1e08a26869710d435b86b306951ade34d8a248d67283c46e808914211ab65d082b3173d083e10788e08d570f9c2a046a991c2187c38b86cc8d37287404e8a1e8d2f01fc039469185560b6414446758dae1b54282429180020b4c14882888c4b1894400874a85030fa4227843c84ff238446f85ab0bd609fc36542538cee0a0c12982ba84f3237c13c82810bd519b633286e70aad199e0dc88f0850719cc14186768ccb1ba437685048cc706dc0be440b868a102a10bc21711c1134e26988e68cbb237c2e9871b0bd1196e473881a826b0e0409a83868cb30ac421c46579022204c15b4653809a0c2a31dc4e7043e07b2319c129041d06fe0df80728c5f12241f984248c5b0fac213862b8896113415c44838906122c478462991c60c4418a890907ba237a313c7990f460aea13bc8df0bda09dc2f44623816a035421f462189ba0fc426c421d843a0ae230dc087017d184e08985548c1f1134089842a8c1b09a4305c14b0a6d182615888e28c0f0aa422586058886247c21e458d858a113408981af028d15b619a856c80a7014c2c688e28c071ec42ea87d68bff02cc15c454d8f621532017c02f11b917f63d787d88acb159447245e78f8e1f0c15d45e5903e207415b45e18a0a1d9a187c30f11c5177e57a8b0a8bbb2d041108b428bb31fd43ef45c78b561b2a2e2c9670be5037e06f88de8af30fa42bc45c38c321b122afc8b90abd170646f826901c116fe65a82cb196d16f6139827b0be916ee498824c8b73307c1cb8c208b3f038446f459d8e3e1c8c201409f866a134204ec09d013e237a2cdcbff1815166631c887f10a9165e62a82c718ad) (ReplayFast.packedGroup 6 0x25a6090844d0aa12596271851a92c713a429a4961982630922e3c8e10a0a19d42e3495f8b621b12180ca4b060110d601f80be85a70b5416988f6860f10d401f830692bb2f145eb49558296250a4a8c0c300b602fa4a2c8e501060e541b441a595de06945784399983e0e6461049438572211c01b888e9173238c3c888b8927310f44a18440926f31c463d493190d22442497caef0d162bc2492c5110a0217ca33dcb1916410a1e47086150cf60a1c2c8443188622382491c8e10c2a1b34143867a923f00c4447491b822e07aa48bc0e711bd064e0c9888e92272d043718b429223045c215490d807e223a142c6cb050a1b12482c2af087110c630a84309207097413686d8920313dc224843c91ff084422084490c56111c11188f091fb0b7416b82b491f7073c0e882b491f3097412748f78386071415a48f5811e02e2477c8e30eea260c262457f8afe1dd2476c14b049d1666433859891d72bbc3438af088bb31e42b387ff18fe323422e48e997260a745ca48db85260ad2463cc3d106e30fa36cc449118d1b4e36986d891b325943b548d791c60f741ea877511ab162446f48d3813a234230bc8e10daa185a079ca7114de03cc07c82b891a3237c13480d88db31b644794253982e309a03ac0750ee508be6138c3483ef07dc0e6822f04a5218e0278862919f238c28282bb0e721dda45cc8b911c5126e13485b711bd0e6e1cd82b888bb201435d85630dba11742be849a919b21f43b148c7888e23c2460c6d7057509ae13588f091772c8459a48b9916a260c471858110fe131245ac8e30b0221fc3ba48b18dae1b2a455c577056d127e223849f088115d62ba834a914f238430a86d50d99229647381c709c2133a31ec4890c7916ce2d985a09147193412648a184b614da44fc8df04c6036243ac87511c1190e15b86430695227647086cd0d9618542d585048c2f185c366455b88720e04096809d0ab5226e38188938c6a1bf2448c8dd006e03e4060488f830224640c3457191ca0a641c8836a842f027406685e881fb239c283857081f703f407d88f0823f238410d811f042d190e3238643056d22360aa82b491130f541d848858ef61dd41478252910715dc1a5483d87da0fac15a48298062186a202c829080a239a1a4c3491079220615d85050e761dda43dc7030c7e1bf243ac5ab0dae16444ba86ca89e313c426e85f2842f238410a8915042d1d461f987508c37186c46e485791ca215c423808306d121be01b862a90db045c249829b0e0e255c21148638062053401645798af2239a42ec71911c1216e0ec81d705692166149828890af06740d0851c824b04941f248538926045c428c17d124605fa425c187108f06740d082b8908b021c1b1484387aa0ec2420c4dd09b120fe130814b04ad20f604c807b037d20ee085817e9073172c2d04837878e239241ac2e105c60ad2418c8dd007e1f9405f870b810e239228cc44909ee110a168c7e305a21c2c28c482f91ba031448580c0905b143c0948438903f0ae4315811d087d207646e80f31033020c061481798063052406cbe717f1202e5e18bd488cf2f0c5ec441f883e119a3a6cb4516ad1d0e5a28b5a8d9f118c59846bd963a2cc235bcb1d166d106620c8b0a82b7056c57346b3959e2b9a356c15b15c11a6e5678ae08977121c35e8b46890f118c35b8b3288c7118c3598b1e88c710643568b0c88330d6c2438af686b7056c2318ae280270afc009834106b5056e228815b15a101ce15f807d03a201ca13ac687035e1d0a02bc27500ad0c061808a6108321a6c53b44518602114425d8a628acb1b3c2b245bf8b7e1d32402c6cf0e99200e6418c929003321464847ff990632423fecc6b18ed1fce6358c748fd330e425a47e7983630b23e9cc1d18551f2e60d8c2a8f932ffc60647c797be2fc23e2cbe117e11f0e5f08bf28f8312545e6440196c210023dfcb6308011ede59f8b508f6b2cf45a847ab967e2d4a005c00b16051e8e0058b0086031e8c1808a3e8f4728ec52843cd99c60f3224dcce1079912066718ce688bb3384673435d86ba2baa20dc35d15d1002e1ae800b15d90e7e20d8ad286bb1e8c22e849b09020e7c1ae8a9c8f47106c56b479f88362b521e6cce50799158e66b85628acb331c2b2474d998a159239eccc30e991b76660874c8b7f327c2df46cf993a16fa312cc9b0c491aee64c86248973325c25c44b5988e12d2250cc450941165e62185970d76313a2cbc59718b512565ce8494891f2e6c2474473973211ca233cb9708cd10065b6840088ab2dac22a442196d2108220fcb67083d1af659786b796361ace58486ad95e6121e56f846382b62b32228ca750831056e34d815b090e118c54a8a7308a1056e0ad8ac08d37297c25dca3b14990c1e4ea8306886b274c18343cd89760f3421a8cf0879b0f3467c44bb89761a6c21a8cee8d370f3467b45bf8b7e32cc35b8ca88b7f16fc65e46258c4a32c435b8ca68c4b16fc65d44b9897232bc35b8ca4897316fc65c44b5896a1aec62944b58b2e317a250c4a10d763142250c59718b9125624a84a10d5a2ea2250c6bd176912565db8bbe891f123c24a86ad174d125635e8bb2891f2edc5de447388e6123c3568ba4891f1af45d84473976e2eea233c46708e61ab45d144738d7a2eba233cbb71771100620084670e7a2de2233c6cf1709))) (q (ReplayFast.packedGroup 6 0x2a3661a84a095171624339416382c62a26027802c950f1a544cb4a85907a0ab415a4a839036239a4bbc1d312ed2a061eb83b0920f237c06e890701bd165e2cb87f2840f05341034327864e0cac478490986b610642ef81a515b907b646f80dd1212167a035c06b00e207b2378c8dd01021bc2501cc250977280c61984ba81b7237c02880da86fb0df460740a5814a02ac0f649738142029c0f646838d0625ca34fc6a10d3e0ada53fc021003e03cc46e4a7d8fea1f5a117cc17045e1282195cbe306562f923bccbd30ef22f42193cbe517c60c9c53dc73511c525365f1894d17c90cae3c9832b11c50dd61ba8c0e92a70cd447244d591ce133c4a984d494f3238c3fa8a778b121dd253ac5d70baa17924b8c8df0fea17a2364c6cb12e21b22539c44d024624e2536c8df04c6037207bc15302ae0ad2078c6d901e203dc3154a6b91321e02534c13b0571299e0f580a303dd29964708b2b0e8a2cd45a44a6389de021c0f9445191ba292c22840698fca239446e8a23010600c406180a906d204bc03482b494c300dc0d0818880131ca400448f5898e23d210ec21b043902f646e803d0179297e27084d8826f10e409b844094b323741dc882911b9295e3d485b50b411aae27782990d5529562e989408e6f2d3c39b8b2b166925063d387f10fad0c3e471831112820c3a529c2ab06662162528c02d0569293e31b85728c67238428786328dd72d043758b428e171c2c46e405f80be018c05e4a4d812e1dca524ca0118e521ae15887828edf1c14435876e947b022451e493b92760d9a523c4a7088129162eb85d5056d290e472829906d5290604388e4947f1f941b34a3d813a168251dc2b30f0528de1c3894107090dae472836b12160d9251ac299057128ce3f287d88113022446e4a31821e07aa517c10b03d506d60d881b505ed28b6433876486c71f941b14a2b91c60c4418a862912121f5c2e988de8307018402d8182922f174c48b88dc94531c0c0c04155823a05541f24135944a0ed409a82b8944f17342d94a2591be039404880dc944702fc05080c0944314cc4be4a1f86620f444d141b795de2bc40d781b70571287604d838092d705fc05d81808bdb237c29f896b0bd9286e0f580c903d92866096861f0879285e2c4853e942b03a407588f0942704741f24a11827a0ae2507c71b1135283604c87888b1f239c26e858e93af31e43ff88050ac631fc64686bb0dba15f44eb4a0b814e02840f44a09822e00d601a8a0782ae05fa1e3c3b9078e1f72228c30108a2269c52d48c791ca231c1b04a0591ca021c4f484ef118f253c1b147e989c20d8a3cfc7f50ba61f5a3a5c7e507ba0e743ee445d8e9611722b2c74b0ac9165e46387e889731d2c25c44bb918e165a08cc1190f3d107e474841e88e723a4239430782320c1c25d8b5a891f23a424747c191d21f0220dc11908350e7e08c839e82b70c1c08c815a86bb04641ae46cf82320c1c367448782320c1c24346ad860e046435649d9860e046425d8b5688330464183841886b70464183835a88a30464183845086030464183830088c704641838463166d20163a588048b7f1d2c2df46258e96189235dc74b0d751ff64ec87fc8fe727643f944a1918e128225ac8c7187612d2501c9d918cd28064ec8c68853b0a7447249ff84c614e2236c46d10d221524fec5cd0f621f5a4fdc2b90c560a64213405d82fe01740c2415f82be058c15a49f982ce05a415a49f78bba2d32375c6ef0dd60aea4fac3dd0fea1fc447182b1070127ce46f83db01ba100c04b804d056927c60ac817e90a700f442949ef91ca0cc428e836893db238c2c488870ef527ae5a08239168527a6472808709de0d824f3c8e507720da24f2c26304a1278e0ac825493c3021c47249df822e277a13dc4ef04f5277e01e84930311075634a869911c20754130825492f70c745eb8bc117891b1e363897b0d89277638c86a112bd276e1e8833107011e8e1ee87f50615002e08c87a30016069456e400b8836002a4eccc6108090466548811915251d2e3a588e310fe32b2183c30711b923a647488e4918f231c46e49d799d20f324eac5cd0b6216824e9c26911d92746037806b0185273e0ab899a939b05644e5c4a508fd27262e885831105152628286270a91271e46e8031017d27163a98aca93870ac44e0c4a5087126fe0188489022e05fa4dec157040d010e021802f005915e647385010af112ce25984a710a926ee1df83c511e10f261e483b093731f941dc8780936f237c2e685b10be126d646e882911ed26ce4a28571057126c604e85b7070926be15b8309135526b61ee87f1071526ae2e88583069526a615483910f05269e53880ed14dd269646e844d089618ac263802f105d268e1dc83b093430ac41e8838a933f237c4cec5cd0ba20ada4cdc04d040d266647387a7132d081e018802c840b081c10285e8932f239c46285f2932b2314288838a916323842d588b09327238c43f8589061222124c4c4a708fd24c64308930855b0a4c156498591c621fc2c4877a855b0ab41444983806a00b24bfc62b0aa117e604680748bef17e42fb88f292fb0564127451b89ee146a33ec67f0c2a19f24bcc0d30571236646c876c86470c8c15c49778a06136204ac09500e525d607c862a92e719fc15d427b810e246a139c27b04e617aa4b7cc7b1915) (q (ReplayFast.packedGroup 6 0x29143ec4b05898e07b218ec31d17812ab61de8534901b202c40643e596822c1c5a1410f821e0f9251cc7170df922d650a80e08d0f2b74343468b83921a8c12641f783ee22d2343c6ad0bbe271448444c58d0e1a2c15d4231968208e45a1410b82160f92116c22d046219da017c4c5057500b6017802c93b3096c12746dd8dba15f202ac05300a924265828a391211275e58e89d688bb2c7422e480d955a2032183ca39160a0c1a3e4caad0f91166e556859a82b728e40ad46cf94722c14367448794722c1424346ad94721ab24b3ca39160a276220cca39160a10621adca3906b50c0651c83008bbf2c142ef4463960a28e4231400b960a002c58a8b288ac72c742b1457d963a15f2440caad17f51cee5828b108cdb2c1458745c5955a2ff203bc08d00ee1dca262c8e30e7622044b384c48aaf17142f745178a0a23ba020c66d0a2e155a016c0410059230636a88c096c704341f24b618ff2261208dc11b07c92d6e202898896af17745954b53825a270a5a8cb4b16321af25a7c51d11c92d1e2c4827711092d163fa87da8af7162443f86768aeb15ec2ba47438e86108259ec03d16792cfe1ee87f107052cf60868b37892605fa599c10f15812cc62f9898c870b0abc1c24a1791be1fd450b4b2f81aa0ae2534c7190d1e21ea22cc0a900c629a21ecc3d908b12b4e13b8ad2820f047408383e4963f045c560494d97a225345e94b1d99a21444669473796761cda58dc4dd11ce13cc4c885f2960f1b6c11588e0847308e411a82b889ab071c26a4125821a0492582cb0503922c1a4fbc8e1165a2ce44fb495991ce2564266491d885a24742144b1780c20ae2589ca4918fd223647385070cc505760ae888c961b1d3420f407381320cdc0394915871224541c54b0b9682089c5a14b0984c6094212bc26302b214bc12b4af787862bda466c7f711992c0e51c88df14ba269c1ad445194721142580cb23166a2af257fc88b17b5244624489108027004c15a495992b2134a57ec3f109a92bde472829b1409281e0188a0695eb0ae414c854095e723740738ad0943b143c50e4aeb80c62b4251aca350a3a2bac15c4aed872a02443c24aeb8c560b2201dc03b05712ba604d876a95cf10845a48b5895c70ccc15a4ae1866a0e1a56fc99d14f91dae3b58380952f184c1c3476b929e0e0a0c1c8dd0d2e145430d8a970062060a1f0c3e10ed5278646e89e101890e1e28e89a9070e024415c4adb821a10924abc129020910865b28420883f2d9420f445596ca11523dfcb650f7d10065b28400884713bc08b842312ae10920c1cad9056a04340c143a987520eb41c046338c66073c4704ad9856a043456a4ad78a1e024c1c24ad5907a18ac2aa42a185420a2205bc2b10e6202dc21c4ad391c61fd44424a6d813629b2568c8dd006e20ba567c33911c9022e1c5808b07012b3646f805111a12b2608b88f700fe07aa0e5c1cb035216245524ac7822a1134215467b969a1cdc3a2867a958b237c02880e09587137c2808347038e1362560c4ef03d520ae434882b080a1092491c3c311c90a1e470828712da248a55fc5890e360a0a55ec5dd16912aee4ce894085d72f8c5f282eb06452ae62eb840e956f001415d4a0f8d32283a55ac081018d084e4708263042602d410749c193821294559c0b708851fce3f9869a8437086c0f7421f843e0864478470f811e07b233fc6ff0e1e1bf2318cbe30c4e2f92308c6110daa19fc3184ab191c612bc028830a8de3237407286f0955f1744529453b895e14ea3fec09b07aa0e021aec7fd06ba24ac572435d86ba2bf2495caef15e224ac56e4aad97ee2fd419c88e4946717ec30082ba9337021c0f5892d925a07a23b6c76910621db24b9c3b9146521761338257049e06ec42e43b187620ef41d988f0897f237425f82b485470a8c144453b8a0614ea2e7c15d1335172e2e585cf056d067e0d1819f11e101ae15c821d010a25cc052806b01710ed646f83d507692aae1e084af05622aa64ab843a8b7716ec1274aa791ee0932552c3090ce51b962c486e48b17099c13086ca80a7162c02988de95470ce447246e58e3e1b92529c7a70fe21f5a49acb41046a2d0a276c4ed0a691ede1ee87f10a3a1e1226ac8e709be13523d5c7b70f562d045a18b39165a24d45954a0186720cc43eb48ff838e095a474c5cb0b9e0d5a3c3c10f0f0d1fce52d8a3906011e865f187a117c912d647f88e0892b12d424a4473896a1fca210c42108e5106e20d8afc8ffb0d7457f449594021ff2247c48f11d212545e749c9891e2f2a445c48f1791128661b84a0896312c444588e2933f29141278269133d220644088e291eb008447a433b8eae0ad43a88a52855b0b5c19d82ac908b23942778844801321f40044155820e055231bc6371391033e01280cf105d2a8643c887f11c60ac4258843891af0f4446b48a38c92228a0dfc3370d4606fc04c88e0837f1a8c470807f037d2a7e1f582af10b12a76281872e949f23741dc85148027003400942078096081a513c7a9144d1a462bb8a4e87e70fcc19982930d211a4e34985a30b5216824eec9dd11c10a461f58345055e0a42359c1190d652a6e13387190a6d2a6619883d105620e2254bc8dd01ca145240cc81911b92a5646f808f01b92a4e19889a09523099c13186c78d8e2382547c8c50be50ff61fe83ff0569) (ReplayFast.packedGroup 6 0x239449d83648cf72c844fb8b3b0cf52fe647187ed0e8e1dea051c0ab01460d925fbc2b7133a220a5fac333055e1e0a05cc3950122039405c4b7f8b1225c2231c52f0be51086228811915ca2be4591846308420c1a50ec2af14392a061dc8a80959b237c1eb8acc890f121c5bf4b1d91be039458e4be380f62f8a5f9c299108d2fc646f8a5d134e1ab24a5c3e70c562442189c8e3061a252c189407f80fe1dca5f6cacf06621e025f5c88f12d62c5a5b0caa307220daa5abc51d06d5279605980d10421258e24889628e87149429588f083cb0794126445b8e46116a2efc1bb13c90c1e228811915ca2be434d85df16c22c64243830716ae1d0a4e6c48913991d7e4fc875e97d324d458847978da61e5c1f14be78ba6246a5f2c62b054e110a290c115089a109a275c4850a4213aa5f1c11703d50c8e196832297c302740f6472584d21c92534c12b11c1246e38c891a868b174c5344289868a0a225efcb9d11b92f662cd87ca843b0874192821e84d7053c423819a84b7096c1354bd58da61b32547c8e70d462a3a065c0cb03d12f3e15c831b179b012418b4bcb8fe2174c3eb496f98f2159c4b7445b859a23ca119c23704660ae2165c45b059502de28080b6977f237c0288271177d2f2607582c6948f048452344ff8242066a040c08101890f6627f83d88dcf1c64373470f91be03943874bc38242113449c4bbf91be0f6c55e4bbd8ba62d124c8c5f313212a5646f80e515292d265a48454956f1b8455b8238973f222c5cf4bbb807a0eec060425f942a23c412f80e2977316dc3654b0391ba292c5814bb78036006400e8942976b2fb42e247c98f921b3c3a28b0c85130b5c1444ba3922627c64f587be8eeb238c46f85d30b122b4a2b9c5870ae61d743ba48c985d60b0c31843b387661b623f7c489022e27c23b1cba3184d1c863f788c90e421d8a5d9c869176321543258356975f23dc1264bad91ee093246ac8d512e110be244811709de10ba5d5c0970f092ab62fd85c889d713ac55644818b5616421e6c48107992ea604880de87930ecc1e449ed91c61d1c3fc89ec96ff1d0c5bf8306974f162413b41ab83560ae22ecc5d30bb1128661284a0914b0cd44524ad391c6237c38d87f515a52e6638d8b98974b05642dd4b8393922f6a2b6cb830c6107660ec856c94cb238430a86d514c916064718505119e1604477496d92da16422b5c1c70ad52dc65b888de97472dec60b456b866a15aa116c22d057529962c8896d114d28ce532838a92b729c45198a6e899f256c2674ba186021a6a5cfcbdb16f72fb439d4347868e2dea5cec03d077602fa392c6e90e492e3e53880fb14dd2dee28084cc96e3025c06f4b6196322c8435b8b7a96bf28540614b319832309a564c0450c55232e04d890683672bbc0d98af08f932c642438b0d16ae232a3dfcb7115dd005607b8536801b00540068ac88f0f0fb40e18786891f1efc24744018802123a3e0c7bf0f81158e20087c08903158c24045c58b8a1f2257dc5c518111cee2e28c068837106c39d435d86ba1cea22acb5f08a919b657d866c82671fd40994b299652237a04fc09f11cd095e0e9825695872d844714a9f9662239a507c3e9158523d62e98a0e919b0e54287833107a2024c158838c8e53007c47a46ab8042007435543ff87ce053c244898883af0fe40eb43eb8e522332156c3eb055905561ff815494230ccc54f4421884228423a6c03701ce0684022806c883f1d3420f4b1591be285406e4b1194e229bc58880f292cf05340a482b49197259c20f461f91c2232c38b861e96031c5c48dc68f0df9083e10780710429137e5a4874288432e3c5804307860e1082106c20d16290c0e26f891a85ff0bfc18180d89737177c35b474d8d9e17743a64b998b0619ca5cbc8e1119616dc38f861f8c3e1b1a4b0c96109412e56579851c972718ac21e488197d622025c8c4c7120d1176524845c967b054c59e4a398c9228e25c7cb7f16912e360a5860712852e2e22c84c705521e0a5c4c2a905712e1e47187f513092e162828a7883971c7c0e54b6b94e229bc5b580f2869b0f6c1a6442d885a24642134125829204925c1c2c505d52e0646086cc96db2db446f4b7f8e8a2cb2588c00514651d063a088de957b2c4446f41d78292075a4acc8e703a614c44ac4741813609c406c422b957a2382113cb4116861bac11582270e812b0e2988ac296fb2f5c5b74b7b942217745a448b5916a237a5bcc0310569072e30c81ca96cf0f545b34b7786620bdc3c24b37807a2cda26ac4d511cd06660cc8adc81eb03d40784b7585ba273a01ac49300692d765ae845495f32be4336498b90aa262a5b9c15312ad042e47b810a869b0d345b3409f89c2027a5b8c27515e12dbe5f4888096db09c42094b6b858a28ca5b4c071015628da3b2c03f007a1d92164c31905912d9e04b838096cb177c5914b59905621523cec71b15151cf62ef86bc8afb2f8c5f287a10f3a23ca25cc4b90e7a15f25a8cbe911023012262caef15e206dc16184c494232c8c5958a65166a2d421c5cb5908410aae2ef8b231669022e1c5808b1421084e04d821285130aac1444b29812e036258ec091120d19962e582b70b0a0d2a0ebc1d7024901063328040962b28540f64b1181360362099c8df07ba1fb406e84c708b204ca587c05301c104ce0998382960f)))) (q (q (ReplayFast.packedGroup 6 0x238c02b887f050e01d2078c5d311bd01d61fd84dd122e122428982c311c621fc02a87ed0b01015e2ea85d70cad015602a85d70baa195a02ac05511ba174c46f891709120f9c508861300ea0cdc17380f105ca0d442898adb01ca015c15a407580aa284424483e70c26174c46f80750bae1754611407591ba0f9c2978501183e210426386e900af00c44174055922e174c46f85d708d630841f386130a3a01542978501066a307c420857917ea24a40ee836080ab30841f3846b04ca174c1a388dd0bae245c23d879700aa0404211405591ce184c46f88dd00aa184c46f82e7066e2b3c46e88df01e20b941df8351085a240c02b4055884624fc14c80550a2624a41b0823f012201d2611c8e706ad0d8646e84c7057220bc57680270e960ad4160854c85cf0a641a7892885cb23744e380c301ca2b6202bc6130a3a144c1b0874b1449015630988dd11be24fc14c829b0a26131c048882f01c207b4013805505ca015c1734c218bae175432b4c1f8a020cd44d443478ba6237c1ea8331068e0b8c170891709120f9c4078aed0c262b6428e8baa922f245c5684c1d877224a2289c61312590ce627984dd151d099646e851307ce129c4b482650672174c2ea85d711be09a460e850118230d5c473433991ca008400c85d311be2c743a5892884cb304447283390af209942eb8356983b0f9c253896911be181c52384c7008b01140704c118bae175429788e706ad302627882a9132923fe47386e9099d0d1e1a388e68e9f0f7c3a745138ba6144c297815911be09a447f434787f614bc17082e30dd20d1a5ffcc0906cd06760ce81130311144e2ea85d711ce144a506ca0d056915fe47187910afd25fe1f3897e960b237c1318b049777140c1f48a72974b03dc1264b9d91ee09525bfc4b10ef52d3e506833a897712ec2dc8c2496770cc44d14abd9402210a4ffc1c90d3209ea2efc5df124e27fa269c8e7101d133e47384cf09a52ade1f4892c94ef1f743f2892893070ac41ed838c925b0ae4315892c92f304b409586c489ab239c1f8852f09a925b6029898292b709c4028819a92b31224309492991ba131c5ff82b88b4f153447345a3822606740c245a18b46169c2d0482d856220b2489c01f00322a8c5a78a368ccb1a8c51c464383f607e44d3895b11bd18862ee891311c1121e15b85830c85108629786208837106c577835d073e2b2c4948af0860f121c18344198dbe19920afc41908410046008815e919710646084085810a2392373cbbb11b91b2637388de8b272e7446e456b8ad6239a1a3c34711cd1336473859309990d0e36488e083b30d0c0ec40b9810602e21e7c7b1079d218e470896d0d991d7e16e88628dc71b8c55b45cf85be173a1ccc399183d197653b88e28a0f007400c81b688bb008c00f81b6832b04b40ca8678874f31b422e43a19196237a1a4c03f017d05563ef87e10e4504a6287860681fb2374283875f0e36174c07e82db11c61fd42c4812901fa0b841d7834911b904a613b8a170cba239417182e111f60e9c1d083ab00e620d447187f511ca1624448881d12b212c4443850f07ce04a40aa8b3a92b327542a982c505661ef43fec51d12291d7e46e88df01fa0b841d7834986921d7a283c81901f90c2e2158979030903f61d583af01fa141c3fe830b104a209c4ce890f11c621fc3fa8a790b76193442a87590eba1f7c3d889ae921f0b5c16e88fb05ae23f407b8956913f219c31c88548a0f239c28389588ffb0ebc07e88df03762c2207ec3af0756101407e840506160e9c1d083ab1036143c3fe8a730562227c17888dd11ca251451a80370c35227e47e82dd107a206c41647fd8c92203c471887f104a209c42a8a450ffa1e9c3f687df0ac2014c2c48abd11be243c44f47fd90d22914471850f0ffa0acc5c388df04c6237c28783b5152e23923fec3810ffa027446f871b16fd0c2e1a488dc80b30c5402c830a876b237c04d83b48e0f045c24987068bcf0b142f349919322239a317c4ef052618ba542c357057a2a12490c443124210fa40cc533174918f6077881889db0fc431e448b891613b2496c299085910be08b84ef125a2c7a1cdc3e7057218ac14c842e873330841cc839a92f301744bc40f591ca0a6c42240f1810618ac48e40ef81e203d4077862a90332b4440c862a983705cc05f4c1981ca20624e6c3e70a660b6c4e6451791c621fc28b4ab18526109a526c4c7044a28524c7c98f10a902160428947872a0d9a2fac07d149917a647184af00a2251c55840ed8bd203b42fa4c1587ba0f443eb4b8591ce1e9c547898c83b301f40ec453b854e14ea559c3dd07aa1f6a4eacb8511c51a9e5598438879f1a9c4ea40dd91be03ac1e780dc97cb2f9415c45418562270214bc2b9052e1502608c421071530364f581b6948f0ae43158a4685db0a541764c0b8fca1f62604c9510a392d86472829916c1012e46f82b5009603822ffc0650bfd087e18f821e980f23744b58c068c9f1e7c32786510a99301e263882e980723740ce8847098e2ffe04180c28db30efc36c4bfd89122b6a5d4c8df01ca2ea25fdc07d01852cee09b82b89643025c3b947298e52088c11488f08c5f045c3174947928e0c32544c0fb142a17b23cbc3c512c51e5642a898e87c71e5c3ca83e2947f23741e18a2282bf057c544493b8fb623740418a3e86cb) (q (ReplayFast.packedGroup 6 0x177459a8b488f5b237c2e987ac86030c0457c866d12562e824e4cc3f15ca19b43e28acb174125b62fe8b650ea62b2a200c6b7110e1eac411840082b730fc0ad473b97de1cea48acbef15f517165f785c4911727245ee47c391161f0a484c88b17b911565a5845487172d2c1c5441b88362c9247dc41b164d002e20d800a86bb0d74592488786ba2c9a35bc35d00151ace48486b68bfb2424591445188a21aca08cc45102310c0618086b2890f245444341ab877217f20c0c14b030105de07b88fa82c305dc0d54145828a058216ac2d512d90c1e2e5848682bf057c18348b38f4e2b822f3c2db160d059e3d385e682130fd40b3810883df17340f748938662224a164c7a7059113ee19a84fa8edf306446e474f84da1d3a1fcc8b30edd015e1fc805695fb2bf447345f5866e17d2489c7a71225312e40788e69073206c4734105829204122abc55711bd0a5615282948d4316c435088388f5b1eb446f4c498fc21f6a623c8e310fe29e2200cb5d08013116202880f0e01310e4708b2d0bba1ed2620c2bf06ad30fe1808118987b04ac555482391c22cac3a28ad290431c0c347885110462914410419d892606722e1c8df14ba269c0ad43a78e2e170a082c127020908be63687d30b2e08bc1d34c3b896211c442a4bf391ba20dc0614a2f810e28ba56dc10d02922b6c5f98184987304b45b14c339866239261bc5a3098d30d62d787b9119d30ce1c88a4296db18bc4df82b486c71da43b3829d06c5224e1dc88928e13237c0288b6c8427238446f809b04c6084c09a40078e12001a387c8df04c61c3a5fdc8dd0042007c263882e96af239419a8b568cb3140432c46ff97f6237237ec68f0dfe1bf257bcaf711c12b060438ac09103238c190831489b314bc1fd84d890172dbc440894d101503d647283c301e930c625784088c83238438f86190c8130b646f85cd0b6223525efc8dd00f62f7a4f3c07d13cd30ae1fd852f184530a61708a10984b048c226843c91f723ec4ab82b49847071c4ee4c218a6609324e1c3fd138518ee043863a960f14cc50f46e1904e209458342218dc2088447049dd866a277218ecbd311c61f0c3e3831d11152fae47e805881c7039c02380e297b707140e18011856a1d5c01880108813238c1e884089773039c01b80c6945b03d4502829d14592df64628bb896b7053c2448b5a969b0ad415f83568a8b052c2a24ab581ca2ad2567c64b1355179e56785e712292b865678389072a2392564c1590b75221e1c48783013a144436247c595ba1d4c59b44a391be112c22684c707aa03845128ac8892f125c25188f08d7b1fd44fe45a187ba1fd406c41ef8f621682064c111019207ba343c6870d79179e1c888e48117022c22143998bce0e62097c12f02020d8a3a5c74b01851f0e3e187c5129a2f6a118c50115c1077e118803703bd1b9644386e48d37114434d4b39853a109220ec417083a06124adc4b110f221fc09b88e3108e256a4f5c0e50122038a425c023003a2d5c472422b84560e2a0efcb4113d6077c4254b3795ca2be2109c21311c129b61f68108912703f444448518e2e224a14ac023003a0a521dec0210046007426e8ab6835f21440be81af0af503b646e80ed01850ece1de83b28d7f237c1ea8a6c8cf303045118bea8cef19dc35f8678962f21fc42a4b0b91ce14041f484d695ef1c7c2db86c695a72ce45a648ff91ce0cf426e82ad11fd2afe4738501066a1342308c6150c212a7e4718bd10e6a2df2509c8e703a6284a386c87f151506ae1c881b503551bf638686fc94bf2a8c19a8a9e8bfb1f942fe88748ffb0cc43fe42c98126244a14ac51d052a0b224eec50114bd16562ca88e6914b229447343238dfe0c8a105c511025a082c4ee4a39809206840cd40c9819203440c24a1391ce140c266469f8d3e28e24e5c8e317a60bac3e349878fb6261c3ec4947901e239a48bc11700b9086e08a821a916f045c59b436591ca14741b248a9915222dc2f947ad91c616245694711872e116a377c335122d0d86433836089f7137427d41098212284a2d9c7ad0b65157641383570aba16ca2b8cc6d14910a261498288854323941988570851b0a34150462989e62492191c7110819046e084811a854f238c15c8323054e18a2116cabf04590f9604e809b11be1c6c2e988d484eb2bc45778b4116860f943778274922f239426e89b284ef2394041894683030ae442380370301091613b853f048a0aea001c00316190e8e1d187e50f01000e1f2800290eb26743ed484191ba006400e803717d62b42245c3c50915202630985130f2f008449446fb95ee239237cc8df0ff21b2237ac4a507f61cc227dc50109f5165628085948dd7237c2e987f504ed09e646f858904f110d61dc84348c2f049c2a845ef91ee09322bcc2bd11ed10a6473880880071d1437588e100062c2c15c43d981a62c5a017c8e310ea185c2e3802e86c318fc4c7434791be16dc3f887190ba617ba173c8df0b121fe438f85b70bd50b964fe835682c305dc0b0874907b10b660ab85ba850f04341f6842881e323941dc89ee80eb099c38b824e80af076c5b140558bae015447385d506ad015646e805504ae174c46f405581e2245c02a85cf0baa175c32b83fb0a5e05644ac848909ba272c289835705b2008447f892906820d3c56d405580aa099437c86f50df6) (ReplayFast.packedGroup 6 0x223c33c8af5171a0aa427184e90a1228d4197819e8d5f1abc36545c3966a17f44318b648097012c2a588e28097012c46f88dd11ca0cc415187870d2e296446d404b91ca16e46078bd111c21d145958a4b02321adc3da88dd0b86297460c888710461fdc5e087c111c61cd43e38c010b361f2c46f89a7159617f459a8b4915fe2dec60b8c27185e2a3424a8c950ace09a4022880f18da29244eb8cbf07d213740e381050bea045c3368a630c922c5c15a804b014e269449847f78df623721f7c3ef10351bae42b888e87df0fbc33886ea8f8b07ec4ab8b6a87df0fbc324814b11ba23941dc8331176e1cb427789b28e830aa4225843a87df0fbc47a874110350c8e34c83228efb1fac624474187de1d043d8858306ad1d061f785d30d321e7c471874111c21c640a58649081a1bf438288e511ba12bc5db87d713721fdc3f586ef0e3a217c33888548e83143c61e466980fa03c21f7c8df0cd20f6c47183ef0f62161c1ab466980a61d041f786990cd222544698b0687df206c1f786710dd50fbe0a5869911be237447283ef0662123c32487c48e5b168c4348405096625a21f7c14b07dd123e4728299135218a442543ef87de0f743eb86030bae0d5a1f7ca5d187e2b2c180888711be23744d38a4b0bfa1cdc35b87ab00a61d045958b3511c21d145a4848f185e23942dc8c010ace1a6464a8c0f175219243e2801d0046255c1548c1f146a32fc6258c6d0efa112c24983ef0c0e1cb4492477d97821f0c2cd87cb0b2e275c5248a8d184e305c5bd8aff04d22f4c5e880d90efa0bd404b850d139e284456c4965968608845a04957804600840df41cd839a078431841fb83f60804318494d91ca0cc41c88c0905411bbe47283e9016e1bba3e2c8df00a619c442a8869186e1f1209bc5f307ce144409b49498e6a2dea495c4cd11ce203a48ac8e7101d244e2668c4a9213237c4b484c70f890fe63f183f891170cd428e8a369103274415c44818dae1202266c1c70999218e22e8b10899b239428084cc907f175459244cd880a203c266480b9862238a3f4c54d0fb11bde1f486f68f8b237c13480e0805f2384461802e8f472e6c26d4773901630123b8cae518311d4636988628e77074c41f44f5965a13d447044ed96ca2b8216dc2db0a5a13b2384c13d08591bde19e84dd12ed1bce5b789148dd718fc4338854815302a41b4468397862f9227ecb8309f902665e2809889eb2d9427a467396ca2e6a1fbc50f18790a261fb82888133222c04c463b93ce0ad231ac7710fb517a647182b107b617a22cfc8df011e03942cf45718fca0ee43ee450d90d221520aec2b502ba26fa27ecb7b12f61cea27acb3509b7177457344ab89fa13d4478408191ba03940404499958e2bd2233c0870fd10e3628e83310719117e24485a28853129c4bf442190ee2fe2209c5d307721f945a2421f91c6129410f43f581f22372036c1a1009201b21d1c823163219ea189cbc512110c4646f826915890bae19a8420859718ac15c82a912410a9646f83d517210a8e62688e4849307744fc424382ca2622112cbc708cd035619b8ae281970354065421d835a0b2a10dc50d0e9d086646e8a15105d070615a84c1054506fe1758a7a82cf11340b3416988a21f145654167824610ea08dc2b10a1e0f6c574410f95ba272204ccb7b0e7625345eb407f8ae2275a035c31112920c32012c8e5013209241218025038201ac03f833a80d7026429789270492009446f83db013601ac1fa811b11ce01e446e8b05054a043c0b38b1a821f0264493824907ea046c01288df013614bc46e8b05053201e42148bfc80d7009404c82430826014c38481c107e614bc4738249124e01e437986f7037e0ad43a8810f025a21e43394025804a0264124892712ae2d3c46e402591ba0264124822505be05a4277821b00d60a9400289cd0ba6249c291852900f218ec5b089bf010e07c410c8025054a0b7c2e984ab009e30cc3d18a00804b1c6c31a821d00a6013401284db0d0630543758313010e12644dd80be86270e8c515421d85be148c2948c150fae1fd43d18313093208721d1c8810439089646e80990a5e239c49388f5137d070646f804d0825026603c81c1103501fe04c833700fd0746112845f12c901e646e807911c905a60b4804280f3074415883e7173201e431584a5105a0fcc03989f900860cea0e8c4a507ce20b43ab88dd00e6239203cc093003212941f3882d0a1e0ac461288e507e614740e888e507ce143c1f98093094a20b403c82b50eae2c2c489848913f211fc1d188dd0106271a0e8c8df07b6260c19b82b5009a2ea446e40798126239403c833703a21dca1f8c52f07e211fa0e0c8e703822bf2336c8e509de0ccc149836b0a421472022c8df01ce0112307c33111c911462288af90cda24ac34d42978c1e0a5a21ac087086931465cd8ae70716313e2ee8b22989b0ee44224c19834a2be23efc7eb0fc21f7a5f7c1a50e79220647182a51101266e277899a97bb239419889b297331294490434d8a020ac41a646478c8e2e62329c8e70a02027a10fc2b107b6194a10ec21f04392d2e44389f68ca7238c3ab86530569284e473852f14252c9e1ee87ed046110460288410964b1fb43d487d696472cac39e4b0791c21c5c3624afb87ba0f543eb426b894e09aa49ec42b127a109a570c8e1165a))) (q (ReplayFast.packedGroup 6 0x23c52a816511cd023e10a8165042a237c138820f00a204ac253800511ce1a6445787a7026e09ac04783db01b1085600288e1170a14bc266420f841e175c2ea8656841f0014471840f11ce14bc489412591be1fc43388125041e2cbc10a42ed86320bb210dc44108a603ca0b2c52f0e75049646f85d30d9104160e783ed0249012e0ed8104800b012c1f38004804b188c13e400591ca2c2c407800504ca012a002c04b000a0094471816511ba0d8410d804b094e25a4002850f11ba059422b88f517190d863fa88e5082228044a2421b88ae206a0b2c8e50096001446f821b04c2026c46e80dd008a0d8424f848502c9086e254821a890b121427483c50a69127e40d845686c3115c46e804b000a237c130804501360374294852310360596094850f0256291c24f8083072a1ca2002c457000a17542eb8356800b001438184570d3221444704011853a109a002c04b11ba059429f8649094e239426a8bb708be115c132869906c20014470871911ca0fcc5ed8010800b238c20887f50f3e28043d78945000a209a1b0c04b02ca23745db845f04ca23941b0839a8ad30f6c02889ea8a7f115c40d4011820a129c1f98011066e1e242fc809d17ca25fc288897886c3237c58e83610edd1356025848911ca0594299833111ba117c1dc8945176e03c403e8c2907fe0b8c56c44a38dd213ea22bc4d5009511060798457171d10c60058c4288231f941dc855887ef2f044718bd10e6a2e7a1f7c31f0571022e15c82a901150f7e47284f1137226ca1e1c88710450e865e28a9e86c31f94559428d8822237a144c8e5066a1374619895484531fac3f087da8447008400f8019183a23720ebc48d1429065e3248568829b2f444718b831291012e0258b0b11c901fe0498395146d012e40d807f07ee012a0a4c75f0512075c42d8a0c826b14c437b407f9036238c2a588e511ba01fc19883b9128a012c324880f032e2374472807f077204d40a68149044612c4202846d0c260ae401b84bf01fa2842111c8dd0c92012c0cb813502920534472807f0772143c0958405120a110443784be832f04a4202407f91ba238c03f88e50096193c3cf8413154625140cb81290809065e0a581358e5a250a03fc07f0c7e237c025850f02560fbc4338825096610144138a450e8225a4441854d15f6237426383a080ff0d843d787b10dbe012c4728aa307de101428788df13522374095849f00fe065c46f827111ba011404d82b9026a0a3405c822304520f7c4dd43618c92239402583ef080a237446f809b04e204a403f8361032f1cb40cb896886c3237446f84c7051a241c485874a851b237446f8045125101fe46f8271008a04a404d850f11c6167c2d082b9184a25a41598b7e809701fc1b0807f11c20d1446f804b00a201fc13483db11ba036404884af0c7e0fbc34c80450c560a3415884af06f2110c202428d904a10144138909091e2914441854c84bf0fb430b419d8c922c0203fc81b0096237403f819d02960ac425788e10d322edc4728331077225143158405104e209447486050aa2001410586de833b0f4446f8acd163a09a43078097051901fe03f88df0ba6238438c8a5b11ba052c0258c2f07862f4c2578acb073e292c228888710461d1459586b70f6a0fbc34c8c95181e159c5db88e5180216e43be880f18da1014413882512d206745e087c1086225a446f85d311c21c6446e86990ca21b7c2a687e9136e021c4b98bf3103a097a218cbe706461c140028a7f0bfa2cd45a4831d15fe166c3e5859708621bbc41b8a6a886332fc4eb8a49151a309c60b8b7b0f4223242af88a6800b25a40a58bb711c21c643158b8d0aa2144410580050aea0ada12fc601171a1444002407f91ba012c02883db04d227ac1e182b1095e0c340a588e10d322edc31588e50946245403f8719080a14644b484430aa224b44aa85110a1225e4274831f0642027412f407f91ba238402583c3095e01441ed826913d6052c5db862b0946245463685e911ca16e4600874516562b2c1cf86b70f6a292c228888710462f043e089a7185e2f4c6078a5d11a217f404e8b3516920c7457f859b0f96165c03f87170c9210c4546872d11921d8a251c3e90e6101fe2b38c95197e245403f43c38946237447283b906620f0c46f814b00960ac425788e1176e2514315840512d2110c2a880f1146a082c093807d05ea2a12002c96902962edc470862b12aa1544002812d1701128e47083c311be1c640a5804b07de193c5de879f0fea174c3f28aa311ca25c429f8891013a2074158872d0a3a28d417c8784878723740a5804b00a20f6c13483c30ebe27ac4728af30c9221fc407885510d20ab4396866915b10a363af84af094620f42a88969024e255447e828d05690f0e1e1864f177a1af458b83570ec226aa1e1c8dd00962394579826907b6014415884af1752101440789690a322f944aa892d146a1424274832111690cbe09684868347284415a404b8096206a076cb671079012e470804b068a2394470804b11ba238c1f7814b080a209c41288e9176e068c19788dd11ca0ee447488250e32238c36f85b111ba1fd404380ec865f1cb404380f0834723740a58bb711ca193c3cf86bd0fea104c3968aa3083225144d98b8d007e138c27485090182223c0d18a88833b23740a58bb7078600f451f8493033a) (q (ReplayFast.packedGroup 6 0x22644128897104e26e456f899d07be3054024830d010e017a0c0c8e50a02071c27d85310cc602a447187f513fa2264092835682cb105c5ab414f880e0aea0a4c04900be0c3209bc8fd143d04d664a86ba825323844ce8a9b0c3a1b1a092c5d10fad0416137858517ed036e55783568153001430688de811f219c3ca40698b2e14ea025c493052d001600280db07d2196a002c0db0cb600140b28104800b001409287f10ba6239406d865b09ba254c02580690096239406d865b12a60ee40544069872a24ea025c08f0252239400280db0cb61374092895300d2012c5e587a90f4a1b7c4c788690296168c0c0404b91ca036c32d804b02920412092c105177e012a082c0db000a2e5c06d881b0252012c46f808f11ce041424485cf024a239426e802100d22b6c1a0412581b629d409488df11ce012c08282db11ca00144c387e5024a00642d04125829e117c2448180820b239402588e709ba0414094814b01b6168c4348649131d0416082801d05322d5a082c8df00a2036c00284c70c3e02742e0406991ca0a64220404b81b600144f680db1036237c08280db000a0494473813511ca023c09489590912053c25383bd11c61d1c3f688770eee012c02a852f03020fc431a895300d2163a09ac12911ca023c1f6410581b6001447187470fda21dc3bb8125020a023c47288e709ba237c09483b902962edc29f4105820a238c41f86510bc9041653a898f0eb218d206dc405020a1d5447280db0252041400281350f4e26e425785d304e20cf43774135820a04d43aa88e0826b04a404788e511ce0ef426e8105000a036c2e9868f0e3216dc0a5813512a6261c26887e509961b6c0a380a9128504d6473875f0a6223fa082c129020a006400d801d12a9041600280db0ba604dc3d3813504e2238c3cf87f111ca0f1c08283190c56143c30282b315850c6647280830152271c26040a981522392138c69911c2231438c85b7151e1b2c41288270d6a1ac413886510ab904d6094833d11ca036c09b80050f4e238c3cf813506310cf60a58bb68633239419e808f09ba04dc34c800501b6238446287190b6e1b2c21086db028e24b209bc8e311ca036c20988e7026e1374002831911c6036c3a68793188d0c6618c88e10a06254c268431991220d1a09bc8e3026e2394047895911ca036c209808f11ce0ef44948318826f04dc18c88e28153020c05480c28633239406d88e709ba00142e989530632140c268413791c6239447384dd11ca036c209808f0a7d036e202813711be0dec1ed88df01ce036a1bdc8e506fa00143d3837b12e6175c2ea835686f704dc1be8699000a1e9c46f88e5011e1684229851109e20dec29645a1803e1e5a296c051095e24b4011826909fd0dee404891902de1dbc399862b00fa2ac44b3413786fa237c47288e306f614b42d081368a5b239446f85a106fa14b446f413791be00143d387ed011e23941e3869912b212242538005101224a4279833914d204da2d0c0e715a114b604788e511c600143f687a7078e13bc002869911c614b425888090c920632296c7a70fda167c315852d0a7d167e00f8021044629da29fc80910d2192458b452d867213c447085110e5d0dee094808f11ca0ef41bd8019003625521bdc00506fa1e9c46f88e30fda04a404788e5077a13741e3852d0962300c4948809022611340c6814b15621944447837b00621c92296c7a711c61fb447283bd078e25a449444ff908e13fc15c43ed92b212240a783bd09ba14b41f6898886fb2c2c47241298a7e23d4094437b8c060d5a094c12906f6098446f805107b6026c06c437b8a7e0dec41088e086f7237c09482690ad2237c13480450b42001409488df00a209a41f3859f08a509964b489b2825314fc40d85a111c614fc00287a70fda0f9c1bd812904ca1f5a094c4a702510dee29f800511c623942e58331157220fc1ab437591be0df41ba837b0c0e25a45c845cb8a7e206c46f82690b42238429f80050f4e239419c88e30fda0f1c1f384a70b7f25a402289b28b4314fc34c863f10ce21544128827148a19bc43d459f91be0f6c1bf80d88aeb069459b45538b2e2a3429a415b834a056a22cc62b061a10fc09082b908b2290a29fcb0b11c914ee129853a825325a4094453b8ffe2a342548b13079a323435d84808a6b2924400450d982e1f9a27ec6b70f69002e00587b489ab1adc3d544cd80161eaa254ccbf1009127e65f85be890332fc36e429f8fae0a7c3ec4137932204da085cbff11c9003e007810a88cf1204470418d891214320b0c46711c905460c68160828b05440a244858a46121210ec48d0439116e19f86b283df1a740f7405782a6015a22bc4fd02990cfe22885fc812b0cfc04a42a587ba2a5214dc37f08a508be65f8c95045e0fdc14d8493084504a646f809b02520a92145c28b08b5114e257868288831c24521442191ca0ee44a2441195e620221f6c4890772088c2638adb0dfe20d20adc15b15f10e862cd87d2811f023c4a3853112550c6647085890df109c62e5891a84d72f041d042158afe233a095c8e30ff2154a092c42111c5023e00283f9011e21844a388070c9210144088813162e262c52288e3096619bc335887310fa261c0a587e10fca23941078a9d0a7604ac281826103a628e4092876f12b5083e470868f0ea1023e4038005042a) (ReplayFast.packedGroup 6 0x140a582b100da10144078825104e25a428c8067029600bc473801d176e09c40c540678a3a019c010818b133a0d82033c62b0572114c4968a3504be0c7c190851109e613a417a82f905fa096c2788999142226f455182b50712019c12a40f9938e0352036c06911ca12bc01788e711c21a540a583b90ebe27341e881db00da1014412882712d20a2407c87b10f9a1f542a6810510ce09bc2bb834b0ade2152082cbb712aa18ac0e089ee81f30f4415884af129a06645e682b880db23941dc81db00d20ac425788e1000a052c01788e705ea0ebc4e988ed11be099c2028825104e25a44cf8a35176e00dc03680f9020a16c42ab406980d200bc473881a80d300bc60088e511c21d1459581e315960e7c27e8c7902162f44471800516aa159c39a8a1105322f042b187c70b3604c46178069005e239c407406998da01a4098829911c600bc47381e31596052c3d3840f080a2094413814d133d01a6228888710462d741fb8069192a1e1c0a58bb708be26fc1cd815d11ee035404687988263101447081e3005e238c472810b045e31b40028193192a0ee40ed8c010e6a2f443a28b2b15960e7c27e8b5505322f042b187c70b3616e40a58bb70ace31e40d2813111c2078c01788e711c62394085822f000a052c5db83b903b618ac198829914221a5446287a709e20a845ee82650a2610b437582c5028e12c4434829d007e00c436d87690f2230d42c58b9c8263303c3e58451110e208c5ae83f704a611cc3ff84a9079a120435d8c8d162612846098c0504d628cc5b2811709de04c44fd429990a6078e47181e3005e239c14c827111be29744d38a4b02b50a6663c85670532300447188e502161cd45e888e10e8a2cac01781e3023213f40028b550df62f042b187c70b3630bc169802f11ce203a169cc6d10ce221c4118b5d07ee01a464a83ff08d20f9c2428529022e021c2118555053a03bc0628bf30ec90a6647188e511c200bc47381e30d2a251c2a788c5080a1e9c3f284f104e2237c579880902f6186a138c6bd0209078e471810b032616620ccc8e5129a2bac15c41938a660ffa085c02f11ce042c40d41318296051c4b481e304aa15140cc87f28217101460088e5021611ec64a8c7917a2238c4708745165600bc473800516aa159c0988bc10e6a064c565839f09fa158c3e3859b04e230bc14c82710262064c565810b005e239c3d3814c8533203c636806907ee2d7422883c284e30ebc085422f805e239c407419391c6042c23d859880d3303c2dc8068826323940178707101e239a085c02f11c200144e988df0216239c47186bd0262303c47285b90df630045aa8a5b187e064c5658301110e208c5ae83f704a61d1459584fd1782158c5e887350f8e166c3e58c2f151a12545258c790296159c3ff822f005e239c407422f98da08bc589846b08be323424f83cd090218944b78c711406304c602826b14660cfc35580f2832700bc00289d311be042c47388e30d7a04164128827020a0d5a098c8e701b5042e202800511da042c01788e702962edc407866d0325042e002814b049a23941dc810b026226d2085c8e111c60014138814b049a23941dc810b000226d2138c00504e1064e0a58aa70062064a10ac8e30ff20852146c299140909a60438950808b12bc46f826900890606257896911be062c134860703020de4146429b8ba20d5a0c5c8df098e0c420a6c02f11ce203c6368827104a30045e8839f165623843a284fd000a2d545e0856311c61cd43e3859b11ca16e42b38c2f15be292c46f8a5d08a2269c19f88870e6e28cc5ae826b029a30143e98b310aa6237c13488e50b72159c63c802f185e2cc45468b13191a127c1e684810d76189464a896f08de31c45018c13181e0dd40c5429798e232344b7849f0c4a12041e640f1895e25a415883d111ca0ee40ed8059101618ac15c80f1009e070612f829900fa0702085c8e506620ee443384ef010e10d451683630f9a1f3c08582c512d21414259869304dd0a561548a3485130ac42578969179e112c14a427185a61dfa0edc8e506622512004c8bd0011075646f8a5d134e116a045c8e71035011647282b10a3225a446f83db0ad201440228ac5061a022c15c8459064214242748a14830300bc473875511c21a5446f8569008a0a3414d8180831700bc473869511ca1e9c3f688c5026e15c427885be8303237c022848f057104de4ce8a5280d31f2c0344129950e239a054c481079900be0178404813f0bcc163408f8e3e2352017c005005e14c4305826111ca052c58581d5011d00be002860b04c22394017877f0392076c0ee8137011f238401782b1095e2394280809f066a023c0a580a9176e137458588c303020a2428e83df13621ebc09489ad12750606090844d088900be471809f11ca02a4002860b04ce098447088770fea15fc5858695005d027e1f48181013e12f413884af0e6202dc28083c1000a24cc047814b04aa062c5db841d16ad027e0c089330a02027c4724271800a052c45081810a3e149c47282710db218f2138c0a90a0218141598b86830300140a5818104e21324126427191ca071c4ee418191ca14042b5416385be058a047c3e9011e206c0c0408f84e214bc0c08639011d09c645288e483030fa44728335038e140405484fb0cc614c40c08755095e0ac405b88e10d2a))))) (q (q (q (ReplayFast.packedGroup 6 0x23843a28b2b0016158c52d83d7021e0e8c5ae87c3181e237c5858c0117b2165c34a8567066a14041f484dd18660774585881a83bb31e43ff8165149607745658ba106022b9c04c8271151a2c4c1da837d079a0e3464589371406304c0b481c71846045c293851f14c62da40db87c914e203cc10d849d016d077631b889f15420d5c44b812d0839059626e83e90a020cd4158852f0dea12941f984d91382128c0ee824904d60fc40218164889729740878add17e2076a222c0830881076e0ed89c505550cee1f3895907e6122424283db0b9e2bcc5ca819f06762b64086876f144a15541df8902882f119c20b88b0888303945768bf317d90c0618088eb05550a2606f828901c110d64fc824c8853237c3fa8ba68577239c27081c7099d07960f28a071759027e17b83db06fe13dc50a89bb11e2027c06f41f991c21c7c45889d483c308040fc81e10e3e0aea210c1c70f351076470871f12bd0fd625288e10e3e08cc31888c9116214444e0423391c2229c3088511089e110a001cb51000605a210dca6f171e086c1fa84e704660e4c28d433d8d5a0cf216fc8e70f4e0b7a20bc51116a5104e04c83c28603296c18085c311bd0cf652d88df0e7a218c19e440f833e2b62204c7e513a1101e5fa82b486b72f445c1835a87ff024445943ed883613321f0c8fb09990f061e088fa87af0edc47d438b8ce6136c591838a870b2cb447085dd09f90d6e471873506e909d62cb8a8d015107ee202881b11ce074c4464169844a1dca054cb130a6a0e141da80a88007255c0fd800282b7099c38d8250823304640ad888713ee2cb41ad81db09da09d45a44135951a05a458989371916200c09a83d686c316e41b043df94fa22621ebc38d06fa0f3215dc8c10576185436843c796922e8c082405f9632017a1e1c2711519051e43c8146801f005c0a9800e878304642ba8050876f043c61f8770826b323c09a43b5991a04d21c6cc9509710e1664a84a886fb32542b2437b8b8a14321bacbb50f950d862e287d2867f0cfc39b434b96ca1cda1a4c34911b90046279883300210ca646c83e10eda21a441d405f8652017a1a3c0190b3d05162938144868300642d0408f811e237a19ecbef0d0d066e292819a839f073c5b940098ff600220a8c39502a10ca60ad896c828b09b40a2432190fa1c82118c501164e08c428e83db14761dea18ccb8907190ba6174891c862314bc2ca42fd95de2bc40d9866685f322a447342f58c622dea16fc8e7118a1a5412f42db8d0a19da0adc15b00a10b4e00f801b024210a214cc4930c250a5e471878f10e223ba14ac0f70085016e030805a85130274548426b85be09ac3ab4271981e16e4129426f84ce097417b848684d702bc4e1425f91ce097a132c8e7101d09862878093072a2b5c59f8a0084bf26342f9425b91ce0d5a117ca1d02ed07b65bd809912ae07ec26284f483c7239c40d41db867e2cd20e0c2fb005d059e46f83d70562143c064809b02ce0e320d5c48d05ed068e63c85670ffe01b20d0c7db17da26b20cfc3371755066e1db8962833323842d786d70685064e60785b912c1062e3df87c883031014407865282d3205c25d40778b722cc2034c4df0c4201a201ac117006a0a44078840b00ee0ad208fc8e104c206ec08f416396fa238202dc05b111d057e0a58186809f238c257804f05ba1022098c13111c10216472833109de021415082b8829b010c0d1414789622aa4550413b857e2ec209bc07103d904c63528640824f13bc436410b8c92217c439885481e3124c07841059692313c22a40f1838607141488a090569032646f8263076901b66368567052d01ae45f872a80d32c6456e84df13e2057a031c15909de12240648159022e245c533839a80bf017c03187a3138a116a033c8e3168e237a031c4db00bf2cac59a88e115ce2e8c6284051823205a2017c29505710016002802f04c2052c29c4045856a03541c2402f805e0114473881a808b01a4022801f0042062c01788e7104a00644728827133a203c2028051154615344a282bd03561edc03881170cda017a028c045003e01a4010818b0f0e014202fc8f714c501464728083137203e44a2404580d20ac403388e5095e00bc47380450a2210144128827112a114c0c080491372267460a830d010e017a022c8e1005e134c028806911ca0ac403384af11ce1a540a58405104a209c4b4851900c60074303892d146a142427484f1063e2a8c3d8854d033e011431b890d135d018e03484af080a25a403188e5029600bc47389430572062c01b806b0912058c530810d067618dc620406b91ce209c412899d0efa0b4447086950e3e0fac44f866b10e62f52031c06911ca019c01788e711c21a54035833107a20ab43af83b9056212bc288899515560e440938121056a0ae403e80370092018c063406b89a601b4202406380c601aa036c4af12d201b2028c06900ce00bc47388e10d2a251c4628051080a2094413806d0f4e04dc0c0406d85622394078806d05e6012451a406d91ca0ab43af83b9095e052c035806d034200dc192832900c6031c03e82b5024e043421f819b14c21124248825a80db239431582b9125a10fc09d84f1024e2a8c31d4051895e238400d8023028e1b6c036805111be16dc1a1406d91c2052c27f849b0685019e4728069095e00bc47388e10d2a) (q (ReplayFast.packedGroup 6 0x112c573895d0de609c45468b13076a0df41e6838d191624dc5018c1318022d420b4c0a9151a09c460083f682cb001c47188e110fe01b446f871f188e30b433a889d1616238c3fa85891762158444a8780828b226459387d681f3239c1f484e1157d01b60368b0b103501b6002800711c621fc39a8bd115ba23843a28b2b001616e46078bc1185e31e4037806d0c921c5c525877500a20f044d383a30f821f1c07c880f161503e663680f916160f9c52e844b16922bfc1ba8597016e2b2c4ac84891802059419a8501183e0bac11f8af3028a08c20b2c15915e60fdc1388a8d1626068c5018c1316a2257426f86cf11d61a5c317839b0846060c0ae82c3053a1f942828328828b131c58740b7913605a2036c0b7000a2384595800716aa01b44d38bd117822b7447183c110462d7457f8c2b01f231b461785b9181e1cd43a2800b0ac61f1c1ba859718f2292c2258ae712ba1bcc1388a8d1626068c5018c1318022d4207cc3e711c201bc00388e30e3e2e1c62387f5056619d43c9889d12b214445798b95005e1e0c5518346816f203c61588e680db001c471873517a22f040028add11c21d14595800b16aa158c3e38c790b72303c61788df14b6043c1eb8a4b07462d7457f837500da203c61588e680db31b458585670b2e086c3ff8c0115960fdc34d827106022a345738b1312ba2d446098a03185601b2037c1c90d2a239c19a8310800f001c40d81e3080a140426b4007880a2384003800517820ac403780b718da2c2c07c87170d1e05bc5798acb15ba1d14595800b14960f0402883a30f82269c1ed814502ca112c5a487c314ba159c63c85b9181e30bc048850909ee30045ec859701522a34138809909be1b3c5778af108ba06cc27781b9125a26ec3b7416f913605a62ea85d706ad059608588e10d1e1c5c32485d317ce0c8c11487050abe2bcc1f586d30e3a1b341a187b10f5e0ffc2028827025a178c183862b0fb610fc3b084b110a90516347850107d2024207cc567021631e456e88e10e8a2cac0058a4b078201441d187c10d1e1c5c32485b9181e30bc46f83450ba62f9c191822915961c142af8c010d36229c1f588b1060218c43698b490d9a0d0c3e1812d0c3216c45ec859701f21b4c2af83350a0226c4140871081f31c7405487af151a0c1c1388b7b15fe2f4c4188bbc816f042c15888e10d1e1c5c324881307f2203c4c58811102a239c55f84b110fa291419a8501016e196409680f9066a238411486d30b2202744d8888b06b20d7c4a840f991be2e54435406f800e2384002806f02ca239c407406f961605141f384a505620d142e9815909122564420851d00de14742e983dd13fa1f6c50087e513660da44a2893f00fa18ac017828705de2a12037c16902de020c3248be70d1e2094413806f154624944dc86b906921a84183406f8ba60e244a2806f0fca20bc07c87e882df25fc096820b109a191c1ab41698a3a0ac45f28383081206820a2c33b11bd03e601f8ace800f2c2c40d81dd0ace0ac44708b0b18da05a41ed89a71782001456e87451656002c5aa85630b72303c6178c790466001c52e810f07ae0e8c5ae87c3028a30045ec859701522a34138809915ce292c225409187b60ac43b5809115e618ac49c8443143212b424e824902de24b4216811d06a60d3c07c4249893a12b415883db10d62a5c1c38393071e124405980b50e9209bc50a827c82df138c274835106aa2d7a0a2c8e102d20f6c0ee8b0b05621a5419a8501028a0d344358b9509ba0fa428083350c261134089848d09222864558826f0029001e63c856718da2d545e08005000e0cd428083e90ed6033406b882f15a214dc0b78a96800f0924288876b000e025c066883d006220ba003c8e1000e2b2c6008695185e1dac04888e10e3e159c56e87451656002c2b185b9181e2bcc02883c10d3618ac1d18a1916ba119c3e187bf17b20aac2cb8ae7082602a2124c8e1000e2b2c600871f0d2a2b743a28b2b0016158c2dc8c0f185e22c402883c10d360e8c5ae87c317b2165c0548a8d04e2026457382ab010e11043df40078e3e1a5431b82d1113e0b94439887d104e1fac2ed854d0da61c743408006846707740b4833b02d20f6c0ee83f307ce25642e78489088a07be5ca8af3081d077640788e7066a140440a84e109a105a65aa8169101e2d540b488e7066a140440a84e109a105a61588bc1000a2b7447087451656002c2b18a5b07ae043c1d18b5d0f86237c2dc8c0f185e31b4585856718022f642cb81dd103631e40f7800511be2c2c0ee881b11c21a5456e8a5b07ae043c1d18b5d0e3e1d145958bc107ce105c0b483e7000a2f041588b0b12b2129440d8c7918da30bc2dc8add11c21d14595800b0ac60f5c08783a316ba1f0c6078c0117b2165c34a871f0ea60fd41198b1104362f4c57f8b7b04e22a3458981a31406304c5a8895d15ce0aac52586ac82d3292c56e8a5b15962e841f38959091231e46368c2f0b72002c2b187c3181e237c5858c0117b2165c087830115ce02641388a8d1626068c5018c1302d22c343f786ab007e03cc56786cf11d618c45a8895d17a61af41ab41ef81522a34138809915ce092447086950e3e2f0431b889f05ca12c43bc840506ae08cc57f81ef05e909265658ba114960c0210dc6370d7a0d5a0eecc6d185e16e45e0800515ba) (ReplayFast.packedGroup 6 0x1c58580031282173406d4003800e2c2c4708695118a066446f800315e6203c26e83e9077a1e9c3f6857100fe2024162844d10d21414216829d0ed9000e4718bd318022c2c002806d101e2d5446f8145178223843a28b2b134e292c2258ae712ba2b74003805111f60e8c5ae8aff07c2158c3e18695118a06642b38c6d18f230bc04c836100062c2c4078af309ba0fa44338133156e18ac2898113091a05c4248817b0a6e20bc12e80eb095624e405a8087038e07ca001c597159623843a280051656237c4d3844b15ce257452e84dd15ba1b3c3e4800300ee04d4406856d0c62020c0728a65038e045c0f98267026d051657984dd07d20ef4577845d1252131c1e283bf105e05cc0ba816b0856240c29b4133810603940628bf302f605e459c8764823329cc5f240b78ace31e404c83a10b2e02a45468b3116a2143c53981be812701dc13a406d800e2c2c03689410b9a036a03fcaf314ed01b603685df11bd01be07380e50a2501b658580070f4e01bc4a087f1024a1734036825a80df122400388e106422c2c40784850f4e231434a84f107ce237c0368129109222b457988090a261f941df80e50a9e20bc471803f0eca1d9c14e83e3085a0d0c4818be080db14bc210400b80a22b7435681da800f002c00381fa801731e400385b9181e2f04617800515ba01b4218800b028a002c003811b11be2c2c037887f0fea1af4412882710ea2ec43b089ae80df001c00580051616203c5e0806d039e024c00580051616203c2b380070236237c6008c6d17822b74036843114b60f5c08789f70f82143c63c85b9181e30bc0e9833509ba2eec27d807f186606fc07981b7057201bc27680b716aa23d40b740b78f8613d45ec80990b2e09c43ff80b68127159c08d88df180231b456e843114b60f5c08789f70f82143c63c85b9181e30bc5e9816916aa23d45258093159605945d081bf13962f642cb80a9151a09c45bd8aff023204cc2764169901e31b456e843107ae043c4fb87c10b72303c6178b5d0f862bfc5ec859701522a3413881ed16f61f14037414591c62f4439a887f0a962b2c585880f078231b4412882713ee159c52587c10f8e051447185890fea1af443a85611761051646f8a5d134e060c08c8aff06ea165c0548a8d04e230041fb413391d62c4207cc05b15a101be56e8a4b0d59002e03680070a1e01cc005806f11c603e4003800b00de238c0ac80730436073c5b6880e81f3237c131809b01ba18cc40783e712b203e402a8af3172a01140188bfb105e00bc5c58133140103e61f384850136098c0ac850f00e625f44f1852908f611bc5088177005a12d40fa80b9059501be03c800680db001c2878c7900e62f040028add00de067403780070a1e31e45e08c2f000a2b7408d82b111be296c38f810f07ae0f84585880f0d2a31b46008567149603e456581cf174205940498169028a0ac408d88df101e03e40e780930a1e05940e984dd00da2adc27d816f16a901b656e811b14b6043c1f085630562237c4078a4b0ace300463683d70a1e31e42dc8c0f185e0cd426e8bbb00fe30cc0df80f3036e1ab41a58b5d0f862f642cb87ff00da2b2c465809904e202da0a2c14516aa192408585d3081a0c8c11487050abe0fac47987230da61c7455187b10f5e10144138357135e160c01f882f0342237c38f86c3143225d42f841a1954a1b4430489b1089e0e5c16641458ac62f4c2dc8c0f037e272c5ec859701522a341388b7b15fe2d741a58145067d06764718bd10e6a21fc2a58acb00a223ec1f08b0b101e05a44d3809b080a20944138567039e060c0ce88e30a1e2e1c623899d05661e4c57982610341067652e8a4b15e60cfc3e087c703462d543248a45031a06743098b9517ea011407b82bd0062281c6038a290e4e306c4d483551011068e4078c6d11c6152c565873517a216e46078bc1185e0cfc5ae8aff06ea165c0548a8d04e230041fb41a1984a00ba0c1c40504c6203c2a58073077a2bcc0c184dd0a1e0abc1498c2516ad060e0bb80f7002a00c46038869032d05be568824b00b505a646f871f10fe072c2c486bd104a267455286c3011d024e08d88df0a1e0b244dc809282cb29cc20240938a1e01cc0498083072a271c02241458c861efa07cc50f113e18dc036814705ca253c1048b3e816f2a3458983b506fa0f341c68c8b126e280c6098b5112ba2f4c35e829b07bd01b6287889f0c6e051c03682e480df001c2878073000a01bc00580f911c621fc0a286490e2e203c05b83e50eea073c24283e70912056402a8af312b206745ca804500622fec514882f180e2bd44d280ff01d60aa42718164828b03e4003850f0bbe237c5c382b3159211bc23a81450871059624b8920828b080c0ff89e281f301e4003406d841227d2005c8e707f6284a003c00710362c2a003c8e1000e1a5407c400798f2001c471873517a22f040028add11c21d14595800b10fe01b402888fb07461f043e385b9181e30bc0b289a701f2203c6368405104a209c2b3816916aa192442a8a4514962bcc0c68c010c262f642cb814501522a3413883f71692112c6238759177905a6407856718da31e4471873517a22f0456e874500161f043e385b9181e30bc5ae8aff06ea165c3ff8169101e159c4718827104a31b44d38c790e6a2f442dc8c0f178230bc44c8a4b15be))) (q (ReplayFast.packedGroup 6 0x21a42888c3b09e20a8440f410191ca239c001800101160f4400a88e10d2a0ee41988a1f05ba0b5c0f1819b056204040008003143e0b5c16e81250006239c1dc82bf00fa027a092c0f7154d040646f8aed00de03dc5d288fd107a093c47c80af04da240405680fd85ee23c45e48325063e0bc440f406f91be0ac4407819b06620f440cf8b670726144428484f1080a03f40eb806e81af23e406b826d16ed02b624e84470aa1027e4128827069226ba045c01511c2239c34a800100061e9c4cb82f90116209441389cd0201022e47280030662239c00a800300021e9c4708695132e209441388af0116273407288df11ca0ab4202819b077213cc54082a1128a0ac404f800101160ac447380030f4e1a544cb84f311ca0ee415088df080a066c03e836901fa0dcc1c9838f098e03a43a486a6813f03dc47e8ba5049e23e405680af04da049431c830b091a2bcc04f8b92824b022c15888e711c2101434a8997115e13cc4728af31012207c4348c3a82031924456810b0642291437e84e502a903f61dc86fe81cb238419088ad0d2a1c7c4ce81630fbe1b4c35a887310be289c5d8401591ca000407280028003000c50788e501fa040432488e310fe239c407818d00021a5400183b90662005442183d515e604940cb8405104e05140a3412584460f541f382e105c625640f740fd82021924471887f11ce203c0c6800301fa23941dc840515e613bc404410191ca000c09a8639024a19341ea83311346066c1dc824f04da23e4502808702020da40d581e4826b239409288e311ce000434a887f00060ee419883d5101e04d40c6814f024a000c1ea88e310fe00041dc88e7101e04d41988aed031a210c170847705c6184c0f7414f90aa10144138145028e00dc0738087018d05160a288e2828f184c5768a970c522bd20a2c7d10faa15cc2a6413591ce231434a87a7031a101409a41378f4e101409ac4f1082104964718001024a04ce32588df0e3e239c6168356824b239400ac00111c6237c00286e50e3e1c34096857b0b12239c34a887f00060ee43fa865d130a22143c5879305660b0c1398125002a00dc01886ff005e18ac41e858d087a14440fe88b0824b238c46f85890e3e21fc4428273002a20ba000c8e10376000207ec64911be1c6c07e400191c2000c09281350002238c00288a311c221fc3ce812d0266238c000800510fe228c3d6413591be1d6c1ea815302ae102c28782128267098c376400191ca001447188e711c2228c584887f024a094446f82670e1a162414187f500e6261432e8ba5051e00044138414824b239409288e111be224c0014125800a228c47088e711c621fc2c487f902b60a0c2c0812b11de1cfc092869901fa1d6c0ac8197104e23a43ae85bd0b661062092c00511c621fc2c480031146056c14187f90b0216b4161880f0b760b64584846d0bd617ec4728ad1077220bc37f816d15a903f647187f911ce001443f806711d1039607e8a1e81bb1c5c522887a81b7231434a85b703c102de3c9802e815317dc0a740998d7a1fd4092835680ef2f6404c859704a601da049c057101e31b2001c6fb000501fe1e1805680ef2a3402b406d825a051a02bcc790ace02a202ac09b01b901462fa8434802b238c2c4887f0e3e07dc44288c10b5609e4556401385320c6a005cb2b0555001e3dc853c80072394585881b0016001c58580030d321e9c00a800b000e2c2c0018a5511be1e9c02a83e70fae1fb447184a512e62bcc1a0801311c2143c08c40158216192417c80150bae17541ab40158fae261c3f1867f09c9004e16f833912b224b2005cb0b1036001c585800314aa237c3d384dd07d2002c12b826303b2203c1de8077085a0a4c0bb8031105e01bc263886917760052005c0031616001c0288ab911c6001c4708b0b0006295446f800b0642042c40788c50e2e2bcc1f484dd0d321e9c15e85d7053e261c4b987e30682202410786d30c562464096834312722ac402b809d0986004a028c0071616000c47088c50e2e1a6402881bd0baa16d452b86af0d3d01465858356802b065c471400b95e60fa426e87a700aa12244b9880f1011000e0018b0b1035000e5aa800716161e9c036800b000e2c2c00180151282173406d400b801625043f881250b9a0d5a005c8df134e29740028bc1000e2c2c63c880f0ace01fc56e87a700a20f842b188fb18da30bc5258af30016001452588df15e6297461f8bc1000e2c2c63c880f0ace01fc13189a700a21c3c04988df0f4e1a5446284f1080a24b42898a73091a124428584f90419024e5968b4b08962d741158093134e2b744ae822517a6152c565841f08ba13bc202892c8127300404c831315ba01441f085630f86203c2b38c6d18f230bc04981cd073202dc202400b91c62f4445c87350a9e152c3e3822718021f843f18acb067e2d741fb8aff0126257457388cb00162bbc5788b2d0d1a1a2434a83210e3901fe56e87a700a20f842b188fb101e31b461788e116560e8c3a28695118a0c840948b5d05f206646008825104e22b43e18abb1496237c52e8bf1134e076c57383130132039403f809281cb292c56e895d044a2f4c3f6854b068e2b2c0c5409386c22d44049407f91c218c42be871314c9005640784dd07d20ef43d388df04c6076400a8293085a01de22688df15e601fc152862a8007) (q (ReplayFast.packedGroup 6 0x2dd400085330a62239c472801111c21a5446283b907a20cc4202889f0962203c4a282ad0b320ac41d787a700b213c41508513103e05ec25f405591be000c00383d10562000429585250d4e10e42218be5025a03bc02382888083000c000853111ce14cc00388e50022238446283b90662101444f84b1128a14ac2928af7025a15440778ad10c5500462cc88cd113e12c420280108077238434a8827080a21f443984b1075e18dc4ce82d100b20d5c2a687df0c5616c436986090a220d0a008c3d10562143c039882d17d60462005c8e70f4e238409886951332209407240098482223a003c003000214c447380070012192c322854c8013000c000853311c614c4473887f000e21544138144800f000c000853111ce14cc00288e30b32010401e8bc1006200dc56e801114ba043c1f08acb17420f5c00388df07aa303c00486950e8a21fc4078c6d0e6a2f44295852511ca300419885b900aa19245aa803b0ac60e4c1c787c705fa2f641a58b5d07ee09c4239805703262d441d7895d14222b9c045800a80ab10140c681468083239400180010a66238c2cc852b0a4a0104326888f007605440da82f7035a1472020c00700060cc41dc8011000214c447388e311be0f54004869510fe203c202818d028e039c04380c68077000c19883b9010e0da2008c01111c900e64ae85970de601fa008c4050006000429888e70a6600144718599002200f45e08031006e21fc407800706620ee460085b90012303c34a874515960e7c636873517a22b74020864916aa00e41ea814710d205d45d88aef057e2cdc11788fb16561004411869b05561f1c5ae8ae717b20fdc01d4041831a184c042403b92ba09c45a884730326015a01cc0030002238c298813300110046202800700060cc4000853111ce002434a853311c61664407852b0a4a00441ea80390c9a223c01d8785019a20ba01cc69510fe203c0c68af3028d0046001800111c614c400481330012001438f88e30b1221fc14180110006000429888e70d2a07e447180050006000429888e710fe2094004871f1516072c3608038807705440da82f7091a051a01cc99d011d004600180010a62238c004813300e6000c000853111ce14cc471859910fe203c0e78331077225140c68613075e00e2003c003000214c447380090d2a238c4078129118a0be447284f3115a0ee42028331186609dc0038405118a1a54471887f0e3e01ac2c4812b01b60a5c47782b30e7202a42e382e70a1e2bcc6128928800f237c003803d007e00dc0188bdd0a2618ac162811310d2004455887690116066428240078006000429888e507720cc413b88e7104a101446286950a66238c2cc887f00821934184888f0b6a001c46f82630a1e1afc01d805501d230940d6874306de0742003c19906861b5428b85810cc2197c00340418006000429888e711c623941dc887f101e237c4628695031a04da004c003000214cc471859911c2073c295852511ca0ee4004864d0a1e0cc403989450112010404b8003000214c429988e30b32238447280090c9a0ee419889450a4a14ac04480410a1e191404a88e311ce21fc4348bb1104a1a74049899d147a02fa04ac96b0129025e01b8031107a0ad450882af074a30943fe408991c2143c46f86bf0076098c04d80230226048c4f281850422123452640418a1e238c43f8589025623bc1598793080a309407c802e8013000c47283b911c20004471853111ce21fc4078405031a184c2878331128a00ec04b88e30b12000c000853111ce21fc4078405031a184c00488ef006e02da004c003000214cc471853111ce21fc40784050b320634309885510ca217c1dc852b0a4a162409580090ff223bc15987bb0f661ef405f80c10f1a1e4c020808901de00bc21e8af3108222440ca85c90bd6085438a828a812f025401b802f05721e4c15488d70ff9025600188e111ca000429988e310fe0ee41988945007601cc2cc81cf075e00e647187f51422197407b8793111e294401c802e8077143c46f80c901360f5418c40358926045c01a8701035e00ea049cb8705660ea2045c09502ed005647384950125000600a81c7000101be3a4825d1169005647284fb0003239c00a808b00de02b4000864911c21a5438b82b11546000c1e888e50772287c16e82d71036203c4a2809711ca000c000819b11c21c5c34a87d511361ec43d787d105620f4406b82c102a604342a689af0b0600fc417888f02fe085c07f848d13b614245bb40d78002000c50f83b911fa01f404f409791be2bcc31580d711be23940cd83b905620f4403e80970bea2d9c0cf89ef047e04fc2848b2905fe2c54179821c81af23f441e8ad910d230ec40f855107220cba056c8e700de2a8c001800101160f4400a88e10fa21ebc3d887d511ca0ee450f881b05ba0b5c1588945033602b447280d711ce01bc00188e507721ec403e809e81af1a5c46f40ad91fa20f407b8ba50582093c057854d120202b407e80ad0562240403a824f03360ee41e889af0b06035c01f82050bda2244417809d0c5603ec4ed81410aa103f646f88f904da03f2037c08b002a238408088e50002000c62589cd021601bc32488e70d2a0c8c2e98be70fbe1c142af83eb0e3901be46f82b11072192447383d10d2a0ee41988a1f055a0b740378aed15e623f441e8ad90122) (ReplayFast.packedGroup 6 0xe6368aff181e000a01ac8dd022e00e4249803d00a60a441dd887f080a203c62280350c722f7c2c986e7144603dc4ef868500c219dc02582b90b0e0b540f38a6d169900d6407840511ba045c01c8493007a014c148887f116e03c459e8a070c9a03dc5a6840b00f6161c590867711be1c7c01a4053807200bc40788950132237c378840511ba166401e8493022e05f46228a4113c202fc1ec82e88073230c46e800116322b7420d83ed005e002446289810a222f0439a85991596014c617869b08a2203c33d8405112a1f0404c8a4b11be29740ea83c70f8600e446e811710fe1924472818d00c500e646e89a7149600045aa805f00722392031ca0700b900e61898c6d181e23742dc809106b62f4401c405380a6237c46e802f0b32000408b88e5010e0ee419884ef03d22ee4042805b01a2055c48f405d91ba108c02cc00100b1016e00088e50546016613d829311ed015647282930545014e3fa805306622392029c8c500a621fc0e5871f11ba144402a838107aa0e744728c2d010e027a02ac589104a267410b8a4f11c9014e15982b11309004647283b9002100be407802f0c5e2392017c05d00b6018c029847111ba203c08b848907ce231402d80550a221d3c472802f060a155434b8059088e0862031c8df11ba000410d88e502ba0714031405380ba203c46e805b00a623940ac800104f6071410d8b6c80a7237c029869711c9014e08b848902b20ad40ae803100a6062202ec80f11ba0004472862f077226d413d405b91ba00040e1827b11c9014e15a8a51040e014c43f863905b5016601b80310a3a101a02bc001038628ba02ac8e5003e006c007880e808f11942308550808703440f4404181d60efc063403b8ba61562017c5230915009652d88df16320e2c57386ad12ca2fa200ac1c31665000e4ae86f306f6165c0018056802713f426a874516320d72008c8e504d20212007c4ef1295002e317815c8013237452088dd0002071c1814007804e061a001ca8d04e22392000c003000214c4473881b000b0014001800707a20ac4000852b0a4a23941dc83310016002400a88df16ea00940078037008e039c00982410805003e00180010a4a14ac0038009002a00bc00a800711ca237c001800516ea002425880010a62239c299880f055a184c4348bb110aa0afc3268011001e0ad2017c8df093a239419883b9128a0ae40178bdd063e0bec271806e804b10cc07640158012002c00388e5000600041dc82ad000a14ac2928015006e004c0a98157097d00562028003000214c4473853311ca0ee400383d10662203c4a2862b001212c41568005056200944708695002a000c003800511ca000429888e70a660ee4198880f128a002401288e10d2a12c415681130c2621a45d88855057e16c43268011127214441a186db096e05d42d283ce802b24b44f7851d005e13cc03e899505f60bc42f980f7137a00543d88bb280270f4402d888f036a06c40328a93058e13dc3a44011816604745bc888e80131014005800311ca0cc41dc80010a62239c00383d1101e25141568005056214ac292801111c21a5401d8003000e239400083d1056200241d7803715d6004c41740098006001c47280010a62239c1dc8331128a0044470871f0d2a002428882b100160ab43158551025a1074363809d15320e4440f8357057a0ad403e809e8077237c5ba803b008e039c0708b71048208f415a801516c61234096826e8077237c5ba88e506620ee44a2801111c20ac428c82ad07a218ac2a8812d007627bc28e807d090e03dc15a82670e2e02bc12a403b825a237c1588613023a123450a826f13e5004e01983168013000c003800511ca000429888e707720f4419889450022238400582b10a56149435384431342156c5f2844701de0bdc0da86db006e002413e400b8006239419883b9000214c44738533000e0f444078945055a14ac2928013093a1014012803b0026000c4728331077200042988533000e2514012800a8077238446f869516ea00ec46f88e101ce011c070859d01be2dc4120823d013a0ad461c853c807700ec27b837306fe10dc1b48b1500fa090411e8b63056900ee47388e1096218ac49c803b09e6266201dc92d0a260474434813b0569009615682b10a1e01cc0bb8c25121e03dc4de80430381004e2028003000214c4473800711ca0ee41e88331101e004c0b388e1118a001446f8b75128a0ab4158852b0a4a146402a837306fe0da403e80f7056a00542468a15162a037c11e825d008e041c3a183ef005d005615a810d00ba2b62009c4050006239419883b9000214c44738007128a14ac292801111c2231457b812d0aa203bc568862a80230ab428781cf00e605dc08c88fd052900160028003000214cc29888e7000e23940088add007629741eb8823021e30fc46f8041181e0ee41e88331080a0ac444f84b10a32209c4708695101e25142dc8c01104a16645e9852b0a4a0ebc06e8059062a2d54315840116ba154418e812d17b2004c0028001000614cc29888e7104a001c472801111c21a5441380dd16aa00ec46f89a70e8a2cac5738a4b0895004e22b8271002a064c0098bc112ba2d441958957037e0c9c50a826f0bfe009201dc003000214cc47283b9000e0f44198853111ce227c0088945104a1664158803a8083000c003804111be)))) (q (q (ReplayFast.packedGroup 6 0x1fc05780b711ba152c04a83e7014e302c472805f0ede1c2c5f9895109de131c31584990096011a045c8dd0a961a4404a804305a6239406381a9013e01fc04588df00be131c28a40c78d22025a02fc8e512e6017a061c4ef12a2030c505806e8143238c43f87ac80cf02840334035816e00d2060c82911b9002e00588dc808b011446e40bf901e239a003c8dd000e239a00ac0b7002902ee0e18108801b02dc006400180022372009c013070902de00088dc804b0094473401b8036239a035c06b11cd002600488e6816b0ffc47340b3901e239a058c81b11cd02be40788e6815b206c47340ab93fe239a054c8b311cd029e37088e6814b206c473409f8d7a239a04dc80f11cd026633288e6812f0d5c47340959036239a049c80f11cd02462a788e6811f2504473408b8e4e239a044c82511cd02163d788e680ff1ec4473407d901e239a03dc82711cd01ce46e8001038a2f8a037c4ef13f50156423815e80a7013c46e88e5038e09ea027c00111b901361ea8b3a80930d5c47340438092237450788e700862a8c3e887af0f62056461081c3038a20d429988e513460f4c1dc88890792179c0438a0f11ce211449f806f06ce276452c839307fa120c1214043809223740ac8c210386071441a8a0f11ce206447080090a661a2c5108267109e09942f9840509e62d6c41388251222122408b84eb139a111c224847f084a010c0a188f912060ecc1e583b1020617bc018802d156a252a024c9cd009a237c38d85d300a6015402688df0092238c38d85d30852285c100804e80ab237c47185890fea29e43bd828f0489014e43f88e2809b239419888dd11ca0ee402685331111013e38d887f0c9208b2026c3ab05c6016c46e404991ba0134024805a809b2964472404987560eb45ad403991ce203a012c03d11c6237447280870f620094472835709de0af40f583f311ed009601287b10f5e239446e808711c600f4551803906ae209c27782bd03d607a407a801516c212bc15881c511ee2a14149812f014620ac4aa82b90aee01241b1832d061a0f741ed887511bd00e646e8007023d009601e88dd1546013c47280550071000e2a588e305622f4c46e800116322b7420d8a5b076e19ec1f687c11176237c38f8309000a06442c1804d0cfa292c5aa840500a6009431187c3037e000a037c8df11c616240ac879b159221740e488e11326002413f406b91c2013435183a680cf029c50581f109e607242f9406380c6239a002c8dd000a019c473881a80cf239400081c704f501960e3806b11cd011604380010c5e13bc00a800d02b9001647288dd010e141c22e851d008a001400a8369138e0352022c06511ca23740438005125e141c02288e5101e239c0e38180808b2c7c08b842f09de0054585800d039223840f480090dc60d0c04e84ef0a0e117428e81b315e22bbc0dc8405125a029c11b89bb0a120114018882e80cb239446e8087000a019c037806506a20d3c03d880e80cb239403788dd010e0014497845d0a0e01cc58f8117085e13bc0e481e911c200243718405068624b441388250b6a02ac15b806513d101ee22e850715de108c08b817503d2101449680a7105d01ce407806f80ce239419a88e680cf237400288e503662bc457781b900ce01bc033880e80df239c15d81c709c2147c03783bf095620542a1406f91ca1384043816106ce04e405281b680d707240dd806304bd019e47288dd010e0014497845d0a0e2c7c08b842f09de07240e381e911c2239c00486e3080a0d0c413882513f616d415b80a300cb0af402c406380122382030c7a711cd017e14688e48087238c46f87f511be2674021405394b60edc45d8c3f06ba19ec46f8b4908aa24d45888a5b0679013645583068087238c43f80668077238430a82210d99001e0008087058a002402988df101e04542778ac103d200ec065804b039206ec11a8343013a101440d80430856109c558893d0b5221a414e88f707b601342a880d90eda12c411d8549113e001a029c80f0002021c004811509de2b0406581e9039206ec11a83430b62010e277840506ae2ac42bc401b8036000446e401b8036021c46e401b89de010c00f801b0096014c0048a1b0d4606ec3548235022a07a2029c4a512fd012e05a80b103d1010e46e881b00022374043864909de007c00d80cb080a203c24c811510d207a442a80b50962154201ec00111b900ee05d8042807323dc560403591ee28c415a4009880a230c00488e311ba14440008035022a113449c80b5007213bc472403983d2290446e403591ca00e4413882511ba231400488e3010e267401a88950562144460a89b90ed625444404039918623744078405118a002447189810a22237c04888e4806b101440788e500470084011801d09de24b2017c35d0cf62b4c6068b36801300bc2cc88e5007a237400080870072070c01a880f022e13bc00480d5080a00c40628a0b00a5002646188dd0002203c08b808709de07a40938bc1007200d40a5803d03be06ec59588c5001200bc56581a5163214440258bd100be0e7c1ae8ad309aa1f0439a88dd07721f94617845111762d243e1800309be2b9c39e8b5500762c0a02fc8dd080a2514029c8dd09de052c4238955111e14840188058809723745558b690242255201ec8c3006a1444303840480732374000827b11c9) (q (ReplayFast.packedGroup 5 0x1541cf8add002602fc59b802f18da22ec3e0801911ba131c568401991be296c4dc8ba100c2041439e8c0f015a16e43e18077149601a2008cb61027a001c2028ab0801f239400788e50166296446e8087016e10bc470800904f6072408b84ef03d200c415e840500f630442d387810fb2008c06288df04b2039c11c8342801f1f9406040038166000a003c27b010e0724217806304bd000652280008007239419888dd11ca13bc0438aa3080a01ec04480230006267446f80070062271c417834f0a42131a003c8dd11ca02dc13d81c301a9000e05b827b0376238400484ef022e021c3ec897317e603044da895100ce01643164001822e000c46e800113362392001c8e1001e017c47188e5000e000c00888dc801f010c001c00f0006017c08b8024801f00f446e88e5010e25cc007801f0072101408b80c2801f1f5c1ee88e511ba25cc001805f11ca00f404384ef001e238c01c801b080a12bc15881491259003e21788e08007003c46e805f11c6026c47280190066239446e8003000206ec13d4003801e02c402f88e300c20ac4551807f0032237432488e5013602ac61788e11656002400380b704f6091c0438127022e13bc0e1823f038a2f040f48b610572053460882bd006a017402c812f10d22d641b587db18760f74001809d06e201b4583400381c603e40d3818f000500ce4b9803311c2001c2028087022e25440374033810e00ca00cc8dd11ca006400f808300ae0184551851d128a1f943ed83dd016e1e14038811709de07a202bc8e511ba020c05589730066238400484f1022e02dc5058514806702dc217400f801e239403988e5001e23740418019003e1474551808500fe0b0c02f88e3006623740418001085d00ce47080090a8e1c5c277805712760dac1b284a505620f7414e80b50152237c04e808d00d60a143ab8045062a218401940738fb223743f28083007213bc4e3862f00e600d2019c6270ed9003e472800f00be238c46e808f0066196c02f807911c500ce46f88e10b9e2e14244805c801f23744728033006e003a019c48900661fba007c00f007100ce47288dd00be238c43380a5094a00cc25281110036022c47040338066024c3f289730fb601fc04a805f11c6129446e811b11c2026427786550d2e015c3b38af30eae0a9a04ac8df0c6e3042049c61b11c900ce04388e3059e248c17688e306360ae418780330179022e158850f0246150421d847901a6062202fc09300be2374324887f031a045c503805d11c9017e46e863f0a961a440458097057e01fc02f87f50f3e17644728533002202ec3f285e7106a2af4050405f8a96237c0218691012e) (ReplayFast.packedGroup 4 0xc00984c7001e2384004801b0042007400f862e8043239434b8003000227e45d78027105d006e46e88e5010e004c2638bf3001e00c400d8a1111c9006e46e88e50d2e005c00c80030002021c00984c717e627e45d7802d0572087c00d8aec803b00040e4847d0499006646e800311ca20d4026401791ba000c4728001002e070c028401380062394010801d0735004637d88dc801f00444728003008a003a008c013001e237447284ef0d2e021c001801900220644012401980320af431780348027237c31b8011002500ce46e80870d2e0a4c01a403187ba0f543ee400b91ca0cdc52f800a805f014c541400180a60002003c053000d009602980968047014c024400980a6002200fc05304bd006e02980908033014c2d3401380a63042008c05300fd003e029807c801b00fc040400b91ca002c001400591ca0114001c8dd11ca000c02781c704f50006044807b0001000e05988dd000a00dc05b800f11ca021c001811709de016400680350c5a028c0f44005816e003c46e88e5010e045c277800d006a001406580bf15621012002c8e511ba02dc08b84ef001e000c02d8087001a00d402c836b085e00444228b2b03d2028c61780f517822c640028c01057203cc009801911ba26e403f86371821006646f88dd0572039c56840139596))) (q (ReplayFast.packedGroup 3 0x646e88e5016e00040e4827a80032374005800f00022384004800308c613cc299892711ca021c00984c717e600c43c0800d005a0ae451280cf1751003646e88e5010e00542028697006a0354019885906d614741b680df00560312005c8dd11ca021c007800111c2002400f800308c613cc00984c70d2e002c013882e801718bc01a400191ba000c472800100360ccc02881c911c21a5c4fc8075049e005c06a8019010e004c2638bf300220024202800b001a237424280d5010e003c47080090052009c018878101be010404e837706f21b144818a18801b00b415c82c30172003401d821f10ce178200dc8dd11ca) (q (ReplayFast.packedGroup 1 0xc31b88c700460afc14980c10069000e46e80b7001e2394003800480032374000800f016e23940018087005e13bc50d80cb009601942028047158d) (ReplayFast.packedGroup 0 0x239400088dd016e021c0dd8b1e8003237400088df001e239404389b909de))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000808081024000000800010000000000000a0008000001820200004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000808081024000000800010000000000000a0008000001820200004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000808081024000000800010000000000000a0008000001820200004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 45, 53, 59, 60, 87, 101, 103, 156, 175, 202, 205, 212, 219, 227, 235, 250] 0x4000808081024000000800010000000000000a0008000001820200004000000 hsat ?_ (by rfl)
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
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
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 113 ≠ false
    have hv : Q7.OrbitH7.ext p d 113 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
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
