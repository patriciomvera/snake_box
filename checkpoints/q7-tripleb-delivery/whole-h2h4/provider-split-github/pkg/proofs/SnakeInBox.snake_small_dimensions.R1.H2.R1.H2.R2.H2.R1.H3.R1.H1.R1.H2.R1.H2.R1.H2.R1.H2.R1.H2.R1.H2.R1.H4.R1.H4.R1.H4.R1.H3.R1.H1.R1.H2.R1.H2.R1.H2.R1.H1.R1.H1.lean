import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x19e31c4784f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f63dc79873)) (.fork (leaf 0x1d22a453889) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1ae27c4b817) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x2023c440871)) (.fork (leaf 0x1822e45a8a9) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x19623445883) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1622bc54831) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1d239464869)) (.fork (leaf 0x14227c4781f) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xbbd702de)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1e6354698c3)) (.fork (leaf 0x1021e42c839) (leaf 0x128820))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x13a26c4a88d) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1a224446889) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x13a2540e815)) (.fork (leaf 0x1ea2d452835) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1822844e891) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0xcad8e240)) (leaf 0x1d636c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(prev h 3 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 7 5 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a233c48851)) (.fork (leaf 0xea1942a835) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x101147) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1d62ec568ab) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1da3a4728c5)) (.fork (leaf 0x13e2744d81b) (leaf 0x1358ba))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1762cc4d83b) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b235c6a899)) (.fork (leaf 0x13e2444788b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xc214426811) (leaf 0x640a813024043084)) (.fork (leaf 0x1e62d4598a3) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0xc357f2fc)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x2022043c841) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x2023e47a8d9)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x13a2544681d) (leaf 0x11f637270))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xb2d5e2ba)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1722d41c835)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x1de39c678af)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x10416f) (leaf 0xd259d338)) (leaf 0x1ba3346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(prev h 5 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 0 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(bitC h 54 0 1 (by decide)),(prev h 9 6 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1a233c668c9)) (.fork (leaf 0xea1cc32855) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x102145) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1722844c889) (leaf 0x110619268))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1de33c5788f)) (.fork (leaf 0x17a2ec5583b) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x15a2744688b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x5602c)) (.fork (leaf 0x1622b448831) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1f63bc7586b)) (.fork (leaf 0x17e27c4d81f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xbfd782ee)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e635c69853)) (.fork (leaf 0x1021fc2f83f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1622bc4782f) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1d239c63867)) (.fork (leaf 0x17a2844e895) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xce19431823) (leaf 0x1b235c6a8d3)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1f636c6585b)) (.fork (leaf 0x16626c49883) (leaf 0x131832))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x13e26c0f81b)) (.fork (leaf 0x16e2cc53837) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1de3ac738cf)) (.fork (leaf 0x16a2a4528a3) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0xced96242)) (leaf 0x1d633c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 4 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 8 6 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1ee1dc39837) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1d62ec558a3) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1ea3b472865)) (.fork (leaf 0x17627c4d88b) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x1de3ac578ab)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1f23646b859)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1322240c809)) (.fork (leaf 0x1e62ec59893) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1c22844f89d) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xc758723e)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x13224444809) (leaf 0x12b826))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1d239c72869)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xb6d66234)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1ae2644b893) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0xba16c2684b)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xc611c21803) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1418d2))) (.fork (.fork (leaf 0xee1cc31853) (leaf 0xd5da4346)) (leaf 0x1de3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 6 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 1 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [35, 49, 1] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 41] (by decide)),(prev h 10 6 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xf21d439835) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f63cc59873)) (.fork (leaf 0x1722c454889) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1b22644b889) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1ae34c63897)) (.fork (leaf 0x1962ac45883) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x5)) (.fork (leaf 0x1e22c4568a9) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1f63b4758cb)) (.fork (leaf 0x13e26c4b88f) (leaf 0x128649276))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0xbdd742e6)) (leaf 0x388350660c818a30842044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b635c69893)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1622bc5388f) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x13783e))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1a233c668cb)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1f637c6d89b)) (.fork (leaf 0x340580a012223846010) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xb215422815) (leaf 0xba16c0e81b)) (.fork (leaf 0x1722dc59897) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1e23bc738cf)) (.fork (leaf 0x15629c51883) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x121892)) (leaf 0x1d633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(prev h 3 7 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 91 [92, 89, 75] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1e234466891)) (.fork (leaf 0xfe1dc39867) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1762bc5588b) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ea3a472865)) (.fork (leaf 0x1b62744d88b) (leaf 0x11462126a))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1de39c578a7)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1c23646b859)) (.fork (leaf 0x19e2bc4888f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x12620c09803)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x11f80e)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b23544a855)) (.fork (leaf 0x18622c41803) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x12163b272))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xb4d62234)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1c23746a89d)) (.fork (leaf 0x1aa2d44e895) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xba15426845)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023c4768e9)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xee1d439853) (leaf 0xd45a1246)) (leaf 0x3b06e0d019a3286208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 1 3 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 41] (by decide)),(inc h 10 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1e2344678c9)) (.fork (leaf 0xf21d432855) (leaf 0x12681c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f23d4798e5)) (.fork (leaf 0x15e2b45582b) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x2023846c8d1)) (.fork (leaf 0x13e2744d893) (leaf 0x11161b268))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1be35c4f897)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19a2744888d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x79072)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1be27c4781f) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x11e80c)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x2022043f861) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ee39c53867)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1388c0))) (.fork (.fork (leaf 0xe619431843) (leaf 0xb0d5a2b2)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1c23746d89d)) (.fork (leaf 0x16a2644a893) (leaf 0x106605262))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x7e0dc17827)) (.fork (leaf 0x16e29c4b837) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x140850))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0xd0d9a244)) (leaf 0x1a2334658c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 0 2 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 9 3 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1ae35469853)) (.fork (leaf 0x1021e43b875) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ea3545a875)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1b627c4d81b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x17a2ec5683d) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1f23646a899)) (.fork (leaf 0x16224447889) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1822844f891) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x120810)) (leaf 0x1d633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x19226444809) (leaf 0xf15db256))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e23a4728c9)) (.fork (leaf 0x14227c4b88f) (leaf 0x125643274))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xb8d6a236)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x16e27c4b893) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xea1cc2a853)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x1ce2bc53827) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0xd7da8248)) (leaf 0x1be33c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 94 [93, 86, 30] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 2 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 11 3 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf21d439865) (leaf 0x12589a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1722a452889) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1422644b889) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x2023f44087d)) (.fork (leaf 0x1f22e45a899) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1be35c698c7)) (.fork (leaf 0x19623c45883) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1622bc48831) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1f63bc768eb)) (.fork (leaf 0x17e2844f81f) (leaf 0x13b846))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0xbcd722e2)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1b635c698c3)) (.fork (leaf 0x102a03) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1ba2744d88d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x1de39c678c7)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1be36c6589b)) (.fork (leaf 0x1a228448889) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17e2e45b8b3) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1da3945686d)) (.fork (leaf 0x14e29451883) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0xcbd9031e)) (leaf 0x1d63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(prev h 3 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 91 [92, 89, 95] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(prev h 7 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e2344668c9)) (.fork (leaf 0xf21dc39837) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x10c147) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1762bc558a3) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1da3a472865)) (.fork (leaf 0x1b62744d893) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1f62ec5583b) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1c23646b8c9)) (.fork (leaf 0x15e27c4888f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe214426811) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762dc598a3) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xc4581300)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b235462855)) (.fork (leaf 0x12622c41803) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1fa3ec758db)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ba2744681d) (leaf 0x139842))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x11a804)) (leaf 0x17e2bc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1aa2744c895) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1021041f839) (leaf 0x1de39c5786f)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x123816)) (leaf 0x1ba3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(prev h 5 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1a233c66851)) (.fork (leaf 0xea1cc2a835) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15e2b45588b) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1b22e44c889) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1ea3545a895)) (.fork (leaf 0x1f62f45d83b) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x19a2b44688b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xc214427811) (leaf 0x6704e)) (.fork (leaf 0x16e2d4598a3) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1de3ac5586b)) (.fork (leaf 0x13e25c4781f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xc0d7a2f2)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1e636c69893)) (.fork (leaf 0x2022043f87d) (leaf 0x129822))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17e2bc558a7) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1de39c638a7)) (.fork (leaf 0x1ba2844e88d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1ea3cc6a8d3)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1f636c4d85b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x14227c1081f)) (.fork (leaf 0x17e2dc53837) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1de3ac7386f)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13866927e))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x122814)) (leaf 0x1d636c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 4 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ee1dc33837) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x17a2c4568a5) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ca31452865)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13683c))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x17a2ec5689d) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1c23646a899)) (.fork (leaf 0x12223c46889) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xe615429813) (leaf 0x19222424809)) (.fork (leaf 0x1722d459835) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1822844f899) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xc7d8830e)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x19224444809) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1822c4578ad) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e23a4738a9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xb7d68236)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1fa3746689d)) (.fork (leaf 0x1ae27c4c897) (leaf 0x133836))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x1a233c2884f)) (.fork (leaf 0x1822e45b8a9) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x124818)) (leaf 0x19e32c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 6 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 2 2 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfa1d439855) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1d22e454889) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1be35c6789f)) (.fork (leaf 0x1722644a889) (leaf 0x1348b8))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1f62f45d8b3) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x15a2444688b) (leaf 0x12d82a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x7)) (.fork (leaf 0x1822c456891) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1be27c4d88f) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x11d88a)) (leaf 0x1ae324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021fc3b85f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17e2c45782f) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1ee3a473867)) (.fork (leaf 0x1ba2744d81d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1de3ac678cb)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1b634c6585b)) (.fork (leaf 0x16625449883) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1722dc59837) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1e23bc678af)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13766727e))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0xcdd94242)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 93 [94, 89, 125] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 91 [92, 89, 27] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 8 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3a0380688ce19832048050)) (.fork (leaf 0xee1cc33837) (leaf 0x12781e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1d239452865)) (.fork (leaf 0x17627c4d893) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1622bc568ab)) (.fork (leaf 0x1822f45d89d) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b235c64859)) (.fork (leaf 0x19e27c4788b) (leaf 0x12f82e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x18620c21803)) (.fork (leaf 0x1e62dc59893) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1e23b4758e5)) (.fork (leaf 0x14227c4e891) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0xc658523e)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ea3746a855)) (.fork (leaf 0x18624c41803) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1d239c728c9)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xb5d64234)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x13e2644b893) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xde19c27847)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0x2023c4768b1)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13be704de))) (.fork (.fork (leaf 0xea1cc31853) (leaf 0xd55a3246)) (leaf 0x1a233c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 104 [103, 102, 100, 112, 72, 40] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(inc h 6 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 1 5 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 41] (by decide)),(inc h 10 5 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1c234467891)) (.fork (leaf 0xfa1d432855) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1d62b4558a3) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x17627c4e89b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x14227c4e89b)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xe214426849) (leaf 0x610a212422843084)) (.fork (leaf 0x1762d459893) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1d632c5586b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xc2d7e23c)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ea35469895)) (.fork (leaf 0x2022043e879) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1de2bc5388f) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ba2844e81d) (leaf 0x11e635270))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xb1d5c2b6)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x16a2744a893) (leaf 0x107607262))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0xd1d9c244)) (leaf 0x19a32c6288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 5 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 0 4 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 9 5 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1021e43b859) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11762744c))) (.fork (.fork (leaf 0x10c15f) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1822f45689d) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1be3746d85b)) (.fork (leaf 0x14224446889) (leaf 0x130830))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xde13c1780f)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1822844e899) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0xc9d8c240)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x11e23445883) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1822c4578a9) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1f23a4728c9)) (.fork (leaf 0x14227c4b81f) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xb9d6c236)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xea1cc32863)) (.fork (leaf 0x1f22e45b899) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1622a453889) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xd8daa248)) (leaf 0x19e32c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 94 [96, 86, 78] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 7 3 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 2 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 11 5 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12581a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1622a452889) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x13225c4a889) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x2023e440879)) (.fork (leaf 0x1822e45a899) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ee3646b897)) (.fork (leaf 0x15623c45883) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1e22c457891) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1d239454869)) (.fork (leaf 0x1be2fc5089f) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0xbc5712e0)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1e635469893)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1288a0))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x17a2744d895) (leaf 0x118629450))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x1be35c678c7)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1f63746d85b)) (.fork (leaf 0x16228448889) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xea1541a815)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1da394668ad)) (.fork (leaf 0x1c22844e891) (leaf 0x13f84e))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0xcb58f240)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(prev h 3 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 7 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1c2344668c9)) (.fork (leaf 0xf21dc39867) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x104147) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1d62b45588b) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1762744d893) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1da394568a5)) (.fork (leaf 0x1f62ec5983b) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b235c6a859)) (.fork (leaf 0x15e2444788b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1e62d459893) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xc3d802fe)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ba3646a855)) (.fork (leaf 0x20220438841) (leaf 0x12a824))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1de2bc4782f) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x17a2744a81d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xb355f2bc)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ba36c6689d)) (.fork (leaf 0x16a2744c895) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1722dc1c837)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1de39c6786f)) (.fork (leaf 0x1ca2b452825) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1021c437851) (leaf 0xd2d9e33a)) (leaf 0x19a32c4684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(prev h 5 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 0 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(prev h 9 7 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1a233c66891)) (.fork (leaf 0xea1cc32835) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x103145) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1762bc568ab) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1b22844c889) (leaf 0x110619430))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1ba3544e895)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x19a2744688b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x5b036)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1be27c4d81f) (leaf 0x13c848))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xc05792f0)) (leaf 0x1ce33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1e636c698c3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1de2c45782f) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1d239c53867)) (.fork (leaf 0x1422744a81d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1ba36c6a8d3)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1a626c49883) (leaf 0x105603262))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1422741081d)) (.fork (leaf 0x1ee2dc59837) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1de3ac738af)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0xcf597242)) (leaf 0x1d636c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 4 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 8 7 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ae354698c3)) (.fork (leaf 0xfe1dc33837) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1d62ec5588b) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1ea39452865)) (.fork (leaf 0x1b627c4d88b) (leaf 0x115623444))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1b235c4c859)) (.fork (leaf 0x15e27c4780f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xe615429843) (leaf 0x15222414809)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x14227c4e821) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xc758730c)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x15224444809) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1f63cc758db)) (.fork (leaf 0x1622bc568a9) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e23a4738c9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13a844))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x11b806)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ba3544e85d)) (.fork (leaf 0x16e27c4c897) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xbe16c2784b)) (.fork (leaf 0x1722dc5a839) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xa612c21803) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0xd65a5348)) (leaf 0x19e32c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 6 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(prev h 10 7 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfa1d439865) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1e634c59873)) (.fork (leaf 0x1d22c454889) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1422644a889) (leaf 0x134838))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ba3344e88d)) (.fork (leaf 0x17e2f45d83b) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1ee35c63897)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x85)) (.fork (leaf 0x1622b454831) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x1f63b47586b)) (.fork (leaf 0x17e27c4d897) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x11d80a)) (leaf 0x1111c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b635c69853)) (.fork (leaf 0x1021fc3b86f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1622bc5382f) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x17a2744d81d) (leaf 0x1378be))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1da3ac668cb)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1f637c6d85b)) (.fork (leaf 0x12e25449883) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ee2e45b8b3) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1e23bc738af)) (.fork (leaf 0x16629c51883) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0xcd593242)) (leaf 0x1d636c678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 4 0 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 91 [92, 89, 123] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 8 3 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1a233448851)) (.fork (leaf 0xfe1dc39837) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1d62ec578ab) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d239462865)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x114621440))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1822f45d8ad) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1f23646b8c9)) (.fork (leaf 0x15e27c4788b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x14620c11803)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x14227c4e899) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x11f88e)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ba35462855)) (.fork (leaf 0x14624c41803) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1fe3ec798db)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xb5563234)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1c23746689d)) (.fork (leaf 0x1aa2744a815) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xda19426845)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0x2023c4768d1)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0xd4da2246)) (leaf 0x1be344678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 1 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(inc h 10 4 (by decide))⟩,(up h 103 [104, 101, 111] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1a233c64851)) (.fork (leaf 0xf21d42a835) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1762b4558a3) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x2023846c8a1)) (.fork (leaf 0x13e2744d88b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17e2ec5583b) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x19a2b44888d) (leaf 0x12e82c))) (.fork (.fork (leaf 0xc214426849) (leaf 0x2102202402803004)) (.fork (leaf 0x1762d4598a3) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x11e88c)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1aa34c62895)) (.fork (leaf 0x2022043f841) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x112a23)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ce31c53867)) (.fork (leaf 0x17a2844e81d) (leaf 0x11de34270))) (.fork (.fork (leaf 0xe619431823) (leaf 0xb155b2b4)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1aa2644a893) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xee19c1b827)) (.fork (leaf 0x1ee2dc53837) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1de3ac678af)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1408d0))) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0xd159b244)) (leaf 0x1a23346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 0 3 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(inc h 9 4 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1b6354698c3)) (.fork (leaf 0x1021e43b869) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1b62ec4d893) (leaf 0x11762726c))) (.fork (.fork (leaf 0x10115f) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1fa2f45d89d) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1b23544c859)) (.fork (leaf 0x1a224447889) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16a2cc52835) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1c22844f891) (leaf 0x13466127c))) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x120890)) (leaf 0x19e3346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1922a444809) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1622bc56831) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x1e23a472869)) (.fork (leaf 0x17e2844f897) (leaf 0x125643484))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xb956b236)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1ae27c4b893) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x20238440861)) (.fork (leaf 0x1722dc54839) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ea3cc69873)) (.fork (leaf 0x15229c52889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0xd85a9248)) (leaf 0x1de33c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 0 (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 94 [93, 78, 126] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 2 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 11 4 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xf21d439855) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f63cc69873)) (.fork (leaf 0x1d22a452889) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be36c6789f)) (.fork (leaf 0x1722644b889) (leaf 0x10e615266))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x2023fc4087f)) (.fork (leaf 0x17e2f45d8b3) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x19626c45883) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1822c4568a9) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1de3b47586b)) (.fork (leaf 0x1be2844f81f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xbd5732e4)) (leaf 0x1ca35462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x104a07) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17e2c4578a7) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1de3a4738a7)) (.fork (leaf 0x13a26c4681d) (leaf 0x118e2a452))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x1ee39c6b8c7)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1be36c6585b)) (.fork (leaf 0x1a22c448889) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x13e25c0f817)) (.fork (leaf 0x1722dc598a7) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1e23bc758e7)) (.fork (leaf 0x16629451883) (leaf 0x13666527e))) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x121812)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 93 [94, 95, 89] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 3 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1a233464851)) (.fork (leaf 0xf21dc33837) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1d62bc558a3) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1762744d88b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1c23646b899)) (.fork (leaf 0x19e27c4888f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x11620c05803)) (.fork (leaf 0x1762dc59893) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0xc4d82302)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ea3646a855)) (.fork (leaf 0x14622c41803) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1398c2))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xb4561234)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10960b414))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x20230440841)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0x2023c4778e9)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xee1d439863) (leaf 0x123896)) (leaf 0x1a23344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(prev h 5 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 1 2 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1c2344678c9)) (.fork (leaf 0x1ea1d439835) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xce12423843) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1d62bc568ab) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023846f8d9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x17e2dc4f897)) (.fork (leaf 0x17e2ec5983b) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x15a2744888d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xe214427811) (leaf 0x6a054)) (.fork (leaf 0x16e2d459893) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x102139) (leaf 0x1f63ac658ab)) (.fork (leaf 0x17e27c4b81f) (leaf 0x12be50278))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xc157b2f4)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ba354698c5)) (.fork (leaf 0x2022043f879) (leaf 0x1298a2))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1ee39c6b877)) (.fork (leaf 0x15e2ac5382f) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1de39c63867)) (.fork (leaf 0x1422744681d) (leaf 0x138840))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1ee3cc6b8d3)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x13a2644a893) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xea1941a825)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x122894)) (leaf 0x1d636c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 27 0 0 (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 4 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ae35469893)) (.fork (leaf 0x106a0b) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1da2f4588ad) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x17627c4d81b) (leaf 0x1368bc))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1b235464859)) (.fork (leaf 0x14224447889) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xba1340e80d)) (.fork (leaf 0x17a2d459835) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1c22844f899) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xc8589310)) (leaf 0x19e334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x15226444809) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1622bc56891) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f23a4738a9)) (.fork (leaf 0x14227c4d897) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xb8569236)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1338b6))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xba16c2a853)) (.fork (leaf 0x1822e45b899) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xc614c21803) (leaf 0x1f63d479873)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x124898)) (leaf 0x1be33c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 90 [89, 94, 26] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 6 7 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 2 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfa1d439835) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1b22644a889) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17a2ec5983b) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x19a2444688b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x87)) (.fork (leaf 0x1e22c456891) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xbf57723a)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e635c69893)) (.fork (leaf 0x1021fc3783f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1de2c45788f) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1d239c638a7)) (.fork (leaf 0x1422744a88d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1f63ac6d8cb)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1f636c6985b)) (.fork (leaf 0x16625c49883) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xea15422815) (leaf 0xbe16c0f81b)) (.fork (leaf 0x17e2e45b897) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0xce595242)) (leaf 0x1d633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 4 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 8 5 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1121d1)) (.fork (leaf 0x1ee1dc39867) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1d62bc5582b) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1b627c4d893) (leaf 0x114e22442))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1da3ac568ab)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1f23646b899)) (.fork (leaf 0x19e2bc4788b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xb615429813) (leaf 0x12222408809)) (.fork (leaf 0x1e62ec598a3) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1822844f89d) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xc6d8623e)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ea3544a855)) (.fork (leaf 0x18628c41803) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1fe3ec758db)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1d239c728a9)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xb6565234)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ba3546689d)) (.fork (leaf 0x16e2644b893) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x102159) (leaf 0xa213c2684b)) (.fork (leaf 0x1722dc5a899) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xa611c21803) (leaf 0x2023c4748b1)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x141852))) (.fork (.fork (leaf 0x1e61d439853) (leaf 0xd5da4246)) (leaf 0x1a233c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(bitC h 39 1 2 (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 6 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 1 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(inc h 10 6 (by decide))⟩,(up h 103 [104, 101, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e234467891)) (.fork (leaf 0xfa1d42a835) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1762b45588b) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1b627c4e89b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1762cc5583b) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f23646b8d5)) (.fork (leaf 0x15a2744680d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2402803004003004)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0xc357f23c)) (leaf 0x1ce35c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x2022043c861) (leaf 0xeadce252))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x2023e47a8e9)) (.fork (leaf 0x15e29c4782f) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ba2744a88d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xb255d2b8)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1aa2744a893) (leaf 0x10760740c))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1622bc1882f)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xd1d9c336)) (leaf 0x19a32c6284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 5 4 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 0 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 9 5 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1b635469893)) (.fork (leaf 0x1021e43b839) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1422744d895) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x1ba354668c5)) (.fork (leaf 0x17a2d45689d) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ba36c6985b)) (.fork (leaf 0x16224446889) (leaf 0x1308b0))) (.fork (.fork (leaf 0xea15429845) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ea2e45a835) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1c22844e899) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0xca58d240)) (leaf 0x1d6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b235c69897)) (.fork (leaf 0x13623445883) (leaf 0x12c828))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1e22c4578a9) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1f23a472869)) (.fork (leaf 0x1be2844f88f) (leaf 0x126645274))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xba56d236)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1c237c6789f)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xee1cc33863)) (.fork (leaf 0x1722dc4c839) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1722a453889) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xd95ab248)) (leaf 0x1be33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(inc h 7 4 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 2 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 11 6 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8fa232c88d03f6224a231ca93149e1b72230c2c70d4217542e6445f836a06aa22ec5f30cc9116e16385d50c3a173222cc79b1119115e44a8b47112511565258835111910ee308843a88a304b40d3444f94962a62226c35d089710b41fc443188622964549443d913a10f2221c3190606110615b82b904f110fe2068877087b2284154423f847e09e2041ca93085a020c0b8443b8be6173221cc66f165219a2217c42d085e1b8a20fcae10d85106e3c1896d127510664198837050d1036439820d10ed0abe15782ab04f10ad615a82b304f1101e144828f053d0fd67988f4086470c8c6b843f3864635ba1f5c3231ad90f961918d6a87c70c8c6b442d785ae322a1edc2d719110f3e16b8c8687930b5c64243c185ae320a170c2e118f90eb61708c7a87530b8463c43a185c231da1ccc2e118e90b961728c60872f0b9462f439585ca31721c9c2e518b50e461728c588713002c628438785de2ffa1c1c2ef17f90dfe1778bfa868f0bbc5fc434585c62f72174c2e917990d0e1748bca86832eec5df42f597762ef216fcbaf05ea0b7c5d0433f85ea2e7210fca8d043d083e544820e810b2a340424077951201da01cca8900710cf61898302867717b433643398ce6176c32043358f0225b449e432b8f0225b43da43259b0a1e7c6c343239aca00046b3431f94e6267a014c269005209c2175ca910c822c2431f42e797aa2f5c27542e598aa0b1c62b42e198e217e463942db991a323c16cc61915210b5e63f82c91901050e6218c4115a6306206cc0d91859002e0058c3d185a0b5400582ed05de30f40a18bef17fe304400582ef05c630f40a18c3f184a309c60c8c0d17fa0c7c5f642d598062b446024143985a2f945638be680170c8c0a182ef18020bb45f982eb17c60ba45e982d905ae0b6c17082e505aa002c79f8f3d16c5002e0058b7085ab0b545bf42e585ca2e22170c2e1172d0b6e16d8ba685af0b5c5db42d985ce2f120a1c2ef05da0b8c1748bbb182a305c6028bff17de2fc45f38bdf179a2efc19282df05b22e7c5d08b9b171e050c5c64325975e16245d5432385de0bb41718c291856306418e8c1117fe2fc418fcbdd17aa2b045eb431d9832300c5658c0485eb0bd45c582bd17190bd616c8b8e85df2fd40018bf685db0b8c1758be085c70bb417782e305be0b645d88bb317562e7c5d08b9b171e05045c642ef97762f02176c2e9179d0bae1758bbb05ce2f0a175cbd105d32f1c15f8bc885cf0b5c1718bb485af0b6c16b8ba485b70b8416d8b9485c30b941708b8685cb0b941738f3d1e762d82173c00b16dd0b9616a8b7c85c70b5c16f8ba285af0b6c16b8b9285b70b8416d8b8485c30b841718f3b1e722d7a171c00b16d90b8616a8b7a85bf0b5c16c8b9085af0b6c16b8b8285b70b6c16f8f391e6e2d7216fc00b16d50b6e16a8b7885b30b5c5c082d905b63cd47998b5885b7002c5b342d985aa2dd216bc2d705b23cdc79a8b5a85b3002c5b442d796ee0b565468b7280172a245b2400980122c1c00542d380122c1400542d180122c0c00542cf80122c0400542cb80122bec005400780122b9c0054005800a2ad400342c9800a2acc0034003800a2ac4003400180022ab400142c780022aac00142bf80022aa400142bd80022a9c00142a9951e2a2c550429f951a2a2454f428795162a3c54e427995122a3454d42739506002a132ca810015098e53e800a84b329ec005425594be002a129ca5d001508ce4f7800a846327b4005422f93d2002a116c9e7001508ae48b800a84531ecc00342278f62001a10bc7af000d08563d68006841b1eac00342098f52001a0fec7a7000d07ee3d2800683ef1e8c00341f58f42001a0f9c771000507c63b7800283df1db400141ed8ed2002a0f5c767001507a6306800683cf182c00341e58c12001a0f1c607000d0776302800683af180c00341d58c02001a0e2c5ff000d06fe2fe80068373172c001419d8b8e000a0ccc5c50005065e28a8006832b144c003418f8a22001a0c4c50d000d061e2858006830b1424003416d8a0e001a0b4c505000d059e281800682c7134c0014155899e000a0a9c4cd000505462448002829f121c001414b890a000a0a4c4830005051e2408002828711fc001414188fa000a09ec00708f6001209dc00708f2001209cc00708ee001209bc00308de000209ac00308da0002098c00308d6000208ec00308d2000208dc00308ce000208cc00308ca000207cc00908c2002a07bc00908be002a07ac00908ba002a079c00908b6002a078c00908b2002a077c00908ae002a072c00908aa002a071c4510011037622780088157110400440a18872002204ec3e30011026e1a1800881330cfc0044097845a001204ac22b0009024e1138004812307dc000408f83ea0002046c1f1000101d60f6800080df07ac000406983ca0022031c1e30011018608e800480bf046c002405d8232001202dc0f70001016607a800080af0274002405581320012029c0970009010e04980048083023c002403f811a0012016c061000100ae02f800080530164002402780560002012c0270001008e0028025000d00860028023000d007e0028021000d0076002801d000d006e002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x40fc4349858e03ea165c2cb0691183e164860e8ec30afc0324757857a00ba08fc2c9023d173616385cc82e705cc549417582ea2a4a0bbc177152509f613e8a948c7f18fc548474b8c822a4231dc63b15211d1e1698a7e850b0a1454a473984f62a5239bca1115311cae5098a988e4300245434719941a2a62378ca1515310fee5078a98872b0fec54c437f857e13521a0c00908a50b564e18417127102a61ca80a9189631042d98c4281531bc41bf8c2d05aa0dfc61686f101520d0460f8c07068e196c173834305ea1a2419f8b9915722e6a16acc19183a0b541a040a9980602a46024713839606ba2abce2b0aae38b2303ca99149a1aa43034711817202d413c470d8e6213a42b7407789d601da385ccbd0cf632fa1dfc3b5077e274c25b470986ae09e2383c00908a50cee339833a8df322d445c8aa48deb274c4d38b4b133d1a263448bac86ff0dfc61a466b8cd63c12379c66b1e051bc61bf8c3685cf0b9c5ec465b8cb62fa2373c9c7134d1b7676f89d51dc11b6e6ec82911bb51b6668586f31a191b5e71588a31c591b566a581cf1a911b3e68c8d1b1a16343467f8ae319ed1b2636e8a928d8f0c04564830887af0f5c54a46c184e22adc1364691817606ba347c30715e20c02023ca95046e0cbc023468d913e226c5524577906a20e4225c44b153114fe549817b02ed0c36186848b86520c221c4ca9309fe118a1c1c61d0c460a1a0e7c1cf0ec22a4a198c32f06620d1627f859c863b0fe454c42ef8bee1992176c4b305030a0454a42e58c6218cc14342e3857a122a170c62d0c4e0a1a16bc5e315210a6641f883b050d03666ec82991bb5002e346868f05ae0b841748c6f05ca0e0c1a2800b05c60bb41778c511882314c601831d01b23014621853f17ad03665ee8bf101b23014621857717cd03665ff8bed17fa304c61280d918710d161a28c0d0712050c61043838712050c1c18c251876002c629468f85b63262346cc9b19550e5e16d8c9685d30e5c346837f18760ba41c18c268d1b313c1bf8c35185a31346218ad518810dfe1748c2318420c741a0c2df18110ba616f8345181d0b7e1bf868d0d1e0ba41a0868905bd1a3e1738bda8d1b196c5f54689975612cc5d446859aae001c6ac46839b2600146ca46819b4209146d146779cca2444733466f95223b544e28ed68cd73c0420b8efe8ccf3c841698f22870f3ca40048f2a87070d1460983870cb60bb45f743458706199c17383448ccf196c5f6417182e22a4a32eca930bee1d4437241939a16064c686465b97ca14045f3446d952617dc3a8846c8caf12442b546558bda19aa329c8ed11ce2a92200c41713ea1002325c001047a192a326ca6313762682325c20103f1191e18d84e50add18f64db89a48c73146c248848a8c6f210c26f84d48af715ec2b746358bf2140436c81708c33146428d82868c1b26d44d2445d88ba0a1a305c93d168224fa304c665037e19a2303ca99141a2d54509417982f22a4a302c9a1166226a21fec3fd1531180e29a86018eaa1672023ca95080e0a7c023846a8bff2a645258a0c8bfb18f45484417944e105c54c45c38b860aa22fdc0bb065e0c122f2ca231429176e39c8a908b9f0ecc1db8aa28b971cd454845c986d20d9c13c45c7952a244414245c590ee2d0443c45c38b4205a42ce45c1912e11d444645bf82fa05da02fc17102ea017c2dec17f053d16ee4b7896b12d225b415485bd0b7e2a922dcceb512e23ada2d6c4070505165e4da87bf1341164e0ac8abf02b9164626f856a8b0b1be437a8aa48ab719b4586866a8aaf22cc45682a88aa317744a1454b8902283213fc27f152915266618cd48a8f342c0c18d0c8a7b184422e44c38b5e16c4261453394962134294c79b0a2b225c58c889082a7054c0ce82868a270d4c2384511912e2c6c44a449795261d6c27c86ad092d11be26b846e8a1f175c2e6450d8be625720c3c167030e168a285cee9059e3baa284c7350e8a06a223ac18508e9141e0e481a688ff1cd423f4505920a115a281ca11167a285226cc30515ee0c02269cdfd1c25134673982cb1ce9131e78584c6899f10f444844cd95f20ffa265c6e71525132639a851d14ea188424c8728897b2a541ea827e8977150c2a884bd09750b461688f14898f0b4478944c592d625a455244618c2217cc23044c3948a28ec55244a7869a129a260c7550eca069a25fc5a3097b2c342d244bb8a8615442d144b9952218f40eb863a896f188453a89a6892f125c54944b58a321352258c5dd055112be54a83d5050112b634d85cc895310541fe44a7953210b4238448f94aa123a252c6750cd9128e33a8679154912864578aa485a33c3c1688f10893717dc4ae44998d621abc1434497949a123e2fb86dc8903213c240448d94d22a1a23bc6790ce611dc23282a88913167458e859e890f1ab43558286890b1cd428e856a811318844d34019803202220b1c163050d120e30b89aa89032134143447f8e8a06a223ec665165a199a23dc56b163a15a210fc79f043d06560ca82a888f32a4431d8b2d0c7111de51e8a47154911c62388a9888eb08a415444738f0a288c49c447188260ffa237c8550d5a149426a446d95261aa452686dc88d72a541418aed04fd0a0e1418a9488d30cbc54a446795221cd43108a91093a26f431d4247847608d413c423f848e) (ReplayFast.packedGroup 6 0x33fa445c2291129065627f889308ca06542d1488389ce21f2440c495050d21fe49c81e3128121be0f481d50dc9219e2d38b190b4121562d584f50b45214e20a8394909713ec1bf484187860eba41fc8ef093a20ee274873f0ad520be30b8a90905b0aa421e84e710f120ae54985f709fe295436448298b56138c2b74647863216ac3234827815a02c413c482582e62b640ba4823850e18a417148219446105c1fe45a989e616ac2d4449389260b8a314c6290c4a0a1a40fcaa5098a26fc49e481d839206ba30fc61f0c360a1a40dc4f30dee1b7a40cc49505c5044e0898348902f09ac575826e902b186c287481389ca16ac2b748118a6a237c27285ab0e6a15ba407c5df0551203649f82151271202e39788098c421ca2403c0fb04f120164b6896f055113b627684d4900718844db89aa8f4f090405887a68e130d54384480183fe1d923ffca9908260e523fec2030ec91fee08883488ff30d941b182788fef0d6c3d4c41108051e9e019812b0ead1e96296837e8f4707c44ae46559d7219523d0ce931d551e767498ea487cb3a1472d83e48f3338c472247979c0e38823c9ce071c351e466ef8df48f170c946e447899b663722342cdb31b9d1a0634286808dab344469246899a2234aa341c3c119f519de6728cfa8cdf3394680439987323352026c04d196d19ae6508cb68ccf013465844ef994232c225ac4ef096a1ea474344ef8cee3a5225ac4b507ca1e9c72e44b5895a1e9472344ad87c61e8c71943e387421e8470e43a187421e7470443a186861e646fb434386861b546f04343864a1a0c6e54325864a0d0c1d083e31af50c961928db4868711dc1a187971a7911de23787931a4d11be22387911a25111e1e0878b19f90f061e0878919cd111633a847687830e643448cd687330b6c1e08cc485b701341cc8cb2809b0e4416d8ca2805f003c00682bd009a091c01744378c4a0b1c2f985d909590f8642784dd057e1a8c27d84b483c30afc277846e81170784045407d886e01f21d6c44707c1088e2238222842311141084079888a01e216fc2df07590bd616f8c3105ea19bc624439185be0e443338c328a17142c33547af8f5e19aa3d9c50b0f651fd63d787b28fe73acc76247f19d623b123f7ceb31d851fb67588ec28fd73a3475047e99d1a3a7a3f3ce5107e51f967148e3e8fbb389c71f47d99c5238f23e8ce271c791f3e6fe8e148f9b37546f547cb9bae37aa3e4cdd71bd91f1e1e78dbe864734c419147c39a660c8a3decd091a391eee6838d1c8f73342468f47b799ba33c21edccdf19e5002e0058cce875b30c41c842df875a0b7c60543ad980e307a1c3cf19070d0e5e78b8386867f3c5c78e40a9815232e2005c0a9001632ea174c33f194902a63db839707b60eb405482e918d91ede19f8ca88f6b0cfc65343879e360e1a168cf0d05a119ae77e866a8f673bec33546f39df21bca3d8cef70de5142e769850a8f5f3b44285465b9d9e196a3d6cecd0cb5195676586548f573b2432a46778f523a0a1f9ce6307e50fae73083ea89a3397c26886771cd913462688e7a8f531e9c3d48e590cee39a23d4c4d11ced1e9e72187a59c5e1e8e70c87a19c0a1e766f987999bba1b566e38683864a36c21e7cd81079d0f266bf83c8875335f41d446819af20e82192c3e30d021a0c6bb83251b111a0e3418d968d031a046d243239a8a0c8a1c9cd4107250d1e69f83468d0b34ec1a143e38f2e0f8c3428d390daa3532342c6851ab51e5e69187939a1e1e4667c878b99c61e26669868999820f06657839985b6327a1c8cc4705e90b6e33782db07820e646338c4507210b6e16d8c908cdf30bc333cc0718350b9e5cd82e687eb2e64173438787ea0e1c3338f26870f0e1c79743f587ea19bc3338f248cdf0e1c796450b8a163b9c3378edc8a17142c778465b8cb63b943378eda8cb7142c77746558caa3b8c3378ed88cab142c77643f387e619dc73843f389a239fa1f5c3eb0cee39ba1f5c4d11cf90f961f286771cd50f962688e78879f0f3c1f283251b210f963418d9e879f1a046d643c987920f3c1928d8e879f1a0c6ce43c98d0236aa1d4c3a907920c946c643c98d06366a1d4c6811b510e861d083a9064a362a1d4c6831b310e863408da686470c8c1d086d51aa90e863428d6287270fcc1c986d51aa50e4e3428d60868f0fac1a386d51aa10d1e3428d5e86870f941a186d51a9d0d0e3428d5c867f0cfc1e780a918d60ea219fc2db19290bd617a83c907420e4c63442f585b6324a173c3470cb60b9c1a182f5067e1a2226dc5d90d42173202fc05f152503ee1638123022203ea26ac2bf09b61352320c6730ca9019615f806700c918e618c86468bc72a444db85e30c8118de15f85190c6d179615e86388a1f0b1c28745bf8bca2a62085ca93021616fa0fcc00104020d3c0fc448d858e048408980fa8013002424645918a4616423b9c2bf09691dc64d889c713490ce619c8a9086570014195443b858e10ea226c44d1531114e1e88009065a114a3b7c56d162615ca382c1a915ba06aa28bc4e700061c1445c851687ff0ffc54c409f8006027a3b6c3ff15310fe61fc8a988dcb1b9454946e18dc22a4a371c6e315251b7e36f8a928ed7001c3b546438c862a423b4c0010ee50b3e16789f0889300143da42d385a611223b3c0030a2d021628080848ecb))) (q (ReplayFast.packedGroup 6 0x224a593c7a9017e2292592c0bf04f12c8e24e849f04d12c861968308962f20d454c4b158166035a588ca9109222a122ecc5d90b9918b6255862c961f2a4c0e4811102f12c1e4b6879512bd2c1649782a8960720cc3cd87988e8f28d43a34b018f2a0aa257dc1b502b52be64e682868fef0d641ad82788f531ea43fb835904f12bde197830a939b04c408d869513992bd624f863a95e71f9c3f442a385460a9c5514041807e01040ad4af18faa1f4c436497b9c6a209653f8e4909a1015e4bd8eb680ab2094549405380a6015c0ad4043808601540ad4aed8ade2c242b84ae98c421cd443687288faf1f5c13889e9152921b635386a5050d21ae435886d12712b9e0f382a895cb28c43a342a79bb20a9c6ed47998efa1da2151cddb0546376234bc79907c9149646f88d689bb149426e8697158d2b864e982e1133d2b762f089b712712b6e548849d0e8a18ea56cca9319ea1b6456bccff1a2900263b180088b7b05f42de4ad5855a10542014ad38bba24e2568c0b314252b2e33985eb0cd92b2654c842d07fd123e2478a9288c72a4c27e86ad08c521264228849050d2b1e42484fd06fd0ace159823583fe08d44984ac5944a282a367cd1b0d9e33d467f4ac3900a258a560ca4b0b7d02de05b875685c7185424882e2883b107437182a8957f18542f24ab984da2ba413540d594fa3a6a069c0d501a6055a55bc4e50551044e0918112956b17e41a44ab38d522ac65278a16955f1d4c3644aad80a212f2555c9651652257a554ca2315392a9e39a8a9095431cc4274856a953f1a7c5148a16953b24ec591894095371aa45268a16952f1e6c4484a8f8f361da214bc297154507ce5258a1682c7053c0f98162951b0c5415888a49517293438c49258e9e24921d8c3b110812a262d582a8950f168458b85a480c3055c030815a821303f40848348950b2a442f089b70c75275e20989289163268c43a46dd8dba22c23d7c6dd0f5d12d64eb8e8107ea0b9c46284b51d491f9e4eb87e687cb3a044eb83e48cab1b7432a47ab8dba1eaa541c3f51d02275c17388c5096a3aaa268c9d709a11ed61fa87b48d032314340432587ea231417383251b9d0ea646283a888df0fd4173846f1a550f2646283c88f8f23143e342e987ea0ba2026c2e707ea0132054c3f501510e8617388c507ea0e8470d478b85ce0fd4462878a8d070fd41738682888f0fd4173844687c70b9c46283f507c50d0e17383f5118a0d0c6fa466785ce0fd4333447787ea0b9c23b4a8185ce0fd42378d2487330fd4173839885b70fd417382da87230fd4173839082870fd4173814287830fd417383c11a011ede00587b687b7002c1ed47f58dba1fd2285c6dd0a151ece36e87b28cb71b7432d47ad8dba1eb23f5ce810fd51fa674087e887d7275c1f543f393ae394c1f94a7f9d023a2253ece811d1529ee2918527050d29b608a834894d71cc451d4a618242049413c4a5f822e05da316c51b0c5a124a52ec12d025e09e252dc5471a3129264d689b31549290e35286a70ea217dc3d182870c52052c1774a3b8eaa18ac3944a3990ea2cfc43b4a33949a28b651187368c872a443218b230bf9289e68581911a192886147803504dd08f611e824304f1286e54c86a9149e1c6250ac4f71121284e0da87049423310c2d98c40941f300c2908c04941b0b5c2f0815e9417201449f4a05850e1df44a149ff824e07240d64169914205a444949fb8f060aa24f8ca9109221cfc31d49819d6a260475b49ef839602940d549ed85ce0fd416d870b0a9127ae53986f093d30a2c1468aa293cf101c10c828493c72a5436d8de6870f0b443d884c7070d278636f8b350d91277605981b50e0926a64da89a893b71e7c2e3452f8efa24e2005c3f5193614bc00543f598c60b5c63242e795220b9c24f83f493af395c4798e54870f3c7c1c3452f85d202a227cc52f09f20dfa4c1c3cb075d20662558818808b02cc45d4031808a00c43ab498193062604154492f925e258a4eac3150615274610b81f7111d22be53788ae939b0a1c2fa845a939308340fa8896938b085c0fb8896911707f444549bd9532293c39b49b98b5e16c455249af8b5613cc2d349a3962621ea4c2c217041221d24b9c5ab09e6168a4abc3cd075d1dce27c877292ab049c4a9c1d1034d080e101893184361d92244c4ff091124be0fe895c8b6b16dc2da8aa4925b292c486492b89fe1ba2149c293053d24a621684029187072446149278ce60aa2492c6750cd1248e527891d89fe223248dc7750ed1107668586fb1a190bd63858cc685bf0ef420e82d282870b7c0a182f49233378c48bcdb71b991a2e65e868b197d245645c85fc921b10f428a84570f2a2432489c43d0a29243627a82a8921717b44b181e70cd9241e45084f51125240674b8ea891ff1bfc15448fb8f2a0aa247bc33f072d23d66708ce891db2a4c2f586e503ca19b2475c16d0551239e20984028dc7342c37f8d0c838b1b8c0e286c891cb1e144da887e849f093c124827891c7225c0c2888c91c31e144a148d98b9a0a1a464ce231c7123166b987871ae9230e09381a6843b08743b248bf8396069a45dc315060522e64d889bb154922de1c189a0916b274c17748b39d5a3afa458c7f50f5a0b443d8833f098e0e5a457c9d90e4122b637782a89153074c55148a5860e2bcc18148a399d2) (q (ReplayFast.packedGroup 6 0xd0e6688c41141e37141a14387988a1ecc1c34c518a8e33d20cec19d1271313e16b893a989b345c6708676989726dc31089a08d131a241a34c4985ae044a5adca99144a2d6a5e7c101179d311e4da89a090171d4c349880a988b3c1c52b8f08988337bc41c8df087b7334466d83da987f34143674aad955a2a5261eca9914ea1caa585c56f161615ca0c8c191031a0a7a61dc83111be21da52dca9319ee340c52d4c39953210441568394986f02cc18c8302986b04ec3ca88051555301e184831b180d2bf654c8afd07f130ce75d8e1f18633aa4617ce3517c130ae13b8270985303547564c2792da2502612c8df10f9308e36a86809843127c5484c1f8f261a5a113c96d153907de0fb8227155530765338a7115492b5e670854719d22b5a0fdc1fb04522aaa60dc7951556305e1148514982b0484092844092130cbc0538304915f24244574769850e21243b44c1385760c02608ca9507aa08e439c4c0f820203ea606ca9507aa093439c4c0b8b7a05e21c8ca0f07212f2e6758cff1795302652c8dd0980f13a44384c058f7e1f141434c0389d6055a600c9b512812bf657e83fc97ff1a6c34e828696a721c45a98874872328441c84bfd940a0c025fdc4ff11312fe6275807310e92d3e4d38b4f13492fde4e989a497eb073c38b81a697e7121c24c8bd715252fc63fc848c8b9b18c42e64bef92c22d1c4b14bed831217125f5c12302561102188c32906220c125f4c80517cf1774305482b95261d6c4154b73861e2dca5f2c3471a2a34a25f1c05b02e12f864128e9697bf17dc4b34bdd89d22f721a3ca7d068d1a0653e8680872729f41c947c394fa1f0a191ca7d06451e2e53e878a868729f41a14bdd945221ca5edca1913712f662ef8a888e131c241da83ae91ab2354060830297af07240d3404b8172012c3ab4ab1908e2ac22b5c8ef093a15aa5eaca99145220d439b4bd39ba6278a5e8c51d0e621ca247acd190d9e1b6447a4bcf8842055a5e6c3b9076a182a5e5c5471a292b9e573874a85a7103c1694bc98eb617dc37442938b723aea06ccdd91bb603641494bc7944607ca5e2c491050d2f0e49385e105d5035e03680d6978310f45bb84f708ad2efe2728b76956f2adc21f4bbd89560bba5bcc89d16f12eee56188050bda23ec4b24bb9900a1e544b24611823604c430885d70be223625dbc18102f62a8a00bc017002211025dac017002211025d9c6a3142d2ec62fc8176975f185c5484abb952a0a1455d82808d471a843518286975b19cc3074bab952a0f740288738818b17d42e640c3818a030c1374ba993a60e744d34ba79532214438c4ba5936e2a425d1c8b71612204a41eca9914e620f253ecd370e8a34d2054ca7d01522b7c65a40a98152332a56fccbd197e2b7c65644938a4e124a45dc2ad11752e862f0878512712e7e4b7880509ca10fa1ebc3d70796258a5cec1cf035d2e6e548872f1509144e2898a98973314b42988286972f2a54028832f0e712e5624c8a16813f137c1bf4071911a2d44447405391a209141814043853e16f403880418086014c020809e97270c6c43b49fb846e27ea5c8c7530a3a168a404ca750ea614744044b8f94ea0b943a98b8d8a3a1ca25c5c84d08b12e2641288a78dae38d2250c8a709412e1e4e989270c2e19c25c2c9d308f92e0e54886730bba1d2a5c0c90512220c125bfc5f713a62572543c4ff16fa16ec26288fd150d2df63a685af0b4d2dee039815696f31e0c4584b77887a0aa43ca88968bcb04742f24b75900a17bc4af4b73862e2a8a5b8c1b5016606a24fdc31306110bbe3ad82ee916f13942d5857086c3288c4028a0b155217744fd435f86be0d84502483d907a22da4aac0bb12a917961c185e496df12442b94b6d9a1606346864ae38fa61f542434acd93a6120a4a4c1a9159a06b245bca2312911ef64db88b68f731ef43dc8d0b1a1a340c67b8ae319e92dae2e483f89677289449c4b258faa268255fc1b5035d095649c8255127929fe20b8a231591252654c83fb16761bc240dc10109191fae6168a0f02851fa64a48a93098a20144a7881a8fcf1f9c3f543f387e61faa1d4c3f30fd10d1e1a383a894fb02a466647eb94fa1faa268ca7d1d390f3e2688e311c950f261e488c5079e3702535c3c91b7929661e48dba89a3134453f43eb9c9e0faa502c0bd164910d652c843515251d163a28a908bb7187c2ed872893cb288c502427b952a258c4af89e50f3e09ea519c11d02321f5457049eb8a3a29aa124c1b50166049c40e420384920aac101400993b200224e6c9eb1531268e5198a9892631a7427087a48497092c498462d8f8a18b24c2c13713990ace1b182b2864312ac55f411386c2044a10bc209042e268c4c242df86420b7a30dc69b0baa186c2e64b69882e27dc1fe4b6785b21c7c0d3420f8f0e083a17ac2f50cd71ed433547d78f822d843eb49e193c22a4a5b2c7d50fa60a1a5b1ca4b0de12d861de83bb15452d7e4888309049a2a525aec35f06c209e25adc69f07f52d66402860a96ab2a642e48394969b02fc1814b4b8bae2a425a4ca23153128b654c8835149628b2498c35f12612d1672683ea968702fc3fc460993a6182259fc83709f6115a59ec04f0ead2cd60db81b115452cc614382e10be21a542ec4b2f965e2a623fec7fd04f12cbe41a8a290d3226f2596c835149e) (ReplayFast.packedGroup 6 0x1fac30b8025106a0e9c4e987450e6a2c240d681a91292073c06583cb1529032e5258c1b0d5e22dc42a80cb120a2d7a200c9d3177600941ce83a7074a100404dca4b152220d404d85bf09ca29d42d58c7e97770f2c54a47eb87aa2a52200ca9111da185c0128835074a0e9c4e984010e8a1cd40d68949039e1fac1e58a948fd7292c60d86af10aa1d945d14401952a10023b2c911120a1b1a357c33b0551100601283a707460e941ce8983106a274c2008a9114ea28ec35786b113fa274c636880288032dc4409809b94962eea012ca91004a1cd46908c9b05d202a4632873f19c233b420083a70e8a25243f582f518c630b45b88c19142227b46758c3f1a5a0e4c04d88ef1b5e29641d288f3073a00a413883db0f720c8c1e4866f0746214c7008e411dea385c47686d7195a1c2c2238d17152a34a44c186db05120d1c75187cb18b6371448c8db709a61b546338bd30fa21a047058c610f12387c70787911c6a388c3c988251c721a5c74c8b4505263aa41f984d11d5a1fcc256cec10959026e1d38a991522009439f873516e21d1458488b7035a073c1d18853073a0e944e988ed0c2e026c15d8a9513061d9430b81cf190a13ac5df841718892efe5df876c990b0cec54c8aed151210f421f8795190a14523b2c33b1526295427f8b01099d026e54883a7074a0e741d180250e6a1d1454c88ed0c2e2dc458488b7035a073c4e983f90862321c54c8a91004a0e8c39a8395081e105c1fc843101420e9c1d2839d08021d140d680dd10a611fc4e981c1089a2a544208c450eca026c3168418990f2a4c5658a95130617dc580895c977f05940ad4509922231e225dc43d08ad10363ca8514831f070c0d881ac81932a243b74025874610044298a9915220e741d289d3190e009415d8833106e0e541c18417082626dc61381bf05522a5406488f311de1ec2064c4e516a232242844025977e321c1d18853073a0e944e980250bee2a4430b8a55136e2e0c25d8bc109ca13dc488840d11e623bc63c8b2304d21d6c064818f0edd32263c28870942b228450a4c8787962a5204fc6a7013d320625185e2977f0e8c200885315320e741d28a93177e0aec2bb8c8111e623bc3d88a949903274c4198a91106e0e0c54c83a305760e5420989b7037e105c6138c8109ca0aa2640c9d310662a4441b838315320e8c15d8395082626dc0df8417184e2d44200839d074a21c43c282a90a122a525dfca93004a0f2c54a45098576191c3d840258746214c4e98bbf074610041ce83a5074e2a444798b230c2e2a644e989b70c760b5c54a88ef11e609c413487b104ee31e40128441069217e4083850917dd2efe5df84e509752efe1d1885313a6103225dca910c2e26dc5c182a90f2a12ea284c40700062012206ca910c2e26dc20644bb95320aa44028b79190a2592206c5c5087a06fe548896f0bba2fbc0df82ea880314245488bbf10620e9c39a8745035a073c4e988ed0c2e2b2c4a4847f0746237c54c890509fe12fc0ca885305fe12ec5448431080210325dfc5091522185c4db8b83177d31fe2ba88f7164606d406581a8977f20c452a8905178122fe05d88be8a132a4454983a7177e142463f4bbf95222a4c54c83a31062185c4db8b8311be2efc216876d082e10546374bbf95220e8c5df8617136e2e0c4e989ab087a20c446f8a9910a6320446585c5082e1394643876c98ff0e8c41888df13a60bfc2268c7e990f10c45bb4bbf93a60e9c1d183a5073a2a544c18c5d1062237c54c8bbf190232162188c83882e1db25dfc43d11be214c4638bbf0b8932064298c7098ff214c17f8395082e31c20c7c18f0dbd24666e28a951b5e1b6c48c4c7d91e6237c181409f89fa027a63dc43d09ca171263cc8f311be0c125e3c1c1035d23b61ea8a948f4b137c27d87a491d720d45e3465d91da197449788eb0d9131de487872098eb21541544c7382f605e23b9c4df0ee5309e3c18c2698e33174637cb79156d31b64e98c0516ca1ec44798313188931ae3be88b098d31484059870f11ed316e68581911a1931165bc8c5d156d310658c85a696172d9453ec90511ad283e001840690a72a64156885291ef1dbc6108b0b18b615ba462c699149a1cda3d8cc2b06111d9616385f3140a25743cf8764895b196c3d987b105a2131c47b440b89fe295403842939d463aa414944058f62131a04dc09b16e609c204dc09d16e62a8c04d830887eb2a6420284250ed90f96202840b15450b9e6208a0f19a229f41f288c505ce0fd42568e4493db334450789ec8dbb311436e44b59882283c6688a7d09692a0e6208cd1141e29f4541479198821e42192ccd1141e29f4192446f941e334423747cf98821f3a269cc4109a50136507804c874331045078cd114fa0e823c5ca0f19a21e2a341ca0f19a21a0a223ca0f19a2111a1f1cc4119a2283c53e83e28ccf283c3334477941e334423b4a81941e33445404399941e33441cc42db941e0b6a0a1ca0f0285152666885488783334450783c08f6f33443db400b99a2002c66e8cf285a3311416844c7988a131a633cc411bf131966688cda98c7334466c4c61988237ea104c43d0552082443c4acf86062b3c1844c5f865e02ec1804c5d8bda25bc5f748ad8dda22b262dc8f304d1316652a8b7e98af041c1a447118e220c0262aca790a561ca2629c4410729)))) (q (q (ReplayFast.packedGroup 6 0x27a618c40708d52fc66188eba92e33ad44b88eb697ab29cc5718ab090370aa421e87668f87004c5f840cb8e6a032a1d6c69b0759184609b86ab0c210d461a8881a87931f0c1e4432386460f223e3c7c30f8d0cfe19187c685a30b4419f47cf98c21f3a5e5cc611c212ea66308e0e815302a463243939a5e0e4a5caccc918c51e3e53a878e96d729d45ca49a993522a6257acbd5153123165b58a9887bf0f7c54845e5918a2a62136c26d1531028e08c85e4805f028c01748af8ec622ba1a7cba51751080e1a78202902b1a942fa88148dbb2bd436e468397961b72340c6830d0113f641287971c69123e54986a709fa1d442474cb98bea2aba65bc06702ad32ce156831511492abe54984ff155d32c65f781990c1517a64b785e917dd32be2098394995723c45724a8195021a02654c23706322422653cdd11bcd329639d872d098919763158a9314aa1d44521865c994734543444af595ea2f2a14dc29b0b7932864128e35193f385c70f4bbb887a20145dd82a8993312644754c97855a0cf2237c8e915490d1e2378346992b20144b24c93817e1102648c9110611323e20987f70729323627f8a5512e6168c4028bef12ca17bc3ca8a889917385c71143a7920a0e9a643c4f50ecd31064b484c50d1a23a42e244db8be6136a2e1ca891882170a642c7d118ff388c5798e39168a130e7518e8f0b72130a25dc7ed097531c610e807098db301404d828698d3228443c4c678a9219ba36ac2370bf5026609c80988d071a0c2a386d4989b24443474c45855a27ea621c4ab0cc92f563518bd49617237c28f8b0a97f32fe40ab4c2b8fa62c0a600ca3f14912efe52a879b16fd2eee3ca878308912d7e1228b6506112c4e5498a5509fe1d6c2fb89e0960b3794633453b8a762d9257aca9f1a292b6653682788ae32a2430c8570953f1b6467b46958d2a1a02520c9b517ed203e407860a945f134475649a98fee30e234ac7910da90f6e34a83da934b36bc54a8dc50db602724bac9751371268e11b8a9492a707243a281ac9293373446d49318dba151c68a453f9526071c29f491b9a5a0e4a48cc7f9063924566638c6291b7378c633429b85362eda459c4ef0a911f964da89a9166626923d8c54919d51eae28080548f23152433b46f38f56131e37984c68f1736e46e6445d85c211723bccde318ce382a3bac78518011c4e4028960883b316c002841c8dbb33ac67a8ad919fe31322fece1f12f517465118a168b1f34a41a3458b983230b450886828ab308dc5b989e904dd14f64d98a49098a29044b1447788ee1a02264c90b1609130e3f680d5097722cc36e44ad8176254a1f7ceb512e23ada1efc6730bba18fa1edc5f50bb10eb62e885e90b9900be019802e864f00cc3ab41bd837a0c9c16940a5814a06d438943a791b61f0446b43a5946a28bc55243a3850e0e7627d893085eb16242c684ba85271e2c36d879084ef29d45258a9e84db109406ec4090ed902763c4879081371de45474099887a13d4282407d947e128a031c31904d101863c18942807b0c1426c8b9280771dd44584029834e018c0d44025804a14740128521074e00a454c81a9034e0374548847f07460e741d2851f0a3600ec15d841918260e54181861d0132102459a89b70bae027456d826c807700940148a99074e14840d38a91074600ec20b876d086200f41e58a94807700ec1e58a9480770e8c014802510a614841ce83a513a631c401d8a94807b073c4e9803d0c2e306c35788a1120e14542c6879b0a7a186201ec3d5152900ee47988ef185631e201cc58b0b1e1152014c02907962a52014c02907aa2a52014c3a7004a274c54886170a42146428e851b034e073c41a8a4b18361abc48388a10b1a14cc29e8286804b00941e58a94804b00941ea8a94804b026c4778daf0986348464d82e90152319454882770e7e3384676856718320e4417a8c6319d230fc696839314b20f6c3dc83230f8e15646218745073a0e944798271013a237c720802904d22c8c5898025074e274c656870b0c2e13bc2a4866f0072237c47983a50bf62a5201ccc2d088e06b40d48d17039e037405e80bf1a5200e41a3803b007a36dc1d6807d17a6374c1ef8c610f921ec414486db0f9e371448c8c5b18ce1b5470886810f121e447068e250fca36bc548870b188632b46708c19193621447518e170dae292c70f8e39183638d45a286af104a0fcc00184f51142134414f87671d5a1fcc14982ad07de0182149cef305261a5c1d08cf713461b3467a43e387c61b5c34b42939d463a641498ea90959018603b806084ef2a5404d88df11de0e741d288f304e22a4459180250f6209dc4288c7901661dbc525840118362a22261c4c307962a52261c4c307aa2a52261ca9515221cd4310802514ea026c46f88ef073a0e944798271164623c458989d30f6209dc4288c7914761d54634833b151213244c685fd0cf2130c60d48ed9522128c48a44b5896a131c32a86f2916f04041a44809839602ec0d347eb961a1902136caf504d91e3e24c8a3a89931d5419084c90f1e246a065c6a91011026e012883515220e8c1ce83a5074e274c04d87450e6a2c2447681ad039e185c54a89831496306c3578b71116d026e4e9839d0fd6009406583a5074e20d45118c71055a026a3f5c3cb152910065488617136e2e0a065c4011522) (q (ReplayFast.packedGroup 6 0xeba06ec35d01b90436211810d07360e3a12ac815050d084e40a809f050d084640285bb09ca2bb2107c6df0dc22ce4549405780ae3ad204bc4290846173a037caa900de01d41a983d5049a2fac57583ae80eb104c1a9839480df01d416082bb00de2aa43c383d5049a0ae45f589b710060f5403a8beb136e0ae412682c1057601bc04b807509fe0aec3a98beb136e093428e873515521e1c1ae862112ae095c1078911121e11ac55684b3009e169c220811305ae178c12a893d127208cc51889b8841f13fc67382cd0425025e04b85c910c2013c4888210812f0f544db824d075e218412b85c7012e083a401c80306ba0fc42e4804f0af62444108480387aa26dc1268787075e33c420b83ff08620884486843d1632224412b89da8af7088421e804f1526093422b850109ea01541548bbb02fa05fc0028291053e00c417b84bc844317744b7893c8423025c606820f843e083c1088220886b0af42488441189218ea166c973065e11aa109c12b153a182c20b85dd07fe0aa421a84648257222c15485dd15cd01fe27f843d0f2a295444c407580fe01d43c38831120a33cc54e8821086224342ee89b7127901d603f812b06ba09341b480750e220f544db851d0e6a1e1c16687871222084a166c2cd0e921d642bd8ba3114213d447888e908ae131442c8a9c8af7201454e893d1042177421882a9177624344e8885d10b215ea166c51d10aa201454e893d1042175c2ee8431121a106442e885909221212111c5dd1511084e04b8309059a23cc107881304262014111893d043e17742e38291177504ae126807f0a3a1cd45548787136e0c74666843102560c24488880312de25b449c890d1512175c0de841890071e1c54e41bd89221dba095c78711e6204c4028a9c80ff0f5403f824d025606f217cc32d060906f640f807f049a2aa43c383d5037a1e9c17c89b710060ab415b82bb17d611041d7825710c2171c04b820f0426088c10f838d02261db416b8cda900726dc654831914aa205427f87530f0e1b1c4528911065a0ca429b80710376168c673893705021064146814b072a33342048a9d154625a44b58945100a001c40185b71839336e20b8938926f29544838195100a1774666893690c3295440a84ff0ea601c422c879f17322e5c132ca55120e099240fc24915250106036804085f301d41b48cdc84cb20145f3819480ff0be41a9835d06d201d4413824d0a6a1e1c18c87a70b92110415f80670ec233041858501122220c42828099113e01fc3a9881514aa06ec2d18459032a201414385dd0bde2a74305814b17de28c443089bf11ae09944dc407f849a0c6418580670ec2140441885051136227444f8099122214d41ea8a9300fe336c3a48759103e17741544cdb99ce201421e8a9d05922084203843119b5207e40f89c1103e28c449c4cdb850201c217cc535120a33e427f875319ce20c4126878707aa026452a8071136e1e7c39c82f9199a336a67cc2491525339e25980510b390a063cf828094bf2a4c2168a5e812f024c04b85c6837b0edc0de4ce38cd61c2c48a4ab18bae24e20ddc753068905860dd816095532ac46738ce30f0e0d4c5548cf390222012671cab119ce2044679824d07aa338a679c9b706c1339e558824d0f0e339c1a983f70a3a2aa44b78805174623cc1848911106a24b2388c32f0e21339e12683d519ce0ab415d8beb19e60eba673c24d0f0e339c12683d519c5339e51189b715a6339a679cba50f0e2bac5118cf191622b4c21e4ce78f0e20d421e88b1059a0c245258ce592222432671caeb024e0eba558cce319ca1aa45584ce584922a4a671c31919c601d41fb836919c9338e53a824d106a0f540958a2315662a4c4db878712720b5c56987a701f611046714ce5904e22923d3c04f0f4d338e41a86c71222292c486412b86a62bac1d7812b0246080466e4cdf83061daa66ec8270885336e5bb88050aa12cae68a839292c32594595896099732a4c52a8cb883bb25bc0ee860a8bbf177c2794cd995321aa45268c3c99af379c3e74cd598461b646304b67817607445b346e5952617dc36486e502da335255bc32f01761a3a529c5f108311dfe3bf8ab692932a546e286db1291240e272881a8c1b3014306475d8ea218ac62a47219206294c3ae87208eff1dfc4584cd592c624bc43782a898ab1cc462a43a794f214d41d34cd390fa201254fc689153e0d1a0a8c14b02a20bba621ce3507d52bde396856e814f029c57b4bed8eaa310a58dca6b1ba1220e450888291b32fb436f46298c522362265cb1b099533465258431095131a62728c6890fb1394450887c990b2f2c3e78c84999f1df454744f38d2622b4361446d8eaa2a4c23685f7149a13cc2644ccd882e288c1ca43978bee24ba168c2d1072d332e3ca895c9993137c4394ab194ee288c5584cc7920a2fbc42a88048cff2414646467d8cfa19fc5524cc58b8a105c6014aff90a62bfc2544cc395fe0e52660c23715ed32fe0a184ee997b379c5d44cbb855a0c4c56745e78882112a254c2ad0951174e20a807302b5037621180dc8b9b1a942e985e70b992e263cb8b8892633384674866f126131967128e3898c7294c63b4ac9869a104c5644c6199c2111c6118c5115010a8645088948537108c20483fe83b32edc150829a81072a4c0ec80828a4704e455b409f8a46) (ReplayFast.packedGroup 6 0x14741ea8621136e32ac39485a7096213fc1098cf50da61b441128911121e09842598b7d135e08b414883f0845b276c1168a7f038d08b60ed822c84c3169c60884bd0f3e096c184830505760ae45da80bf0a2a2854403889d124e178a112c1db0449084e14b8c190a3a001c1ea86210e6a169c2588c2d193628444f683910f6a02a46718cef0e521a4c6708ce91a0a1b3c35488531c023bd4720800b0f7226dc6e286d71c2e1b6c747826512221a0c33b839307921f3426987d115e60e1c7478e411c2e1b5c00382970e6a14741ea86210e521aa44298e011b8a1b6c60c83910f6a02a464d8ce319de1a4c6708ce91a0a1b3c00587b90b4e12c46168a1113da1a0c1c983c90f9a134c3e88af30cee09944888ef50d4a1a9c4db828f04b609841f7841d061236bc34482bb14b236dc5e989491752322c7058e391c3e38d43708ea3086a084a1c3c27f13b6171c2598049135e0fbc20e868914d637446f38ba91c4638e45a280d50fde0e1c39a87290d4a1a9c602849315d210643cc43879b5e36dc4a48e0b1c3e38d44128e971d5e3afc1c3865b1d763aa425784ca89e720c404f8735000e188439486a51615132e3b68417038d12be1c68ea284cb14741ea85a7096206ec25982970a3a0f542d389b7095e096c36a81db04c912be257879f081512c619785fb04b62ab224fc3190882029a14bc29707aa26dc482883110c2092454942978962127c14b8ca9136e0c64112891101660c12258c2491525127e14b83d5136e0c6429b8305122221841248a92852f0aec61b42959a1634340c98c5b03160a5414b41e983d2132c43744858d160aa2226c72f0bc21d2a206c5dd12de182a1f8cbe917750e7e0e188a884e7139c27942258ea60992110c79f0b8d001e0038a751531001e53c8006843f1004637407594aa2852037c79f172d001e53a800706a601d41b4821f05762fac1f884410e6a14744db82bd0426013c126806f073e299c53882210ede127c59182f30ead087e003835306ba01d4126806f043e1cd428e835306ba26641cf8a671322262c5388b0304e616ac2dd822484e71dbc47b84910abe137c1088cb1050d0886027824d07aa16ac2dd81c70c162d042ee857b17762444148827e84272954109877d0f360884489425f900a08960e3860b10421774218812a843f044c28e8a671322262c5388cb1128a216410841db8226175c28e89450c1621645d18804825710f420682a882271cd428e841909221dbc2d5880502262a7442d88570909044e42e8859090901d6003836906ce209c03a408b946e24da03ac24d0f4e110a02ac8fd0989001e12683d5000e0ed409383ae800f01d4003899914ce2644538824d136e1cd428e862104e6214c22682b717d60ae408983d5049a2fac1d783b3076e0ae415b885304da26dc31082bd009e04ac0ed81bf160610f429f8911182212f43cf8289051e0a4412f8515043e16f45dd804b0862089402a800301160212089c441100e0b1c08982d70bc618ec0f38491087a2c0c14384fb09be17142aa896d188207b440d444d90a60c74666844d08622de40df82a909622432139c9b70c422a4c3a988530d8e2fac095844102261fa447e82728fd309341ea88608d8f2a4c4298ccd19e22de43be82d50922084a2dbca9310da2aba2d2c77d15b914fe22b8b3f09ea0a1c4028cb083b701bc53f842d03b6045c6788b790a7e1e1416a849f0ab112c63238911061104ae1ea824d17d60ebc04f84ff0ea626dc28e87350c420af4027812b1222304425e879f04be1e6414382c7088202fc3ab412b857a04ac2ee85d7087a0a1c449877d0862320c678412b8c76182c24f812b009625ca16ac51d0e6a12e40644075849201d45f587a707aa0ae4126870913160c6400382d5122202cc18242d590c22a4a089c60b05ae044c1a485f917dd09ce5498a55100a1fa450a407580ea104c1ca4075849a26dc3638911000e0c742188907199a071a003c007057601d20e3c805127e309c2584007936e0aec1ca8417128a0aec126827306321b1c1948a93072a0c74216840f082e10ac1368431106e20cc03782d5000e14044448939038e17e44c8895c800f093418c83030a6e1b1c19489110f4e32a41ea89b700de2aa4163812301f60a1c1d782d714ce29c42e7893f000e201425584c50b6e16924f8c9f1050d251661389450bba25bc49f49458a3a032415484911746106442b8ab0927327a42e7827085ab09343d38395063a105c218806f0f0a0b5454e82d701f62aa427a880484e70934139832f0176304a139c2bb063a10c441b8833136e188403789450e6a147466682730f06216c42b856f10262a242ee89d084e7147439a84ff153a24e456985d7050e12443b78643019216bc2d8823303fa25f4038827314ce2a92554c6c708862444638882693a32b9c49f494589fe0c74218824d06321e9c3638303122214dc05680710376087413c82c709560a1a064c735019124de4e18ba0808316f4020829e9133169458f859e903f1cd45c648039386175c23946e187d6035475687f31d7e0e1c32d8ebb16163aa47208be08b4f049c1d7406f8b4e01bc1cd45a780de29d454c422d8a2a257c4ae822d0d19114e024827e874726dc49c41c7838e31ca1cdca99106a2b020edc43303b6114a1c7c69f11d50b364888456858310641d142578b92))) (q (q (ReplayFast.packedGroup 6 0x9de41a8276899b2a6426683f887f72a643958b5707f5140e2818a988e87091449c435786ae303a213c911084d076e3a181da8fff1d7c63147eb95922a6204fc837013d0e7641b839c8f87003c3e145e999c62a422c1cb63153114e61208cba89f3185c31e44d78b5e2bda23ac80505521e54555443189ae160a1f5c15515210b3e20b89fd0729088e1f58e350dad07e625182ce82ab088c46681f902aa231c17f8431123a281416387ff09f22d92218c0b3118207e40aa853915da16ac17f89b7199a071a111c15505fe088c3f582231526233446088d103f205544e98a95118e0bfc12285390862292c3788413016624a457685e911662814100821d112e2574446896503aa11d22f4c5ab0c2e30d42f48a888fd72a6420983948bd31fac357443182aa0bfc6664223919a23040fc815513a6231c29c89b7044617a40598aed0b62212c30b8431143e28644f98009171a128c4e48979138a0b3a4e4ca890bba0baa218caed0b5626dc218484b91a223342ff45e99526233446088c703f205544e98223136e0bfc29c80b315da16ac4e4841713ea27f44948805109625945b287950bd22a224e4c5ab0863282c4028a4b0bba2a744e482a8844726dc17f853915320e5420b80b315da0fe42d58431100a2a7449f89c904452476325879f0373295448e415593a605541af89b70c2e2d3a0aac9d3016623040fc853915da16ac05e80bf1682234446388cd14962e5c4c6899d0b921c6456181b916ca055423281bf15112e5e4db8617169d229e45383ea971b287c5ed4b7b8bba0baa5a0ca99017a02fc4db85c913a6185c5a74b3b945628c455247a38c2617b432087a30296126255ec407050509861308a98850b308431d4283952a0a0c55e828496730d3c14241f9968202f405f82ff09ca2dec5c684df16722a540fc88d109be1f5430b89d316ca26dc21d8b3b134d2e3664789b7038d2dee468839a96eb26dc0e34b4185fe105c59c83951445225e10e8a4b112d07e617f824516ca0b1c502820103f20874525850c9673234459c80bf017a17241cd4b3b89ca288c14b89270fa626344ce815305d52ce630b89b70fd12c7e600896496331d1439a81aa960729d44f54aef8a1a18044e98885121631d2575c74513fd2ba62168ad495cb0cb41844ad38bba282a300c13b13a62ee2298c4ab0a621802560c12706be255a542ca910e7e2a12558c24d18bd2ab62598488874f20c41d34aa9976e057254fc28904de09145d289a09517295427b8070950326dc548427d952a0f74028827d175529f65488613170529de6058a9294372a644f7ca77108e286a4f0ca250e6d25162f08a25127d24e63cf873883f3086c0fc493794ea28ea21dc5d70875244e54a89110b8e2af414148f7882e28941ca48f59532104c3fb8c531167048408087fa915324543858a90912732b45488c9b0e1622ca437c1b5082a2dea0f1c1e703c60baa286c9d30a190886449822111211e762188a4f07f11dee3bd8a8e89f31ab427c4655952a0f2c10d873887430e8434b86d6854b1e7432a429d920a116201ac0350b7907660be817f03b20a74152829e90c3178459d485b908e07ca40dca930ea62782314c5f30c5109f6577827c900f2ac45b247e993a62d3a3d5c279048e1e9e5308b3c8f4b33a452d8d0511e905c62fc85f702e11b7627488df0add0c1e290830085bb24444828306805b082c16e402b805600b418043c187221ed465a891519d60f0436e83468c8b12744e186448f333a3c64247619532104c1a683948e2323bc43e4707929a3a8a370c447153d1b4667b8a808d9f23bc2c846c789ca044a345c7b3080a0b422c1c4f106fd01ae00682b500d61d822bdc70b152104565498279022a05da2b4ca990d522a2a2afca9914e6211c2ff4549940a2f5a29fc2ad174d13ce0da89ee89972374572434787221ed465a891509de15244988ce1088e0d1c6288688897b10c42168a93032912c6488832f10a9001e1268006822723bc24e8568800f044c0038a99149620d451186f0895f10646364493906229f2089c11306a60f5409383b5075d10d6196842b0e0d109e3cf8738883b110438843878a6a202a089c113070d0fc654c8a4b0de10e1e003839a852f1e0c113426586520c2a130c49907f5097e1948284845b109c0bb4225936e1032109c4d30fa1076e4e08caa8227076c4188113120a084c1b489b70459084e4db822483b726dc14b81130a3a084c1b3836903b61cd4206822d12222814182868f0c8e11045dd804f052212f2116c40d087a243422b843109ea0aa412f878317d615ec22041db936e076a109c2970e6a001c4db8cab0a3a084c3a4875903b61c5c47587a5081a0894429843d11fa160c262876f0c1612442eb82870efa1e6c67882610a290896206843d121a115c2188a4b09ea132a109c2970a3a0f544db81130b4e0edc1d984b1081a076c21e8213044a12cc2e1813b0f06089c1b082610255089654981c9097a3044148879f045a145400184310449098620b843107fd08960858406842710f4549891106520cb44868457176e10c43d5411384260a5c1ae836706d2044c4828224845b20145dd89b717cd044e40a8113045a1e7c1128911181a013c2208bfc845b295403a8b750255089640a83d5022626dc43042138a3a084c3a984f284271d4c00382970e6a) (ReplayFast.packedGroup 6 0x197c2e1428585ae0c4c45b8a9104de26dc142453d936e2a42261ca490dcd036654a8dc501b21f32236ca951b8a036465340918c56024405f80bd06be1fe454c8a7517c226dc548409181fe274c62e872519c21edc656893919da1ee429b819f017e02f40598c1907221d5457487b5196a155c45487a512620e4c1e480910e4629e438a8a750dca390454c8ef50a8e17247638a9508da37146708e8f14aa334467b8e010cee1a245358dd10f92278c2698ba90fb22bcc2618b451c72385c711446d8c020aa42588a75153229e440984e50c7223cc0c18825061211041f68b1e812302ec29b8755017a02fc4e98c5d0c5623d423680bb11ea14dc3aa80bd13a60b1c2f98a05004e331c5f78a95012220142588855061223f4652864688db11b408c84fb0a7a1c3c57585c9147a2af4501453d826a046405e80bf13a618ac29b878f153217244d389b7152111b605d88f50e4a33843db8cad127233b43dc80b318320e443da8cb511521e94574893107260f2429b8755017a02fc07f89d318ba18ac0cf846d152a23d44e98c5d0eaa155c3158ce10b923b1c37a899f134e37146d78b650db629643e68dd10cba151c29e824518ba155c3aa870f0da60fdc5258c350552191c4a746d399c2151c3cc8db70d1219dc3698cf68a7b28ec39688eb0f3236dc344867719ee32342fb88fd0a7919764e98a930bee1972236ca99149611b430085c305522a24255885515d6120414388fd0e1e1bc4000879b082e287c502896512ba0164262864914392c7e02c815c957b16c447e85a294071cb46528a02947b1e541548a89111210c250eccdf02b9253e25883088da71b4c52147258e4a1c8c38f894f13a6269c4db8a908f332a5436d8de71c823bd44a4879894072c7c4d347999c2e1e624a7c7250d3e2a641b483671409252e3e089b513410f6e31883da8e4b02fc05e87250b922a645128a4b18791c9639289ea9113222444285a291eb29443ac89cf18ed1c9607f8a6714e2280c39285bb14791c9650188f5131e02f405f8a7515321fe45388a670e4a02cc39880ff0a6e0e74386876f11d2051c50e81ef10ae217c14385d91962252c4a78514947b28dc6138bd90c15287651b84e91282131440287030c71280e4db8a9091eb1c945fb4825846e2a521fdc3fb153103fe07f882515320d641ad8a04916f0a241478042904b02f407f80bf14ea1fdc1cd437193a631721b6c36d06e2055a40dca95046e2af2047c621103d009e047802704f120464e389648fe7287451e87368f9718ac4e9899e81ff03fc11b8a948f470ed44c1468b876a0f541d746839522119c06582d71819192e1018a04804b0ed401283ae8c7316ac4508c868b17295c527876c8ad704ec09e8a5502550efe41a8839032d03fe54889b7034a14dc6008a910e6a02fc05e80ff126e280c4fe883514ea18ac4e98be1077e2a54241870916ae260c3d1802502561e1c105856a81ff206c07f8a928ad713944fa40ff81662a4439a85371802302c2b580bd017e1d543158413032e23d405782bb171e04ac07f8a94897730641c887b5015217a46778c2d13da33ac61f86830726296400587b907921b6c3e584d30fa237146e88de71752388c71c8b4507e6035475687f309763afc763868b16ae196c6568ebb0b163aa474b88251c6a387c70589491b6e151c34440ff8e6a14dc2d586470c7202f405f8a990fee08dc0d280b30006204420380ff140a110432582750611206e600841309fe1d540cf81a51522032c05f81970eda0aec2208a57116e04042fc816f10361b7c0ae86ff0df604aa46bc53714f220c446b4c0d8ff62a4a605c4e9033e13ac20981570202324c0cb4c01953229d41cd4261953220d453a826091af237c48283eb11ad2aee34e8b6481ff03fc62b46398c7215cc40b41e5922213fc5c841d783ae079436142198042008c54a8239080e08641e58aba907f295c5258afc8f4f20fc39f84e9163a044a21ac1cd07a210d23b3c4e70ecd02be52b876c806702bc01987a697fb188453c89a0853b13fc52a829c97d713fc48287530a6a168a17cc23705f12fa64238b3697cf185c5f0c9d3134d2f6e1828bd39222102a4e8ca910bc226dc5cb838313a12ee652b8a4f09991b965498a550dc90fee51283fa976b09042d34bab848230da1e9c3c507a62a8a5d2c36908812e863c289f4972f17844f3c9b7101905ce28084ff02e50a7e4f3829e971f274c19d4b8d94c2141a5b1c9270e952d5e0038a9095a72b4c1544b379496160c59b871896a7293c2e84b419532330c1fe45d1906a1742585c19f02b52c0e31587e895ff185c3f44af79522187c31d451394ae144a2b9cc210ae52bae54c84810bfd2ba61c8889293db27b45484197995e2a620c2c197030a1b7a564cb5310e20c6c1844a0b97261e1c13449f5827210f441a88749393151c3718a928aeb147427288ef0b56127439a8574920704ec09c8902938b147c48284be90470a1c2558822927302a464d82e8923b071c54846e18dc20d1a314c11b0c51127e11b849e85ab0b54548477f91de1dfa460c8311615225e3548b8e87830d74574439987320f023d3c0110f4d22366478a988bbf04f42ef484b8d3e2c0a0f4c73515d507560ea81e881bb037454c44a989522a623aecaff15311cae349875c85370a6c54c45238276148a04dc8330135)) (q (ReplayFast.packedGroup 6 0x1e3460b893c81b329b416b89e71521009e05f8027140902863aa8a930aee29fc21e8b791162170c154877d152a12cc25580030962017c11b846b04c2060c203842d021e05da048c66d0bc62ad2046c235011a00fc00c81a50a6e02fc05e80b30176027c27f80a10122295454a856b1512057c5168a5509fe1d4c04f8ccd08820b1c55380d9087a2a5c143415f82be05bc2b58a8903ca0b3c51682c7049e110418488f318dd05be143879b112210f20afc4ff15122e444878753157a0524064814b05521c54396873b12061bf455289c7135a26aa085ca49128102463a984ff157a027c0dd88670b862df44878b79113a024420b8ccd144628ac085858b15321db40b7844106920b945248aa702f1028605d8019107220d454c879d0ea600fc29b82fb1072006441a8a990f3a02ec3a9808d007e14dc2bb8aaf07ce023400c857707da14dc07f803f017608d404f883316a2006441c8ccd106a2a643ce808d0aee2abc0cc8885121e17e41fc842909fe1d4c2178395014220c40af84ab12fa1d4c27f8abd10ce2df40c88a49053d057e07f878312222a5466680bd034a067c627844906920a44502824f0436171c5648c0706120f1c275815f03162dca0ccc4ff172206ec4478a8903fa07d40cc84ab050d0fb665c841887cf170c2558a5285f718045bf8a89111105be2fc816f155d0a7e533873b195506660cc893a846b02ec14f8a95007e2a240f282cf046a00645dc808d14ea14fc4fd42cf95122faa14fc96d0f2a00645dc89d30bee259a0dcc9050371095615488ad09ee1ba211ac01910a5071626e82e518a9063648889051889023607f8537007e1c5c387808d016602ec352818d0832032406c878300321aa441c8a990f3a333427f8723038a26dc54841c5995625040c8c97912fa07f44dc890f00e1063629b803f0e2e02ec059870f031a14dc00c803f0e2e02ec54a86930d522a640cf80010efa28140c889110122170c21e82a9096622c400184e50c72105c16786cb0dfe0bf450a809302b9064627f8b91151210f43c68894831b21b42b580c882f30b5c31d410b8aaa153c2e240d98ede050443340c99512170c0a0876e81271e7c07e85ac81231e3444e8b79082e162c28a408d8d520064429407b95261d4c27f81c480ef25bc4af405d8bda2fb202dc7531255016653a871f0c6218cc2a5404d953210b4266403f954e1002013c2af0469008e2f38a988043198c32f880517dd007e2ee8644803b198c32f8bee8033006454c8a75106a288c1f8401b952a101c1ee8453053d006654887350036067c07f87250122006401080bd017e1fe405981a30a6e007434488050eb21d2440988e904b1006e0cf80ff0e4a024400c8021017a02fc3fc80bb0166068c29b801b15220074402841b102606344748027033e14dc07f8725012202cc05e80bf0ff200640d18a91059200744b680c90922106c0c6801f00b20174502805b0002008a013c15d07ce042c3a989730dee243c12c4023813e095200ec02100460074164860b05ae009c30585d70592105c1f38c271282042c064877d013e2f12013c15d032216f402f8a93055229543004021936e2a4200dc7351521006639280b300362a4c00c800500421b9401385f900b6060c02f85ed0551009e3928ce10f6e02cc60c83910f6a02a467687b901762844616804d11521e9400d8a9319ee2b5c1c983c90032001401086e50dae380405f80bd0b923b1c3fc809101fe14dc01382a9151210f42728a9501b22a4401f84d30e6a15d45d18ef50ae636bc4798407046e296470b826f08da1f440498ba905f6206a02fc4e50c71016e05d80bd034605e40bb808507ce021c03c8b0a807f29d45258835144617445d089f517261c7c38787870ae62a7a013c96f13a62fba00dc019000a008405980bb017e02f43fc80910a6e295429e82a90bde1c6a00cc0bb017a02fc3fc80b3012214dc00d80190a7a295430082a90bde1c6a00cc01b017a02fc3fc80bb0b9202440d1853700be0fb402d819f0a6e068c3928091016602fc05e80bb0dca006c02f83ed0ff217241f3815d1616016403b8a05004e01ec0468019010a05e42fc89d30da6258c01f880480b705dc2fc805b140a009c04689d30da6258c01f88048a7b13fc3a98abd14aa25cc27286390dfa244448786f71492096440d879f13a6259212ccca5098a204c12c8caa87db2a4c3fc81830836180432e405f95261b9400d80bd017e1fe405d85c901661c9407f81a3033e295c37a818307da208402f8821052e2a4202fc53d00bd1bd652b80bb017a02440d1853702ee17e402d8a05004e02344e98bef100a1b4c01f405f9522089402f81c687db11041f6805917c602140ab808700f301e403b441b92da25bc402805f951213d4481403f90aa2a54203891280371c9407f81a3033e006c001841b14ae2954549805f0b7a00fc0af82d70dea2a4220dc0bd017e1fe4001841b0e351bd64db8b5885f73a3c17d86f48e37274c56146f59c82385c63f441b883605fc2fb8a92883717e4001872501fe068c0cf841b0bf2006c0d1803f0bee29da20dc15b02be105c1f382d7083605dc2f782a88dcb02f405f87f919a2180429b8091017602f405f87f90b92274c369865d0d1302ec29b868910091b4e38d871d0a7a269a344c855122224146228a948cbb274c5f7875518ba) (ReplayFast.packedGroup 6 0x326c17480a9001600cc099833f070e2a42099cce119da1ee43e385690152338467687a5036a2a540998d0319ea072c16741338152338467687a5036a2a5468c8a2716da101c548819f00a2074411b832f0d2204cc13f456993de2a6211dca9319ee15a40e585470f8e34646818ced19de3384167823a8aeb30b40a185e90aae33bc3e387a514b61cac670449f952633d436c810e859f1a4424f8121059d152e27f8a5517910e1e53c838689e71bbc02f433f99360ba40548d21067e155c2a585e9028613cc616456999ee2a4c00585470f75155e0058cef0f71153e3cd8bda8a7f29d42b4423b953229cc5f44033847600cc18c853f02861b5461640338a3e08ec0068a9119360ba4054854f0152002c11d800d0f7233bc019819e8a9f0cfc3e38d2114f200cc0cf8cef0f4a296c4058ce08a9733d4549800b0f761ee436c8ce119d914fe3da80a90016003464d85e919de1ee43e38c3f0066224c675453788562eda133c2671b5d111e223853680d7004c03544c98be6132229ec31904820c1229bccd50da114a61208442898f04e45e043ad875a0a1a219c9b10dcd0a9615284c6868310cc1a045258e7a1daa277ca3719110416419852881fb03f408283690691137601b863a899b28dc29744c389561d54433433d90a22a62157c013001a0abc19e44bb960a37143c440a78632029a19bc337094b0f641a044998c4a2f4224aca930eb617c41c4446d92160aa2229c6ad0ee5112e52a8bfa889308e4093868a886f121c38c442f849a2a5220ec9c30819106e548811d0232270c24a8af687e30cbc05d82ad061508d639684c304690fb637d818315250fa612685fa87cf2a444db82ea878f0aec41a8394870b12c4323830487032a6421684a8869f0e041a743619b8a2a5436d87cc869f0e1439c43458b2a115a195c7db17750bf62cc859b0cc90bee250880485e70c6411b890881af03b406b42e58eb616a2167ca91033f32b4385819e850b1e9448d426f8f7e1dea0bbca93030605da130ca6117ad018e1ba837b00c5096647988a4849f2ba433b42358e5a1cec552421b91de1e14409887f055108163cd876883fb2a44248864283f7188454841f788260d343b641e58f9237146e841bb872213ba0d2c73109d228dc2ef41a3906214920cfccb5122906661ae8aaa83232ac415b841c83171d3c252416f869a24a20adc1c1039a2a8a0a2c83110f5044611c87a2821f340c68c410b8e9e1d8c55240ff8eb60d1206cc9d312c5032640a8a9081430b946028c46812733842a38476811f312c578808e811b274c5ef408994f21f2c4f58437157502164db808880f326dc25b405994461dd2021c4ed06c100fe16b893c804f1e540fd81f7065500660468a93003206940d1810f0086009c54c844b085a297c3b6814514da0adc502402794ea009c38f86310c6612045258058804f29d43aa8085017614dc0d180ff003200fc046804301421d5454a810f15260694387802714da036403c85e2810b207c54840798ca2170a02cca23142d01261728a79136e17846258b4f164a24fc5b2894717fe1762021c0790032010c4298834808701e400c85370086012439a8a90809324dc42940438032024c03c8059082a023454980c910a60214059810f007e03fc0d28537033e1c5c38f870f13fa2a540218a05046e292c47a800116d601240ff876f043a2a242d785b10a2a25b4455820d0215016606480790032024c4298a4b010a23d405980ff021e023454981a50a6e067c37880590bfe105c50c8a1f0e2e1c3c54a8237008628140008499009207fc3b7821d0b56201440889b8809312445484043952a08dc3fd82d701fa2a4434189b7050a05e445b8787040a308455c893d00860d3c4028049096209fa064c0790032024c4298a4b010a02fc087808d152606940cf82ad055e0ac417e82f705e61bc402c87fb154e105c07e8a910d0626dc54a8179116e30841378ab9040a0d3c22980428127212c00c885300f1021e59b8a98810b01e400c8a7510a501e605d803f087a03fc087808d152600640d18537033e02fc05e80b311ae01e409d8085082e33345118839015e04aa042c78312da2a7454840798552017c0c1875509ca13d400185c3152a12cc258823700f2333441c809280f305bc41c88750efa01e453a88eb19321c3c064407995262a6422082c702222a9c5878177019202141f482c1010e01e40ad416f861223cc5d18a90821f023401f801901fe3a3c29b819f11ae02fc05980bb021e14dc05d8755011a00fc00c81a5034602840b78a9501fe14dc05d808d152600640d1803f0142069406c802682df170c1548a950966000c258823708d605bc084840682df009c54a410f821e180452b8a4b0eda2a64266815f07f1043e2dc8ea30eaa155c5088e410c5633dc54985c305522a5425984ab0006215425884f511fa243c08787550962311454c8a750735043e700843d09ca017c0c1810f1b5e08dc0b78419110e2bba0b7c5c511e60c240b7805f13a61d543158137058e17cc220866d17de09840f6891f04b105be04988750efa0a1c26a86b11c2e3bd42bd8c9b0975057e20b82bb16f1024e54a8237082e28dc51180af02ba2a6444880930881043e272878511de31a4438883919990366026862b14da2a9c06c82d7126e2a444fc89f3136e05e4248878f0eee))))) (q (q (q (ReplayFast.packedGroup 6 0x28dc2f0872f15261a4c52a827300f60182210ca37152226dc39785e115f209cc27085df00c10cde124833687f71734143433795261a4c4154273827609ca0efc42903be0cda041ca93022e020a1fac3b517690f6e51b8c27100a203a1cbca7912950e3e4e9839686f736e44a441a595321a7c0d243759936031a02bceb51d6e015c4c0897f0b69071653c87331366132a0dcc20d089502b64d480ad196505060a0869d0d360dec01081410d2609dc549842d069a11c20a0c661038a0dd454981b9013e050454a43758e6200841ba81c9071e2a420e2c66107ea29e40e2869d11810716330865918a906e6549866107b61a4c1fa8c55038a05240dc43db88462a521d7c80501190eb61a683ae870b12ec70541a594ea0fea0a0c1a509d205043be88330cee10f20a0ca55034a0f6c3988a7b0032050415d856b070a0aa2010c51d152a1cc4330842100320e14010437b952226dc2f084cd06f50e1611b8384828308dc2748731186e0064452868f18fa191c488856f154215e40a080710f2a1e6c1d682a8884708dc00c8c9683731e6c0dc44218cb212ac53c86610a561cc4394869b17fe21243318c5d09d228dc3be843d1849104634385af0e0214921fac69b0c6231521e3ca9906ba008a1dec63115d50ebe156841112510e4646d85e883f71e6c0fd8b8a86eb0694274873115220dd21c7ca3709d2178420f8a5e85972c6c165417b9b6e05ea1bec7b118cd0dee548861f13e10dde4718c94819f033c54c4375946e17844db86c30dde01820bdc5e302f508fe11f83ae86e70064690402d884200b21b7c11b023a195a1b5c35d0e250c46156831319810ba65498cf70a8e1a52165c6db19790a662a38be4851f10a42118aa284d70bfc72042699b6e171a115cc13007904c62598664824704c4091420f86a61652103c12712ad07ee115889083e723cc189887283b336e434241d7839e1d4c0d3419f949a126a0c4c6db15290606063819f1939039e073873882ff1c2c65f879082fb32b4312417b8bfe37146e6416d908633220b3c51d1745058612683d50b4d047e0e78755034d00c60978030820f0d4c1d7410385321712067ca750c0d03360b38189041d031e1c88915172a2b7c0dd4095817607440d34063846e2a52020ca57085a259201ac62b0632025411b804104d20dbc1be8063006a164c0638a91078e0c6411b82690416018c1be8593146e1e1c2f089b7128625b411b80630b2628dc4db85e10e5e250c45888a115cd031e54c8a75071d030e48386ae808301042098a9914ea0e6a020cc21152218845cd8a810632025411b803501860a3c14480c705ae040c31d87450081031e6108a910c422e6c18c8095046e00d42c940c38d8209ac1bd837d18422a442c98621173500d60be817f080e1b0413582070069025618c836b06ea0de41bb83bd0776041c2c9818102f6047c0b083ff085614dc0ec8a95046e28842ac8329018616f40ab80c7019e0252061c3bd03b205ec0c083bb063208dc51085590652030c2de80cd012b0b2c04a816d14f20c420b6c1fb167105861da86a4823f2a6453a839a820f047c51b8107076a07ec548836b06ea1a7c1ff8b9b14ae0e5400c82bb136e2a5411b85e106322fdc34e869b028e2d945ff83050efa24444a1896f1219047e54c82e91069041e0fd8a91136e113439783bb077a0ddc1bc837306ea0dac0838a75144a20d40f941079522178426e831907fe30e41ca83f508560adc15d8a37020e075c2758a950ab205ec0b04107887a018400184e7083e1b0c21f816d08ae244445e8a95046e205c01e8407104e19ec083811e80c30aa440280608d4b29d454889b717cd089e3c08226886f293421b468b98ce2f942c786898a8e18e2333cc2d1422199a043c481010d0a8627a82a08d07270c470467d944620d454d4677946e21d2332c0510cc919be44f867d0879195e53d87350cad133e54c83f90576133a226c44d152119ae37c89268cbf16b452d465d83761e42322c3ed0c1d18e667a87908c5317745d64143828624545ca8adf197d189611d8cb5172a067c64e8cbe84ff1edc13f4285801616b43dc8a5b0509010e42180428bff37a45d445e99bd22f2a2f3cde90f9d079653581e48bc729ac6e945d194b207922e3ca591ba50e4e68b83928b1f345c2c740a9815233b22d6c0a919dd002e054800a8b5327b433745a193da19da2cdc9ed19d50e461c8866a8b330e443da4143828619aa1c3c9c3070d071634981c489331a6c24c459584721a2a1cccb99104504de1cc86e0824704dc31440fd824603f2053c237014d07de0fb8a98815f292c057458b869a275a062c6ab01890ba61748a988a7f14fc54c45758966073c07385a088a7210c229456994e223d204dc7bf013507560ea8a928aaf20cc66741b9909206e224fc5b316290e1e2f088050f0a28dc4a1433f8f0e0092174ca7516b509fe3dc827e859f1aec35b8478850b246c191427f850a0c8a025c243009508ee0a187b48267298440e4033952a326c17480a9001604cc11d8a9519360cfc099803310962a6211dcce119da1ee43e387a50bd2050c1798c2c821f2a4c67b8547021d00ce11b801905d202a40198ca9185a110c0a185e90aae33bc3e38c3f093e33ac0da889302422072099c33f19360ba40548575152a326c17480a9006606d411d8a95067e) (q (ReplayFast.packedGroup 6 0x3b1c379437f9d8e0dfa1decec707791c5e76387ae8837335c20d45e78bce106a269c4d308351c4e66b87d08e1f335c3ec47018bce1f6225dc4bb1c191bfe46d8e0c85270a4c54a46538b12194a36cca390db101360268a988b37166c54c405b94aa016a33dc67b15311a0e3418a988ccb199454c45139496144a2caca6f0b2900264878008899b26ec26646d3800214bc3698a048d230cbc62240ab81561f5a2cac9d90e410a6e4188c1283bf3afc2ca40b7952a08dc19781df00a20744530846b0d2209742f480b70ff20a6a37dc48716a5040e3ea88df16ca137c08146f995221cd453e8c6e8a1f143c1434125906a288c53a8ab281072a4c21680830c3a049448c40b5906202d21b7c36f0831165e54889b7146e1bd205ac577016a304a00fca910e6a184c00f85a68143165c23380a08def1fcc54c45799532293c2f884810af11bd62748339087d189611b830f0c491bbe0d28dc48c972974088426195221cfc297886b10262742101c2030c960982376c0bd055d1b1611b80bb065e19640e88c791632087a344c1390276285402f8907084e1b14344457995321a644f0444592222a4430b875b09fe293c55e84b1032a11142bc43318eb62144240830909560cc2373c4ab01fd1b6650588748be32a4439f85f084970f8436c41ff83fe092a335c4911075188e33a86790cd517c63118b10854b3a3c2dc82a4899730a426545a1983230b450885a08a1f17c428744679522175c23346e58dae2322281ca991496288c41a8502845b20d451185a6836f06dc116424b8556092a325c3510c95189e40282a90f2a0232218c431050d05060a08cfe84df2134137441f8e7e178420f44db8c4e136a1afc35f11851b864bd86d680b71a4c37685ef00b51b4634686d0841b14844528a9483eb08340fa85148db30c8414346d385ae1f0a368c3a510ed1b2e290851d118501363fc804c85472bf421282a288431fac74740b9993e108205ac0b501721fe21f6c3ed11fd1b0654986a91055007e339801e8d632da4352c79500811a7e4b98ac28d3b241442a469b94ae066234acc9b19c216d42d08955185910c6243848108611a2e64d857b18c11a2625985c2818b175c0624191849a064230ec2b70572298404a416f951225dc30e40178826005c0b74355940a0982100c20106aa0092343c1c90b5118764ba8a88818b1874062468585b20e0c22984df1526254c23d46838d62213c38c422d976e08b459a467b86a60e522f4c1b10bd119de2138514892b125454942db99c2326c0638ce905b619da333c28117a5186e0db82de82cf147430d8166895b199c256467799c215ec345401787ee22cc00b82b9140a2e32139c63304e511261a984488cdf0254333cc1518bd199641a85828cc702a400546618f362aaa0cfc19f050d197630982d9034d196605d832f09b1195e27a84be8ca7163422c86188c6317dc3ad847d0ad62b2c3578bc10b1a2e8a316c05f0dfa128a312c32906090646096812f0321187e3a28c028c3712c463c419f8f36067a303c62d095d17fe03f8a888bd306dc4f445df966a2aa2264c90b0992106409544a7894e2a6224ac6ab09290c4605d83108b9b0b845de45b5995a16d2127cc19049d164e60c8c2d0b25171e60c8c9b037515be60c866689df31ec15444cf9d7e13ba265c56f0996133a1c9cb2b0d120e4a2daca9119361c2c32e437b86f6382a2d4c12f017e069a2d3c43d0efd166e24389bc8b2b133c265459394220d0a215ce99085515e62ee83e68adf16e475f4483936e120a2acc9b70c2e269a0f0c61103c114ee05e80bf135114de1208c968a570ab42c541e183c20a1a211ce1f084506062cc818086830cb41a04009948e002201ac0350166284a238cc291d8e11c2266ca65099914962f089b700c101fe482883100fd13c64db8afe89df30cc26544e78c2e2902270cec70f590a76422829c89a31d343af8aa48997196c26544cf87de1b5c5f844cb8696132a266c8dd0e821d1a1e2c3c50b4d132e19b82d0893714ec5638b648313387c0c487788933326c0a1447186fe3afc23882d0884730bc21144718f5a0cda226c38705a1112e74b8422879f38d41e7443789a21fba215c4d11d5d035606a87ee8847035475744219c4a38ea20dce230fb910167118e3a8017002c3dc43f58f6e1ee21decef30fe90e5e77987b2870f3bcc202437f9dea1fd21a5cef50f650cde77a8404859713ac1bf4205840a0a1a139cb330779094644d866e846710dc54c4087810e2a620f5c755093104461a581108063094401841c5828216a20d2c2cb15290506063859a81630d2c1e683f4815b25644ad851481172534267407b93a618ac4d3405589a61f62024c55d0ae900d619b8a910e5e26dc310844d152a015453c8bfd072e2c945a78433119a234c3e988c7139e2ffc39481eb146e0714210868d152600d422b891d09e2012202ac337152a2a443108b9b136e17840d28141015a28dc54889b70c4211342f08a6714e232a402a8a7101162a444db803500f50156206891d0c1610f427a823312d616d43b3889903da0152056c9a1010a051c4e7808b015a2a444db803500f502b630584cd128e186c160408b952226dc0d286210e5e178413b8a37089a022c04d841b0f0a0e1c3418bff1142139c119896b0d8607b4329888309de2a3405880ac80f7) (ReplayFast.packedGroup 6 0x2c4c0268c8c81ff000418982ad152a229429089fb122204a427f8a5507c22e2c07f84ab166104a60948a910f4d050618984e2825304a42788a90825304a45488a990012145c53182fa82530004189846115260ab41218a95046e2294376814104161fdc094821d11662812094ca9300020ab42a28a91152a0c4c4fd8911046e23540a0820b075a20fc230853b0dda090c3d48a07084a298c534832d06521cfc4718515155608a40b7876f164626dc1548b6103c604a40c741419a4230642cc8001152a0c445088c2d09320a146d7865f1236174411b86ed055a0c4c70b86db04862a4c7208cf71d1e16e4130804d1d46326c0a0829906823712130ca910bc226dc0008a95055a0c4c2a2823711aa27dc1f082608b1307dc3728b448a8b145c548441f95e6107a230ca9109e21182271c23716451186000831315222a4c2a284e308c214ec11b8a9488c315145318a6915220bee23083e10e7e185c4e984f9136e1784512874b0be219d433c828703de14cc17d894289c70004189861713a613e44db85e1048a138c54c82ad19760c2446a891108e2143440282a90d6224fa271c9b70bc211845348a6310c2251456281ef0b76138c39f83e10c322dbc14345458a2e2a4229dca99055a14ec181442388461c7a28bc9d30ab114362d586568487090c5a644cd83b20e1223dca3716e911be3e98bb288b71b5c380444d92a23a8a20fc8c9168a07da166ca3716e9085674785b9059905de51787f10b7208520baca9914521cfc1128b970b4a2a240ba851b037905d654c8835145205d43518a570e6d05d62f08a370e7e13a435186c3083e05dc0ba85f90a02116c31b8286882310ac21b821484973a3c38c416982d22dda0fac5e107cd042e46f831b0da900060008a99106a2a4430b81f500022a6439f8a290216199412589890671042e0008a910e7e07d454c8617089a28a4104846109d211ec5ee887709220a1c0f7864d0ee2227c44d868d02161042125c46104962a3c42f8532889b0f8454c41f580022a6441a800115322a4423081f50c3214cc21e41f58e7e2a645148a4b087a07d42998a89037a2bd221fc38705eb1e4c3af42cd81aa112c10ac3bd0e3e1132104ca9914d22914378400196262a4439f84011522000428d8209083217cc2ea845b146e26dc03086b500bd0826548873f0002185c01c41f98e7e1484474854511e207e430b89d314a220fc51f88ed05720adc5c682f5124907e64868911152a08dc63c402b8b1a00aa000ca910e7e185c00084e9059a082446f8831099a1b740fc85b10b5e0ce410a89b1115e1b42104c2cd0c2e274c10480bb087e11c430e868f065e2a5221fc1f906361b5454a42098e7e100439f81ed107220fc10487950a1a17c420c4215936226ec5288a3f0216104445c420995120aa43b784f5092212fc20c88850a1907b651b8b7903d907e62748aed174607e441c883f08dd07e654485af0b6210f44e984e9025610fc104887914a228fc51a8215137222e40fc42cd93a608941b28a3709f210f405d8add16ea091427a8ba310ae0b3463c44718c822c3419d446f93a613a4576866b151210642f9892e86cb089451b89b70bc22e5c5ba860b151213d45d1805f0a2e25a425f88e911e21c0c3a641f79d1e16e423841718a1a1062000c42d03ee146428d85210a3e000451b8a910e7e05c441c8b511066106457e868f13a2175448884f5136e182c4a8894d111d05c60fb8a910e7e185c01cca850a8a165a015c58908ad00060fb851f0a4210b44e988351452292c548861708c22a5430c823700021e6c28a81f50ca6228449380390cd22e1c0e48b8d0c6a05c4015891108a907de2168a9103ee20d423741f7952a07dc1b2475f8d2e10ac38f436589d2089451b89b70bc210f41b28add0c1613d45d1885712a22534448475992a214523a7c9870da515de5488ba30da507b654886170e7e178420d8a850b2e0f9c27a85ab00be23c4474854503da19e428b874d097d0d96154843d16f21e0c61d88390aee21c41b28363140a09623a6c90f1549106e54889b70c2e2f0a1a0cc09122e0e4420d8af30fda1b5c1a0446f944a2de40048a91136e185c39f85e10e7a1d2c5c186d30b2e19d433c8a8909ea145c2374749952226dc3694747885a2b5464b86ed16851c5e7208ca1145d1bce1c886ff01722d14614871f0bce387c57987ed0e2e0b443798ebb0dc22402270c71b09c21c5c16886f30b723aea0fac89d03ea22c23a0cb7918fa148c36946e98eb6147c34e86d39522249c5bd82a88bd722b415485eb0dd1123638b86f305a1048616383510242123436981ad07060a1c3a2849102f11cf653181da8e7729cc28f88df17aa124a399cebb0cb512960e98429065a1292397c37d0725143e436850e8e5308dc5d184b10e511cb609c813b096231e4277472b827204ec25884ef0e530c6c18444718fda11c2392c04f04ba11aa1ecc5e3197a23245a283f30f161de470f897b145e1fc41bf83d905a1023e3a9808e87b30cdc2dc871e868323241bf8b4505a230a438f8336864b04dc2238db9064906de0db8a92802f005c3f5407f827a01fa0e6c3d9039a0d02173c2e71d322a0a1cbcec1072d142e760850a89c33b04270465b9d82196a390cebf072d0d2e75f834a8e3f3afc270471b9d323aa238cce970f41178e6dc85e28de7))) (q (ReplayFast.packedGroup 6 0x24c54c89d300f22a42049c09309e22a42049ca930126008431589d3152a0ab40b78a750702147434884a9016a27ea0b7c517152102d652b89110c021d54286846c812700842818001152213c454a8daf1c021b5c64d89d3004201e43858ce119ee30640c088a31526151c2da8ca301260cbc36d85990152043c59582690cc60f242e8862b0dde1c3c4db873514fa10f431e82451c8216e43aa816f13a602d40568b8505fa0d120b7cea31c2e23245a287e70fda0dfc16883370e3e1c5c3bc89171b89024e0008a950db62a4c2a38c190b323384054810f19ee06044518b2b04d2198c1e485d10dde1c3c7208cad0b7230b4508809303b21de46328b450fce054c70b8e1e82a725ec075c43706fe0b4419b871f145e112c2108ea28043274c01084f915210166477878500b2288c669402180022a4c2a38c190b323384054810f19ee06044518b2b0cc60f246908be503ca274c65682451522185c38585c705d2008407587df0fb61f840ce85e3152a1b6c30b8dc50f160e442788e4113a615640a98e011c2e1b5c22d81e713a6156430b834d0fd629fc504816e83cf3a8c1ec8a0913ee05ba0ceca9908e20672075c0011526151c60c859919c202a40878cf70302228c5958d2117ca2a4438584f1195a171c17485e31c82091433183c903ca2a5436d85b91b5e07641c880eb03ce196470b8c2d1936179c50883430dfe02e470f8b450dc21f9c21b83bd05a20e1c38f842b074237120f3c0eb1532000454985471832166467080a9021e33dc0c088a3165634845f28a910e1613c465685c705d2178c54a86db1b5e07641c88e41048a198c1e481e51c021b5c22d883514460e146328b79168a1f9c0f381cb0bf602ec4798b190a46100415441e799361b5c0008a950db632b4549854719ee16e46708c19185a164c50887971b8a25ec1f1841083c70a4c17a419d906a288c3888bba82df05b421d860c82530b4470b843e81d7008454884f1048a2a4c54a80eb0cb214ac64b8c4519a20dc429089110c02143415440eb80022a4c2a38ce119ee30640c088a31a422f94548870b09e232b42e382e91b5e07642cc80a9021e2cac2f18a950db60e4433183c903ca09140108e170bce39044e985591c021b5c07581cb18be02ec08582bb1632100463789f70fd6371475183d881d7326c0008a9109e2390454985471832166467080a9021e33dc0c088a3165634845f2870b195a171c17485e3152a1b6c0ec83911c2e1b5c4648b450b72198c1e481e50bce1f9c70083851c3e25ec21b8c2d0b2628443c9869708561c7c2468ebb05ce3712010ca93152226dc1228021025212743e287df0f7e1f840a980ea82532a440008a9509e2091401086591c2e3a3c54985471832166467080a9021e33dc0c088a3165634845f2870b195a171c17485e31c82198c1e481e50db636bc0ec83910bce2bcc0948a95048a385c72086db0b721d1c75186f3134904a664d85930dfe04a20a9c61713a62a54278865908e2325c3a38c4519a2148401389110a1a0aa2094c0b91c3e2d14370821480433a3c0008a930a8e30642cc8ce10152043c67b818111462cac6908be515221c2c2788cad0b8e0ba42f18e410cc60f240f28a950db6380436b8cbd0e1e2bcc0108e011d1e13c47208617152a1b6c4e985b90fbe1f846e2878b0ef231945a280d502a6288c401812882a70dfc16883371c2e108a010ca9315223484385800119c213c465685c705d2151c67b8c190302228c5f28daf03b238041c28e41152a1b6c2cc80a9021e2cac2f18cbd0dae31945a285b91d1e198c1e481e50e1e2bcc06a8020825305b430640eb953228b45118473033a309c472808982a615c2010ce170dae38040008a930a8e338467b8c190302228c5f285b91b5e07641c28e1f12f6112c38f848d1d761c6434b8793134900060008089000200844258a9880bb149c31989d30eaa12ac02e85c28077227401d405b9d1e015420f402180420ab400080190626229454a40218002008402d851d003220e434789110d261d440758ab7152903ae52a850d09fe102c3ca85ea80b700040108a550bee1a4c3a8805b0ad60952040c9d302dd008601080eb01020c8454840eb8042155a040c00117fe18ac16085f30bb10086549800101020082025cafd07fe0ae415b87f714c2012a040c1cb048a18ac4e980190a3a1d540948a95065e042c0288c130e1a16cc2c3857d0b0203ac22b8081087a0b242f6801b0ce2079c5f741298eaa1474122862b00322a54197810b18261c342c3857d0b02115c304843c8043008415d81ec804300045498a950a3a1d5413b862b13a600643988259154220a40a3812913120f6c57e883f085a1324010816f98ba18042e1412980020e7428e8aa1028e1c342d884e909ae15a431589d30e6207ac51d89a7050e10640f7887310f2098c35c86b3074a094421e822f0bda183a07fc7f7048e0ad43fe4001800213c4548404d94aa28cc5708605040a1e6c490808c800304a40008a91130a15e2000c04d00020c4454a404d80022a5411b8129009a2a6434c84ff14aa0c4c07f891111fa243c18482b1174e179437b8a6315222f2425186170dd61af445c82ea81ff04a40268a9907c213fc52a8b8b15222be44c286190dcd013600082ad0626090c0948a95046e27ec45286ed1222148407f89d30eb6) (q (ReplayFast.packedGroup 6 0x2a5436d8dc51c8216e40b4802111e6016415d856b025101666908e411c2e00846e28c190b32000467080a9185a12643d2891b0cc60c8c1b08a950db623cc5d1805b14aa1d840cb835906b62814347891100b105a60b482bb0ad60b6c0d288c9168a0fcc3f6837f05a20cdc38f8a2f12f6387c3bc89171b5e23bc09441699c82090c1818309017a2444446850d00b71b5c60c8599000233840548c2d09321e9448d89b7081a016c65e8c0913a613e41958dae82a726dc22b886910ca218c57681690b761542094c9b70c2e15da07fc517152102de0108a5509fe2e2c39e8453165a1bec3de83831136227c0a5843309a2122205acb790e520aa2050ca99004213fc3a9851d0ad214fc66c8a750d522af4427884d143209cc11a889681370ab420a8b4101270ab4189802109fe29541c78371151227141848c971222148402c408f80421d6c2fb82ad062613fc52a8309192e24442908b8b00b2023c3a38462811f325c29082ad06260c24488802114aa02142fb875b00b2121c3a38388810b274c2e64079995a318202cc02113a617dc3ad869e809729e40474021804213c4548402791921b5a010c04b00422a5411b8658804301e454c8a4b15220214010862114ea1a0c050402180f22a64042826f1522127454a82371496012c0108a930dda01641018a23106a23bc3c2868510fa009c3a4405980f22a64042883500b1021603c8a99152226dc04289d3096d02160008a930a8e30642cc8ce10152043c67b8c2d0932228c5958dc51b5e302454a804b1c2e08dc36d866307920d8403c8e41004234843768be51936245c2d083910bce308c4d286ff0172387c5a286e107e608540bb82031d4501e602580790d222a5203cc04b00022a4c2a38c190b323384054810f19ee198c616849911462cac1e480930eba385c7518a951b8a0d8436d823702a602140008a930a8e30642cc8ce10152043c67b8c2d0932228c5958b1b00960c4c720853b19363a3c2d08c230f160e442f3807881272a4c049804b055a0c4c0108a751402281c1218a95046e311437687471222026c10587f711660d5410e89d306ed026e01080011526024c53a804b152a0c4c15685b90a8e30642cc8ce10152043c67b8c2d0932228c5958663079234845f281e51936168461185e31b8a1e2c04d82370e8e23544fb84151522274c30b8001044e12744db863d037e1f7c3f08a89074615b457682d70c3d026e54a82370e8e3a8c18982ad1c2e1bb4590830d188a1b6c12184151c8226943798e8f04162c9c3fb861b084a22cc07f827504e20eec1bc85de8127145c5484085846e0dcc64b407995e61622025c04b11de01e454c8785144605b4548808500f22a6402588ef0f0a288c548849d136a008404d88350e221a145bc86d2810b29d431080a080f3012c03c8a9108ce188439a849d0d9e274c30640798096008403c80850f822a444e984f8810b187405d868f08d101e654884f1183216640008ce10152043c690891b1526151c67b8c2d0932228c5f2802100f2326c2d08c230bc62a44331832303ca012c3c288ef1c0216e454a8dc50db606943c5845b0ef21b5c0498a23141205b421d860680f3145c548404b809613c4548404b809601e40108a9914462a4441a86c5152901e6025850300f1020e3cb879312f61a5c20840799b5e30642cc800119c202a408786630f8e2a4c2a38cf7185a12644518b2b0ba2012c7208e010b7234845f28c9b02f609a42d08c2303b2133422d86d718ca2d141f980790f2e25ec21b83bd025101e60008a930a8e33dc6708c9b0b42308c4d2404b9b5e30642cc800119c202a408786630f8e33dc5498547016a05bc2e8808300f2380454a86db03ce012c65e8c091b89012e00080211c2e0cbc11b86d715263904700854719ee338460c8a911936188439a89b7018e228c5f283730216317c36a89d318260ae415b8085016e29c453387271d4606fc108805b087a13bc20986a50095079e00080831b5e2a5470b86db1832166467080a9021e198c3e38cf71526151c0b785d10dae390470085b902f60154464819d12f6387c3bc89171b89012e0258afd18420aec31d8935126622c20cece41168a0fcc075416f99c22cac1ba88a2816b020c6d78e01183216640008ce10152043c33187c71526151c67b8c2d0932228c59585d10dae2a540a9817b00aa1b6c72085b91c2e37144648917168a1de405a415399c230b424c88a30a8e328c64d85a0816b387c1f98152810701e453a89d30ab22a4203cce011b5e30642cc800119c202a40878d2112362a4c2a38cf70042326c06388a317ca05ec33187c70ba22a440e48e410b72274c27c82450dae01540418e011b5e30642cc800119c202a408786630f8e348448d85d11526151c67b80211936031c4518be502f61b5c02a89d3152213e41228559039239042dc89f7140e385c4648b4507e601e4548861d01762c6463e821e80f3168461181d9070a387c4bd8437134a1e4c34b80788107024c70b88c9168a0fcc2668c230b4219bc45f861d0176020c6e18acf03561a3c7518917062e06c419981f705461de2049ca931c8231945a283f31c2e387c4bd843706fe0b4419b871f145e112c75180171d1d01e6215871f09c212347518ebb002e092a010c02113a601e43f287e10fc618ac54884670e6a164430640798042) (ReplayFast.packedGroup 6 0x26dc39a8815087a041414384910ede2a242d5856b01fe20e400e40598042005c04f81291521005e54a804b059200840408a9114aa13fc02c8a910042114c39e814f002e2a4202cc0591d460f743ad861702de148458e843d020a186416385d7016e0f9c48886510b3d05be0108a55152a012c164843d0c4e1d6c52a850d135e1ca425982bb0ced053e01080c514aa274c2fb84f9033e0364004814b029e2a1a05bc3050d1e0ae415b84410e4a1eaa040ca950db6371460c8a11185a12642cc800119c202a4690827f0f9a1e9448d8e0100962db42bd85b9195a15bc0a981a51c2e1b5c269808101422a42040c0b7193a01640408ea282db274c5d186170d5d05a653a867c8097012c2788a9082a70df40ac40778042027c4db829f102a1cd43108a550bee2efc13d8a7b0a1e16ec0de404b9522012c0a98a99152a05a4256807682d32a540108a551522012c0a98a9913a6185c19780bb0216304c318416780ea0eba0acc2990c72163a0a9c0211522012c41a8a230176054c65d8b79152a042c29186170e91054e51686ad152a0cbc32c8c7901d607445b38b19026b20d4511852316f2008406289b7100a13bc2ee84b909222792075c52316f200844e986170bee249c3ad866c816b008452a89d30bee1d6c27c8805011a1e543a184b3170d028601080c509fe29544e985590c2e17dc00480a114c62ef40c5828709021e6c0fd84c50119012e05a8021153220d451180eb0ad62a540258ea307ba02d4548802114aa274c2fb875b09f20484488801b00062e1c2598743075d032e69080ca824300843ad8a9909fe29542448b8b0956166a075ca91016a008454c8a230e7a059a05aca9109e22a4403b8a910042012c75180b501022a541ee80eb1222102c3cf87951522008430b875b09121d2450782ec81d7012c75180b51522020400d8003136e008430b80eb057615ac36940eb8ec22d0420b8b74816f166467080a909321e9448d8e4101d631843c5408180021d7436b8e011832166467080a9185a284424c87a51a42246c33183231c8200842dc8cad152a1c2c30b875b0db637141b08e1705b6084c64d8c610f1603ac3718080816b008454884ff14aa1cf441a8a23152a02dc1568313188a083448880b4816f2a4402580171d4502d60a98a69016d005e0108a2308a62a5409a8835136e274c2ac8a091056152c0e4801703ba02d415c82b707ee0d540908b8c816b00843ad8617136e1d0429080b4826b00842298a23106a03144e985590c2e11c45048bbd087a20ac143874718d50406511873a81d706944648b4507e61de470f897b086e0dfc07582d119ea078c19b40a18a3200840628119026a10c44db8a5513a6185c2fb880512ce1e543694081900a01e2025c04b00422a4454c80c5107a020418981008103012c54c8a91152a1b6c0008021107a39040508c190b3233840548c2d09321e94690891b0cc60c8c1b08dc508a61b5c0628e011c2e084c02d88c9168a0fcc0bb897b1c3e02043bc4101820214842a78618820300840008a990e7a288c41e80a1152a20d42b58e1714aa1bb436d8e41041230642cc8ce1015230b450884990f4a348448d866306460d846e286d709fe16e40a9891113f6136415582c3058a02fc13c816905b62c6c389839111922d141f987ed077a0b441c3871f18523a3c5e781010e8a05641f6805f080204aa0b4cdc50042114c6908001018a28446168c1905b6245c3038dae82cf2a6441a856b0412274c30b85f70eb619b45de86230a66166a065cdc50042114c00080c5142230b460c82db122e181c6d74081942230b40008c190c0e36bc16d891680b730642cc800119c202a461684990f4a246c65e8c090c0e36ba025c05b152201da00ec021152a012c065851d0ea61ca43b088050a3a00843a98a55003a0202094c7530c4229545c788b5087a12ac082850e80ef008440a8621136e027c54a87530096295400c8167100a01e407f8129081624441808c1305720adc2b5812b05aa17bc03b8c2106a21eaa094c7950f362f1416a40ff881a071c095885910ba0dba03cca55171e01c6580808c80b72a442788a9100b6008407f8a63140e01c418982ad11aa0c242228a9480e303fc4fb8a0700422a4406289b700e2148430c879b0aae07bc5ed899703e623cc2a18541097231ba038c0ff13ee281c5bc8a63141229a40388a95088a0082038ca95152226dc01084ff14aa274c30b85f70eb6152c3698abd00061bf450a84a3080e1e7c141855a80b7026c02cc02114aa145c02c85210a32016c02c85190a3614847008e170dae30642cc800119c202a46168a1109321e94690891b0cc60c8c010836104262a5436d8dc51c8216e4479807105760ae415b856b19360b6c0d283d911922d141f987ed06fe0b4419b871f145e25ec70f8779122e36bc1338785095e31a416384850f5601e2038c5190a42385c36b8c190b32000467080a9185a284424c87a51a42246c331832300420d841098a950db6371472089b709fe29542dc8307122201c43cd861905c2175c16d81a507b223245a283f30fda0dfc16883370e3e28bc4bd8e1f0ef2245c6d78adb0e0a32b4345405b91aa0c145ed82bb12221e543cd84c70c320b842eb892707cd01667008e170dae30642cc800119c202a46168a1109321e94690891b0cc60c8c01083610426)))) (q (q (ReplayFast.packedGroup 6 0x1484286808c83672b5466881b2837b20144b281bf11f506ce000898d011b0004046813d133a1b4a046c805055211d43ca842d011a2a4a0cbc8d111d5064616c8a9108e22dda0c4c12d001e004c12b4143936e2a42019cdaf0db600cc3e64061828632b4385806082ff338411d80a902fa1e946568a9119361c2c65f872e82f729fc5ba41779c820dc436b8e011b8a3a8c2dc8001016a387c38b897b01fe240438d8e8f0d2e144c3c98601134a05d647784ee82e320c446f816708ea05b463741679062237c0a7c139027613ba02ec7550a3a2a54000824102761434395805d110a221c0b840c38ad20dc431589d30a3a2014154847517de295c51f85f31042309c5bc89b3029e106204dc371087a274c28e8a7902ce026c06188051962040a0b7ca9314aa20ac28e890502ce1b9c402866110d905b652b882082d300041a98196828300045ab8a94811f387c04740838a1a11d2004c009152901065f7804117610026000808300121b2c58940839522020c000816902820024224836482d32a4400080070011059e3aa869c82a725ec61480d50195053e3aa84c3095626e41188438828300044aa80088107002404141358e3203fa094c78b025104c60d28dc482531b6c1c840b7995a02da065c34b1202032a090ce171b5e07641c28e1f12f6112c1a582d1066e1ccc38c86970f262692082c71b01ff0d2c065c733019503ae6218e171c3d032e19b82d0816b1e2c36d8778813329cc0614035813200d401d8a908143274c09840998132295454a80b3063208dc59780b51522026401a861713a6028205ac8a5060a0aec488840b120e2c0204cc0eb15322a540598319046e026461b83050576244448680b3152a03ac54c8099046e30dc15d8319060a24445a382a101fd026605a88cd013203fa05aca95046e0c6454980eb15322a440598105186e0be4312830505760ae415b8911016a2a4430b89d30c7902d60598a5d019624345a382a108f60d4c1d880b4820b20c404c80ff952228dc29240eb949602cc54a883515220c6411b8a2901d603fc53987d508dd03fe1828911121903ae05982370632292c41a80eb13a629cc24140eb860a244448640cf94ba1c22061c9050185032e0d98bc68187147c0d1405780ae195c4c040b79522326c0bf40b587ca02ba050ca5510621d6c482807f0185023e1f781de810f38040bd891700ef3804202818880c332fc0a9404d85ae11e201dc61713a611c201cc6d718c9005e488822a8013002427989d300c22a42004c009009a2a42004c009152600ec54c80010482274c00b851d1522185c238803908261fac1a985130cf60efc15b82b9183607e452e833f105900e654886170e7e146c166803900be106435a8076802f00ec54c80010482274c00b841306a6144c33d83bf056e0ae452e80250f0e2a4430b8471087a04ac45886bf00bd005e01d8a99152a023c1b28a908013028454a800100120ed41058a910c2e05045424009953200241f084db152217c430b801703ea021c14386750cf2298c25085328143000412086ed062614e429b82ad0a4202fc1848a951522028439f85e1016901de2f985d8807700045258a29106a00ec549883504ee000454a80b703d900ee33287370126266c35a86bb0d6e1a8402f80770c3200ec5b18a9080ef1adc35d86b5106a28a427480010482017c56283b5059e0ce437a855500ed02de0c888be816b0004548820b076a05044db8478814300042e488f712222e5c286841a8137147c4828001131a262c0d140938002262c2c1408f80022a4439f8617021602ec11c832f0536165a041c001152a0f5411c8a99024e2cbc13b8a930392230c05f80bd0e1205d454840778ae601da040ca11183230b409b8779122e371203bc43d0db101862f08a37136e185c238806080b700041ab812700b501be3858cad1422371460c89a505261e9c670405b8a9208040004059873e069a028c71b072e0b441c3865b0b723aea026ca3711be185c4e9873f08e2147c409852480971c5c2674021800209041d983c4803b274c497816c802f17844db8ac48003000411b8a948003008400b8a99000229cc2af8ae30d5a1aac0264001803a000432c8a94803b005c0258a9115321cf441a8a2d0042114c5118001152a2934090814f12220f7426c85210039012e00b8a9901422a42000c017153200845118001017628b441a8a910d5a2a541978c7901d607445b38b190269000600080170042033c0258d211532288c5b682c919c228b441a8b791936014461185a119ea1b3402f82a880a3000400b8021019e2a4402880171532012c164822c80a32a646e28d211c02031454a86db08a6016c36b80cb0ef2319460c859919c202a4616849904fe0d8402a8e41168a0fcc2dc89a51c2e020a00ec6890169005e00b84f11521005e00b82ad06262a5402583f10dda090c00e809305661fe413c8a610211007600b8a9506260fc4047809a802f2a5400b832f00b2014400e8a9100de26dc03d8a7100ed01be00e802114aa005c54a805900a205a4197804b05920f7413e846b069e01bc1c68291063a0aec50a8bba80b3008400e89d30c561d4445a8a55013e2a4440a84f90296143c20c81f102cd007654a8017065e008425680bb0216304c4e98baf14aa18c4548401780960b2401080170a3a016452a809f1522) (q (ReplayFast.packedGroup 6 0x12c000824500722a5400e808d01ea06c459a8b7304c903d60d781c116e60994080408d803a03d454a8039009600041228a93105602345498a55012a03d4415801d152a00e40258001048a0d7409b8b730052274c521413786060c2c0b78329166a06a2046c98d199a274c0468151092a1b0424b84870352067c3be8a9101f20444403408d81ea2a4c2fb8a55003a2a5401c804b000209144e9831d02a20234000804b152a274c5498a551056047c5b98137148600a2046c30306160a7419485b7166a00a4080401d81ea2a5401c804b0002091400c80bf0a4202f42e4898d199a0fac07c81ad039e050418d8317061e056c5498a5509fe17dc36f801d00d620d40468c6f0826077200ec8c5026e007454841418096000400c824500722a541f580f9035a073c04a898d0a420c24488832902020704549882b14aa13fc20585f70dce168c3ca81f10dbe121c544816903b904de122838b071a260c4ce88b504b60bb2080caa30b9e0b4a07cc1b1166a03de5b9848a81eb00e4025800101ea00e404a804b00020d741b38369140a03dc122800106ce0da4502803903622cd45b9830b06522a5207bc81d035206bc549851d038629545b982dd036503d654a824516ae05840c785cf16e60ca418483eb061500e609b8a9319ea00e40048ce1183216640548095185a12643d2800b0326228c59583c90812012c03586d71c0200042dc8a911936168465181e501ea00246708c190b3202a404a8c2d09321e9400583c903ca0004548806b1c02091441a8a2302020d4c1b38369140a31f4291819081eb05a406e83951d1e385c751836706d2084c54a8dc5140a001c0d281d71a42232461183a9016a1fb470f8c431852264c07f890112f63904469867e807300246708c190b3202a404a8c2d142212643d2800b032604dc67a88a316560f24549840901f203dc07a806b0dae38046568a95049e17dc3ad8ca31b8a0d840d280551522326c3858477016a00e40a0849508c6052c0358137152600240c98ce1183202546168a11093233d4451824f19461b5c2cc80a90f4a2cac00583c906c238046e281a500aa0004548870b195a326c23b8a95016a00e40a08a23048a0d4c1b38369140a31f40aa414b93a6100c23e828f0296067a0c8ca9116e904062298193081203e407b80f50dae16e42018e17051e084c54a8dc51d46112400381a51d1e348408080c511920ea46118e41180a1fb405a8b45134a387c614879312f61a5c4808ebb0e660a9428582d0828302546e28a9500d6380405a8a910eb617dc52a84090dae0004122816901ba0e547478e1706ce0da41d48e1f160e28146218c7d133a263445a801d0dd2163472081d0811b2a4c3ad8a9514aa012c0358001048a20d436081a9017e148405e85c9131a100c1f5872b011904de204806b0002091421281371446100c41a835306ce0da45028c7d0a4605020aac8350a462de40008a91131a2b4a0a0ca9116e904de204842507f902560258137012a050209bca910c2e01ac0008a951562059c40288cd11a2091405d8c7d0096055455880bb18fa288c42d8b7918de2fd409b86d282ab05a41128130809701ac000812d025e110454a804b1562059c000812d025e110454a804b1562233403582d902aa288c5bc874882ab0004096812f088205a454a804b15622334035810b152220141128130826f261c19d413198de13bc20b8ccd0f2a1a6c1fe404b800201ac122812d025e11040aa8c7d0096288c41a8523032e04c4463824518fa148c000812713260642098c001024e1a3c48889930321012e0cb8155001233840008a91024e1c2c60c8181193632b40dd837d0b3202a43d2839300160f246168a11026e079454a86db025a04bc22082d900d61b5c70085b902d23a3c0258001024e2a44122812d025e11040aa8c7d11a62e8c46688c7032e264c0c8404b9c821a3c4888e1704262bcc0ec851d1a42111c09888c9168a03540e88a9319ee151c1e383251d461de402541d99522091463e8001174607641e3898d0c021b4a0ecca9308161e543a441d18b723a3c06a8e17081637140f880b50c32387c2eb897b089603fc4c68901089a182a0cbc001025a04bc2208a5714960eac1fc4155800204b40978441017a17240aa8a5714960c720aac24503a200045488127025e02f42e48155025a148422082d9048a0c24488850d032e102c3ad87950e9e1aba0cbcccd05b22a4c0cb41d180022a44290831b174604b40978441017a172466682d903a20004548852106360bc4093812d140a17dc3ad81d90966195400e41d9824e17dc5c28a9083a32a4c0cbca91032e04f44db86d2832f0aa423a858b052d01ae0008245055a33441898197025a04bc5488a95062201ac0aa8521017a281418485c903fe2004488879f0a1a2aac402406b8002065c54a8311025e0b6409682ad06263344122853705ba234c46681d103b2140427f806b152609e41e088010f3e2aac4b785c083b31434232874883a31434548800106ba172460d806b0a02141425f85af15121b4c62e89bf1382277c3464197952a00040cb836706d2281429b88cd118e234c1ae8cd10622143460d8371055106ce000899d131a264c28681bc832f000454a831115aa0ab41898cd1048a074454a831110a6234c1f5819717ea1a740d941d18a6e0c24000898d1222) (ReplayFast.packedGroup 6 0x2ec63e801c808300c4017800f000220c400d8167048202ec63e8b83003b201400e40318c2e2a42017c9b7152100760988a2318dd006e1888a9480330614549829b09ee2362007c00f014e2a5200bc62f0c262dc2007c319001e0ae415b8a9114ba2a5427886d4801f0ae405d8abf16e202945498017058e003c00c87f90212006c18c862b005e00741a482d7152a0cbc36a8a79008200c4275806d008e08644e9899f16ca1a9c24d4041952a036c0768c3080630c640da85cb09ba2c5200eca91003a02ec0da80a51526005c00c82b9001e1fe400d8319055a0aec01886730cea19e40208911060a165445e88f9167631ba020cb71002e0c6416382ad0ce610f454a86d514f214d408181a280632dc4315831902122a5420380d70b9600dc321401d8bf2006405d8abf16e218ac00d81cf152a0cbc00e402f936e2a4200ec0a108d5006e11b8a9480332a540528a9314aa2dc42fb82f3003204e440280d880332a4c52a85f7055a0aec4e9895d0f2a10f45e082a9117a03342e24017888200bc54a400581022a4400b86130e6a000400c80410096091400e82b9000a17244e9898d0882006c15d806b053e017447484c1006215a403e809080bb31bc2778417015e180200bc01b1d4616e40358e01003a385c36b800919c230642cc80a9010206043d2800b15221c2c6568c9b03760df41c983c906c2084c6e28d2102b20694464800508820b1c0208001133a012c15c85c9131a0aec1228a9513a6266404d847f087a040c7208b4507e61fb422881cf012a01742fc82e9069205dc0bc8a4b1446051c00b409b8dae385c0048ce10e1630640c08cad03760df42cc80a90f4a0e4c7008159034a232454a86db0b7202ec1358c2d168a284402e844707e62a4c67b80b50fda151c1498e1f0f2625ec34b8a2f0e3603fc75d87331446142c16884b51b5e169a020c9d300363172002c00113260914035804b003a020454880bf023e0aec00280410c2611c4018404180d6380400e8e170dae00246708c190b3202a404081810f4a002c122804b15221c2c6568c9b03760df41c983c906c2084c6e2809b1a420a640d288c9152a284445f8c2d088e02d407583f3000a02fc08f82bd00360aec0208a230c2e005a020cea30b721fb454a8e1700022674264816702ed00c654a851d0e5a04aa00bcc5d099210f4486816709ca005a002c0090136151c6e2808100d6012c548870b0002338460c8599015206043d28a95195a006c7518e170dae380400585b914aa144c5258cf71d1e228c59583c906c2084c64d85b50376328c0d288c907521fb4056806b003a0024040809b14aa000402580bf023e09145488b4714a228fc52b847f152a00c400d82bb0a3a184c39686af100a00145bc85bd082e28c4057836b008217e40e5819b02e6057455e8c80815b348445f82e9185a02d40378e1f01d61e4c61483cf0195026e548804b010202fc08f8a930bee007415d806b152a006c12289d3012b317423e8bef100a10f4015872c8103007415d82b700d60004122808106a62e945488a95000e26dc343840d1526295427f856b000502065488a9500d60204000898d003a0aec15b824508921034046ca2316f2292c09584f500050206000804b003a0aec15b806b048a2a54224822500be2a4c52a84ff0ad6000e1ea843d025624342778221000624442038c7901fa281202fc001152a1124112800705720aec15b826d086a141c4ff83550bd20bdc07d843d050605343cf80af0a29006e00e804b048a017c54a800101622a44112835d040e0edc1e6802105761294003818f011a0204000835d00420f3410383b7094a2a44003818f011a02c415c82b70a0e0d5417b80fd16ea006a040ca9314aa13fc000835d040e0edc1e6843d16ea145411080030f3e27a4086840680bf0004025898d003a0ae415d82b700d609144ce899900022a5454881db022208941e5835d13a601745498a7f184e017c549842d039e13043aa80bf035a020408a405f8d5e10f427784f500be02b422b88e9170a156c0c5890f0966128c262842704a6259a00dc0030035023620b8a2301ba0ffc4f48aa3071a097a040c13f15b101760ed8a550bee1d6c3ff856b0c62156c35788e90c590076035800100ba0074040835d0852263466683f911ce309c5488835044a2a5421a832d092a125c5af831b09dd020602e801d000226744c9808100ba007407980f101de03940258001048a0e7c1e9808d003202fc29080bd035a1c242e48a910e8a33341f58b750c8e2b9454a408d80ba007407280ef000203c41cf804b034e2a440038a9481032a5421a832d07a22a4c1778c5909661d0a02eca9500020ecc1538095009601ac12283c310820624083835d06ce264c5028c7d00ba0204000824507660f0c4cc8993131a2674420835d051a1d146558a91037e001c28381a71526073c52a87ff007225744b085f512da08440b184ee810320740d48b9d1526147433f8c4d1919017604a804b00d60174004809506e232b4122806b18fa3a8c7478ce1183216640548c2d142212643d286d71c02002c2dc87451522326c0bf870b068e0f240f281711c82385c1098af30fda023409d85ab0d8e13bc6d788351b8a021c0408b451c3e132a046c001133a26344c981bd02da2a445ba405d8352026c02e80c28073276c5568280803b))) (q (q (ReplayFast.packedGroup 6 0xb5c15681b50ba60c54059800f085e334416e80450a3e1a744028005027a1e540cc8aab15aa20c425e4005924e0aa42f686448007000c0078a95002202fc00080bd0b9214840038835144600142ab82410b5613d427288a10a1a2714488818d13ea2e4c3c38309056e110452e82c7004a2a4419089b7050e010c5048acc8023001c41a8a2314960004120800f000604e42d584f509ca22844e28ce50079000e00388351496000c00c812a800f000c54a80011522006c1ae8007003a003c0018a91136e001c000801b06ba2a541e5875d000a2b3400c8557048213d40b386250056186416385d700461c9c0068011025e192c014823f0c16025c4a8808a804700041ae8441004605a43478a930c1624444a88a8a80572e8c284850c803b0074096812f088205a46668b74803b201430b84c1009601e454940078012003c616800302fe338411d8a11183212642d687a500160f24548870b195a326c1a381e50dae006c3ae8e010002385c1098a950db616e41208521017a0dcc63085e3197a232400e816717461434720831b11de24445a28daf134a0c241f980070f2e1e4c15b897b0d2e192c21b842b1d1e04d200ec00300320aa43ca801d00022a4400d80bf152a012c09683c6803b2a4c52a83ae8037000c548800f0e160024616817f1936000454a8019195a284460c8ea3003a02fc29080bd06e61724630885300361b5c0048ce1185a08ec5088c19093216b43d2800b07922a443858c9b068e079470086db0bc632f402a85b902ce2e8c72088ef1b5e26946e28e17000e021c3cb8793044625ec017401d952226dc0018005159a003c0008a950032090400e82ad062633440c688d50105007600780010006002454a8019152226dc21e8ea3185a05fc670823b1422306424c85ad0f4a002c1e4870b195a326c1a381e5000a2b3419089d30dae155c36d85b90482380401889c90b56059c2728e411c2e084c015800919c208ec5088c19093216b43d2800b07921c2c1a381e50dae380410985b90002073c3aa875b0b522c642288d21152633dc08984410d020c946d781690bc613341c88077003900ae00a87270a32348422e8c61005637143c582bb034a02d403b8169003900c600283210aae0004120843d08ea20142898cb1050e106426f8b3f0a121712017c69707e628bc21b8104803b3a3c70f8b450752054a00dc853000211d41548a57015e057c462401980762a4200ac72d09620a6a003c00915221c2c60c8a11185a326c1a38779122e3712001ca950032000c15c8169017a00540098001024e003c003851f120a006c2a481a715262a440e784ff0b4608942ff401b800e241428f800514f2068a003c0010036001c548401b800602f40008241055e1b5c70b82b90d1e0cb44888303062e380472083d5003205a474780150026049c0048ce1001e30b411d8a11183212642d687a50b7234840c78549034e09fc48d8a9319ea0b6c0e7840b0d2a07946e280390426069414489e9052a2bcc46480dd18462d1475180b501aa30a404740038032000409382410036000c0b48a951522001c0c7801d00022a541ea8a91000e000c00d8127048202fc121804f167a1a1c347825d0cce2a4a00ec5c916aa0084666840f08120074290802f000209040e980f7073d00be0d6874501f22c843238b74803b189402c4003952a0064000812704822a4400e80bf0b9200bc0008241024e083c11282bb056e0ab452a84ff0ad6000a017ca9300bd00760008241024e083c5488225000e0aec15b82ad0a0e2a4c52a84ff0ad6000a00dc001024e006c15682ff152a083c5488007044a007200dca95152200bc00c8169106224146688a91136e006a017c167003205a40008127000e26dc206801d017e172466681c6803b20c446f8507152601fc277401b881a243200cc0050aae001454883210032000405e801b1526230c5488127103a1b2c5f9801d0e3a23aa00ec2bf0002230c53a85da8037006405e82bf1496000409384ff03ae007454a801b1521007624382870bea1b2406488c2803700040938019017a11fc107851b057209045118c7d10262dd200cca4b0002049c12080050032288c41a8a95041e0f5400d801d1522028c2598b75084e131a00ec01908a600142ab8287018a2a4200dc83500322a5400d8075120a24440008127041e288c00e8001024e2a541078a23017e17240b083b91522071a00ec68f07ee05841dc8a91038d006e00c84ff08a90066000812704822a4c54a820f152226dc00d8a93152a0ab400c401b906a103400c82b7011900660008a9103d2049c10786cb149609040028a23106a2dd404c86471922241a007ca95001e000400d82b70572297405d8a9108fe0aec1568005021600c40d3865d0032053c023804b0176003c00d8001056e0ae452e8031034e2a4432e810b05760ab40178b470082274c1b54019865e2a4423f82ad000209045498a550bee1d4400c801c80970d74088817a808f2a442ab85f30bda29ec21e85c509be0a1c171864903f9010654880af136e105c37c401d900a0072018c00f02160cbc000801b056e0ae452e80bb152211fc1568241039e072c5498a550bee0064402801c805f2a444db89d319961b4a00eca55080201c200dc00f0002006c5588a94803700c4017800f00022a440208b0907be20c400d81670482) (ReplayFast.packedGroup 6 0x274c11b804500722a4202bc001016606aa01ccb1708e200e202ac0010c5e00441cd40539c3e1b82027c7130dad013656880008083047408c8084806b01040018720804b00d4012404b82522a5201bc003009200dc0598000806f2d2401b85bf1332155c2cd83211521010602082d080930aec19e404794aa1162022c91111960c1201ac0350011010e0048ce118321664054404180060e1a01ec8351531003e0078a98807324b454c401d803a2a62008c0111531004e0098a98806f293c54c403383c22a62018c803153100be5c58a98805b248c54c402b890e2a62014c4f511420882012ca950db637146d78a930a8e2f9448b877919c20ba44d286d709f9008e70b86d70bf9007e3ca81b8803b270c23940198f2e229a009c8470c220cc2008ca7516e1003e5118b78801b1c2c548400b94e62a62003c8471531001616c86130351000e007800d000600d400c8a930a8e30b411d8ce10152043c67b80b300160c646d78005105e1b5c70b8007036a16e400889b715210046581807b17ee390453a824500a622ec15b8e01026605f454a88a31b8a1b6c59580331812084c65e88c9033a25ec70f8779122e02dc651400d801e000c0598017063200144178011000e003400982bf00ce0ae403280630886140429a86030a62168c00e80030166004c031800d088630aa00ec28702862d3c327801d006e2d2c31f401d836a127a00cc00f000602cc00b882f000e06d427f85310032105c209801d003e0afc03382b900ca05ac5488a0d136e14bc287401f801e000c0598007002e13fc2988023013e007a00ec0030032104c20a8417000e003c059801709fe14c4002882f0022009427f8531057e2a4400e88330a1d00960118024803b2a4427f85310a1e00743be8a9d087a144443a81f100521c9c6254025891e007a011c003057620c420c8c37058e08f200ec9b70bba24fc297886d03a90066003800f000602cc00b8125003a2d0415d801f0032123a00fc4ff0a6229545e0845907f500761b88a55152a009200cc4ff006a20dc29686a705962bec0c1854a80172a44417800700561c8c393802f001610642eb81228017002c4e98c5d000600d4417800700561c9c01787230f0a06d421e80190826007416b893317f1007609184af09f60b2c26a836d015e04aa00cc01905ae175c25784fb059613540ab841716e900664da833502460aa427684ae8017003c616823b000600d467080a90046043c67b802d0a8e001c01587270e2a00145338a7114ea0e9c72080b3105e1b5c70b800b036a1d74253842d1c023a3c0188057003e29fc5b48363057204cc6e2817d11462cac1e4836104262bcc0be88a31d1e0e9c72089b50dae385c53e80b7087a328c0d288c9168a03541bf82d1066e1c7c61480190bae007200fc007005629d43ae801e8063000c0598016805f1f1440c4023800e00ac393800f000602cc27f8023002e12fa011c02f000e00ac41780230e2a100427f843d08ad00be0018007000a0e9c059802b152a32cc4178023005a1c545338a710f0a00440da88fd0afe100421e88b11456128c2738245131e1d9433482b7057204ca016c00700561c8c4154023906e20cc287811b004500ae00285168053222c0c382a88047301401140258632005c48682bb10622292011c8810731006e44d88fd08ad005e18c801a800f2a4400b8003016600d4417845f039e06d44db80291936008c747802b057600942a685650ace001c23c874912662de2012c2bb105e053c3a4813d113a0092015c003000a20bc01489b70fd230da014c2371529008e36b8d21000600d4670800f185a08ec05489dd02fa1e9448d827f00c2079400b8e01000a02cc41786ef00aa13c47208af3136e2fdc12289d308e210f40da8971195a32fc3858e1711922d1406a80290dae0c6c4778c7d0a9a15745c082bb097e243427f8a4b004500a661b8025857631bc2e2841709d615842b1804d02ad008e1748120803b26dc4e98bf70c1a091459f8319170100664db8ea30032274c238860b087a1d6200dc9a317010066383860a802f000c01a80b308be06d42e9806910de0b5c0398315055a20bc00780170a3e237c00c875d14e62a5411b89d505ba143424980e306522a4400d820b005a0b7c055401b944626dc40686d28033005c28f8003055a02cc4ee882f08be073c4e98019048a1f544ea8a95096233442644019800a000c01a89dd13a6003c00b851f036a174c059882f08be073c4cf831f119e232c2548a5702ca242c0ca8a92802f000c0598cb3152900564db840c800b2a4400180b3000a00460e7875508bd00160028011002a000c00b80b30032006c5d5853d12220f9c00180b3056e0ae452e8abf057610bc49386730cf22de44868417146228ac52880af13722e942ba83268037004400280150032000c00b801b113a1d2200dc83111be17142b08563136e11e200cc005000600d40da82d70bba175c154843d17761e0c00c88df106233140a24019887a0aa4007842f000600d40da80b30032085c0958417015e034c65b815706ce0c142e484eb01a22974488875710f2012455f40198576106463e83030956034c43384170aa621c200ac0030166147428f8b71025a04bc2944011800a000c059800f0b5610bc27a89c5000e000c2a6814f05762eaa003c01515290016001803510de)) (q (ReplayFast.packedGroup 5 0x4e0018a2d093a00c400e841d0111003e0018dc50012010c003810f00b22a4c2a38b2b0a0634845f28b1b19c20fd41e48361152a1b6c36b8e01034a1c3c0008239162e003c5a485b90016308c1bd80b91522004c4db805b03d21b2c747801504360ea415489a502ce006472080d51712112c01a87331c2e307c38c40138006001c2818a93152a000411c8b17001e004c61680bb065e202463c82d9029e1d22009c003195a001c2818d211526151c0058c2319362a44021810f00b22cac6e28e0117ca06941bd80b919ee01bc00c801300062a4458b800f00760aa2009c0031b8a00240218007021e016454985471656140c6908be5163633841fa83c906c22a5436d86d71c020694387800b18460dec05c83f3183206ec58b800f001a33dc50885b902ce01547208daf004a0f8c21b842b006a1ccc70b82e68017001c67b8a110012000460c8694800f000c003801b01821d6c54a800b0bee113c00f89fb0962201400980d8803f000c003801b01821d6c0008a95001617dc1208b170736003c5488729124e201415485dd179a00cc56089910c2e19b2009c00309fe113c0038a95001600044fd8911005e2ac400d80c10dce00ac41585f70eb612c440283d7062602fc05e824103fe2d7452e80cf15b22a444db803f0c2e004c00f86d28067000c22780d8805b1ccc01a401b8006001c0008a9500162ac412084ff089e0c043ad8911005e122451684ab0055002e54880030016146c000839b145a00ac4cc85568017000c3ad804900022a54227801b062623cc0a7800f1692002c5cf84ef0bde00544db81110da626544b1401b8006001c0248001048200dc5c084ff089e11940178a9507d225cc2ce89b70da605240158a2c8017000c000831309fe012400d8b49001e23cc0a7844f05b2049c3188b9f09de2ca44ef862913961b4c4e08584800f000400382391529001e0018905000e00b4027805f0f2a1e6c005803300c1013e001844f000217dc54a805d07ae241428f80630f3e002c02786e680c7000c48280070059017e0018a1b120a001c0d5802d0006113c00085f7152a01741eb89050a3e1e7c005805f0dcd01863a28a91124e18540fe405f81be038439c400b80061e6c003800b046500ce482851f05ca12ac019405d8006147c482880505ca12ac27f844f005e00ce0018033152101660018059185a002467080011832326c063800d06fa06ec65689550a0501660048ce11832284464d81c480af027402940279c2e009a029c4bb00a5015609c8174809b27fc026404f81d2039a022ce17009d00460018011036a0002008c503152a0e6c000831900ae00440d0804d00aa) (ReplayFast.packedGroup 4 0x54a8001000e004412681b501662a44002800113a6000c18c8b80800f000400382490021001e0008a9309fe02cc005800700022a4c00580090166284a003c0411056001c00b80468007000c01c400b800600f2004c0030a7d001e001802a8003000c007800d0012338402183f5000e043c02c8a930a8e2cac1e48cf71422113c2dc80011832140c58b8b491a422a546e2836117ca08e436d8b1b139a390432c800b1c2e01146168c230f16012c0138b4507e6006c0018a950db637140048043000e043c02c8a930a8e2cac2818d2117ca2c6c67083f507920d841cd800f008a002c611804b0f16009c5a48b17089e27347208b4507e6000411c8659185a385c4cc85570dda024c0068cf7142216e460c81ff0c962a4464d8e8f0642035400a8cad00de00640018b49052e23bc00940198dfe36bc01183a10896006200dcea3186a0dc43f6801b00b632b400e8003162e2d243c28711055100766d789a500a6326c51783a100a1006e00180071526151c02c85031a422f946e2878b16922c5c22789cd1c822a5436d85b91d1e30a401a87331202015c6d7878511de1dd466940198e3200b200ac00316920a5c0038a93152a073400083cb04722c5c281844f009a07241af811700422b4c0db828b0051))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8a400a0400000008000a001000004000000084020000824100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8a400a0400000008000a001000004000000084020000824100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8a400a0400000008000a001000004000000084020000824100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 50, 53, 59, 77, 86, 91, 122, 144, 157, 159, 175, 206, 213, 215, 226, 229, 231, 235] 0x8a400a0400000008000a001000004000000084020000824100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j15.mp hpred)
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
  · change Q7.OrbitH7.ext p d 72 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 7) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 7 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j18.mp hpred)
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
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j17.mp hpred)
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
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
