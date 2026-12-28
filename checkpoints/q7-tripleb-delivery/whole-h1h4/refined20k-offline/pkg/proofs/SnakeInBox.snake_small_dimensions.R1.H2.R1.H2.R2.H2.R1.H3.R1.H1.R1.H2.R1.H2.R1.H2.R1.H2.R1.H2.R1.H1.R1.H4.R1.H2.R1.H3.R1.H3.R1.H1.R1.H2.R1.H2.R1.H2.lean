import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1111c5)) (.fork (leaf 0x1021842f851) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b23544c859)) (.fork (leaf 0x13224444809) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3642e85b0b416628849032) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ae35469853)) (.fork (leaf 0x1021c437851) (leaf 0x128820))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x10d1a7) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1da394718c5)) (.fork (leaf 0x10e195) (leaf 0x115623444))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1ee39c6b8c7)) (leaf 0x1762cc5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1a233c6384f)) (.fork (leaf 0xda1ac3182b) (leaf 0x12589a))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1c22844e899) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1121dd)) (.fork (leaf 0x11018f) (leaf 0x133836))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xda1ac32863)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf21dc39867) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x6a054)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x17627c4e89b) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xbcd722e2)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 89 [90, 91, 93, 81, 73, 25] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(bitC h 45 1 2 (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 3 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d232463889)) (.fork (leaf 0xe619c31823) (leaf 0x123816))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1e634c59873)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f636c6585b)) (.fork (leaf 0x15a2444688b) (leaf 0x105603262))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1622b41882d)) (.fork (leaf 0x1722dc4b837) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1aa34c62895)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xeadce252))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023fc60881)) (.fork (leaf 0x1762b45582b) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x110197) (leaf 0x138840))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x11a804)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1da1b43584d) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x116a2b)) (.fork (leaf 0x16626c49883) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xc214426849) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x17e2f45d8b3) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021fc3b86f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x19222424809)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1d239c54869)) (.fork (leaf 0x1b627c4d81b) (leaf 0x12c651278))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xc4581300)) (leaf 0x202304588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 93 [94, 95, 89] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 5 6 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ce33c638c3)) (.fork (leaf 0xd619431823) (leaf 0x122814))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ee3cc69873)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1be36c6985b)) (.fork (leaf 0x15623445883) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xea1941a825)) (.fork (leaf 0x1722d44a835) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e635c698c3)) (.fork (leaf 0xee1cc31853) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1622a452889) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1d2394628a5)) (.fork (leaf 0x16e27c4b893) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1ea3cc728e3)) (leaf 0x1f62ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x19e32c4784f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16629451883) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1a224446889) (leaf 0x10de14426))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1722dc4c839) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ee3646b897)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12d82a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1822c456891) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1762744d81b) (leaf 0x128649276))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xc0d7a2f2)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 4 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b633c658c3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x124818))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1f23d4798e5)) (.fork (leaf 0x14227c4e821) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x11518d) (leaf 0x10960b264))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x20230440841)) (.fork (leaf 0x17e2dc4b837) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1b235462895)) (.fork (leaf 0xfa1d439835) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x7)) (.fork (leaf 0x15a2ac4682d) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1722644a889) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xb7d68236)) (leaf 0x17a2ec5683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c234467851)) (.fork (leaf 0xde1ac3382f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023e46c8b9)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ce394718c3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xb615429843) (leaf 0x17a2ec5a8b3)) (leaf 0x17e2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1f23646b8c9)) (.fork (leaf 0x2022043f841) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xc611421803) (leaf 0xba1540e815)) (.fork (leaf 0x1762dc59893) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1de39c6786f)) (.fork (leaf 0x1ba2844e81d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xc7d8830e)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 2 2 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 6 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ae33c648c7)) (.fork (leaf 0xd619c32863) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1f63d479873)) (.fork (leaf 0x17e2844f897) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1f63746d8cb)) (.fork (leaf 0x19226444809) (leaf 0x1308b0))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1422741081d)) (.fork (leaf 0x17a2d459835) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1b635c698c3)) (.fork (leaf 0xea1cc31853) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x2023f47d8dd)) (.fork (leaf 0x15229c52889) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1ae2644b893) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1be36c6b8d3)) (leaf 0x1f62ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1de3446784f)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14227448821) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1c237c6b89f)) (.fork (leaf 0x16224447889) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x2023c440871)) (.fork (leaf 0x1722dc5a899) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfe1dc39837) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x610a212422843084)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1b62744d893) (leaf 0x126645274))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x11d88a)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 90 [89, 94, 26] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1b234464889)) (.fork (leaf 0x1ca1b432863) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x14227c4e899) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c23746d8d5)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x106e06262))) (.fork (.fork (leaf 0xd214424809) (leaf 0x7e0ec1b833)) (.fork (leaf 0x17e2dc53897) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x2023c470881)) (.fork (leaf 0x1622b45588d) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1422644b889) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xb5d64234)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1c2344678c9)) (.fork (leaf 0xe21bc35867) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x112a23)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023846c8a1)) (.fork (leaf 0x16a2644a893) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1ea3945a8a5)) (leaf 0x1f62f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1b235c6a859)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xda1341680d)) (.fork (leaf 0x1762d459833) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1422744d895) (leaf 0x13d84a))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xc658523e)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 1 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 6 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ce35c63847)) (.fork (leaf 0xe61ac33863) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f63cc71873)) (.fork (leaf 0x17e27c4781f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f636c698cb)) (.fork (leaf 0x19623c45883) (leaf 0x103e00260))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e636c69893)) (.fork (leaf 0x1e61cc31853) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d22e454889) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ea394628a5)) (.fork (leaf 0x1ae27c4b817) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb1d5c2b6)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1de33c4784f)) (.fork (leaf 0xda1ac3282d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1c62cc51883) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1be35c6785f)) (.fork (leaf 0x12e25449883) (leaf 0x1348b8))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1f22e45a899) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x102a03) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x18620c21803)) (.fork (leaf 0x1e22c456831) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e23a4738c9)) (.fork (leaf 0x17627c4d88b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xc2d7e23c)) (leaf 0x2023045f8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 0 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 5 3 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1be344678cb)) (.fork (leaf 0x1ce1dc33863) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1822844f891) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ba3544e85d)) (.fork (leaf 0x19e27c4888f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1a233c2884f)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1b23544a855)) (.fork (leaf 0x1ea1d439835) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x5602c)) (.fork (leaf 0x1da2f45688d) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ee39c71867)) (.fork (leaf 0x1b22e44c889) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xb9d6c236)) (leaf 0x1822f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1de1bc3582f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e6394718a3)) (.fork (leaf 0x1aa2d44e895) (leaf 0x114621440))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1f63cc5d8b3)) (leaf 0x17e2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b235c4c859)) (.fork (leaf 0x18622c41803) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x13e25c0f817)) (.fork (leaf 0x16e2cc51833) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x2023c4768b1)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xc9d8c240)) (leaf 0x1ca31461845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 2 6 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 89 [91, 81, 25] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 7 3 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ae324638c3)) (.fork (leaf 0x1021842c851) (leaf 0x121892))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1f63d4798e3)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1f63746d8d3)) (.fork (leaf 0x19224444809) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xca15424845) (leaf 0xbe16c0f81b)) (.fork (leaf 0x10f1b3) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xee1d439863) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x110a1f)) (.fork (leaf 0x1111a7) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x13e2644b893) (leaf 0x1368bc))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1b235c6a8d3)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1be3446784f)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1822844e891) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x12223c46889) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xde1ac33863)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf21dc33837) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x79072)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x13e2744d81b) (leaf 0x125643484))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xbdd742e6)) (leaf 0x1822fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(conC h 7 (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 3 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1b232462889)) (.fork (leaf 0xe61ac31823) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1f636c4d85b)) (.fork (leaf 0x15a2744888d) (leaf 0x105e04406))) (.fork (.fork (leaf 0xb212422809) (leaf 0x7a0ec1a833)) (.fork (leaf 0x16e2cc4b837) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ea35469895)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12a824))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2023e470881)) (.fork (leaf 0x10f1ab) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x115197) (leaf 0x11de34270))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xb4d62234)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfa1b42682d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x2023846e8d9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1f636c5d89b)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021fc3b83f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xba1340e80d)) (.fork (leaf 0x1762d459893) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1d239454869)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x12d653278))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x11f80e)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 1 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ce35c678c7)) (.fork (leaf 0xe619431843) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1f63cc718d3)) (.fork (leaf 0x17e27c4b88f) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1f637c6d85b)) (.fork (leaf 0x13623c45883) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xee19c1b827)) (.fork (leaf 0x1ea2d452895) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e635c69853)) (.fork (leaf 0x1e61dc39853) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1722c454889) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1378be))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xb0d5a2b2)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x19e31c4784f)) (.fork (leaf 0xe21b43582d) (leaf 0x12681c))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x16629c51883) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1a228448889) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x17a2d44e895)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1021e43b839) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x12620c09803)) (.fork (leaf 0x1e22c456891) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1d239c728a9)) (.fork (leaf 0x17627c4d893) (leaf 0x12964b276))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x11e80c)) (leaf 0x1161bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 0 2 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 5 0 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3943a86d0cc1963084504a)) (.fork (leaf 0xee1a433847) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1c22844f899) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1c23746a89d)) (.fork (leaf 0x13e2444788b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xda19426845)) (.fork (leaf 0x16e29c4b837) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ea3646a895)) (.fork (leaf 0xea1cc32835) (leaf 0x12b826))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x4e01c)) (.fork (leaf 0x1622b45288d) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1de39c71867)) (.fork (leaf 0x1722844c889) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xb8d6a236)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1e234467851)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1161a5) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ce39471863)) (.fork (leaf 0x1aa2744c895) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xb615429813) (leaf 0x17e2ec5b8b3)) (leaf 0x1f62fc5d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f23646b899)) (.fork (leaf 0x12622c41803) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xea1541a815)) (.fork (leaf 0x1762dc59833) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023c4778e9)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x120810)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 101 [102, 97, 109, 117, 69, 37] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 2 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ce35c648c7)) (.fork (leaf 0xe61ac32863) (leaf 0xced96242))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1be2fc5089f) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1f63746d85b)) (.fork (leaf 0x11e23445883) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x102145) (leaf 0x7a0d416825)) (.fork (leaf 0x16a2cc4a835) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b635c69893)) (.fork (leaf 0x1e61d439863) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1722a453889) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1f63cc6d8d3)) (leaf 0x1762ac4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1be33c6588f)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1c22844e821) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x14224446889) (leaf 0x10d613424))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x2023f44087d)) (.fork (leaf 0x1722dc5a839) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1b235c69897)) (.fork (leaf 0x1ee1dc39837) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x640a813024043084)) (.fork (leaf 0x1e22c4568a9) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1b62744d88b) (leaf 0x13b846))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xbfd782ee)) (leaf 0x17e2ec4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 4 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1d236464889)) (.fork (leaf 0x1ca1d436865) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1822844f89d) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x10e18d) (leaf 0x1328b4))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1722d41c835)) (.fork (leaf 0x17e2dc53837) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ba3646a855)) (.fork (leaf 0xf21d439835) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x5)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1b22644b889) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xb6d66234)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1a233c64851)) (.fork (leaf 0xfe1bc35867) (leaf 0x12789e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x16a2744a893) (leaf 0x13583a))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x17a2ec568ab)) (leaf 0x1f62f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1c23646b899)) (.fork (leaf 0x2022043f879) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xde13c1780f)) (.fork (leaf 0x1e62d459893) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1ba2844e88d) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xc758723e)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 1 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 6 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1a232463889)) (.fork (leaf 0xd619c31823) (leaf 0xd259d338))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1f63cc59873)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f636c6985b)) (.fork (leaf 0x1962ac45883) (leaf 0x131832))) (.fork (.fork (leaf 0x104147) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1722dc53897) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1e61cc29833) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023fc78881)) (.fork (leaf 0x1762b4558a3) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb2d5e2ba)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfa1b43582d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1be35c4f85f)) (.fork (leaf 0x13625c49883) (leaf 0x110619268))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3703e0600b916c2a04c038) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1021f43a86d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1322240c809)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xc357f2fc)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 0 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 92 [91, 96, 84, 76, 124, 28] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 5 4 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1a233c6588f)) (.fork (leaf 0x1ce1dc33847) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x14227c48821) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x10e1dd)) (.fork (leaf 0x19e27c4780f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xea1cc2a853)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ea3544a855)) (.fork (leaf 0xfa1d42a835) (leaf 0xf15db256))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x5b036)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1ce38c53867)) (.fork (leaf 0x13e2744d893) (leaf 0x13a844))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xbbd702de)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e639c718a3)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x114e22442))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1be35c678c7)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1b235464859)) (.fork (leaf 0x18624c41803) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1e62ec598a3) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xcad8e240)) (leaf 0x1ca35462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(prev h 3 3 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 7 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x19e324638c3)) (.fork (leaf 0x1021842f821) (leaf 0x121812))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1ee3d479873)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1be3746d85b)) (.fork (leaf 0x15224444809) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xca13424845) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x10d1b3) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1b6354698c3)) (.fork (leaf 0x1021c436851) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x10ea1b)) (.fork (leaf 0x1101a7) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ca38c628a5)) (.fork (leaf 0x115195) (leaf 0x13683c))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1be36c678cb)) (leaf 0x1f62ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1be3446788f)) (.fork (leaf 0xde1ac3182b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1422744c821) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x11218f) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xea1cc32863)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf21dc39837) (leaf 0x12c828))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x7506a)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1b627c4e89b) (leaf 0x125643274))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xbd5732e4)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(bitC h 24 1 0 (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(conC h 6 (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(filled h 52 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 3 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1a232462889)) (.fork (leaf 0xe61ac31843) (leaf 0x123896))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b632c4d85b)) (.fork (leaf 0x15a2744688b) (leaf 0x105e04262))) (.fork (.fork (leaf 0xa212422809) (leaf 0x720dc1a833)) (.fork (leaf 0x17e2dc598a7) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1aa34c62855)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x2023f470881)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x114197) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xb4561234)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xda1942682d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023846f8a1)) (.fork (leaf 0x1a626c49883) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xe214426849) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021fc3b85f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1762d4598a3) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1d239464869)) (.fork (leaf 0x1b62ec4d893) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xc4d82302)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 1 2 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 5 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1c61ac32863) (leaf 0x122894))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ee3cc59873)) (.fork (leaf 0x17e27c4d81f) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1be36c6585b)) (.fork (leaf 0x19623445883) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xce12423843) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ea2e45a835) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1e635c69893)) (.fork (leaf 0x1e61dc39863) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1d22a452889) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1d239462865)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13783e))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1ee3cc738e3)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1de33c6388f)) (.fork (leaf 0xe21b43584d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1f23dc738b7)) (.fork (leaf 0x15629c51883) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1be36c6789f)) (.fork (leaf 0x16228448889) (leaf 0x10e615266))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1822e45a899) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1021e43b859) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x11620c05803)) (.fork (leaf 0x1822c456831) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1d239c728c9)) (.fork (leaf 0x1b62744d81b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xc157b2f4)) (leaf 0x37c3f8600bf16c2b84f03e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 4 7 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1b633c6588b)) (.fork (leaf 0x1ce1a433863) (leaf 0x124898))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1822844f899) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1fa3746d89d)) (.fork (leaf 0x11718d) (leaf 0x10960b414))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xba15426845)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b235462855)) (.fork (leaf 0xea1cc32855) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x87)) (.fork (leaf 0x1da2b45582d) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d239c53867)) (.fork (leaf 0x1b22644a889) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xb8569236)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e234467891)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x10f1a5) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ce394718a3)) (.fork (leaf 0x16a2744c895) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ea3cc5a8b3)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b235c64859)) (.fork (leaf 0x20220430841) (leaf 0x12f82e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x13a2540e815)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x114a27)) (.fork (leaf 0x1ba2744a88d) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xc8589310)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 2 3 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 6 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ce33c648c7)) (.fork (leaf 0xe619c32863) (leaf 0xce595242))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ea3cc69873)) (.fork (leaf 0x17e2844f88f) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1922a444809) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x14227c1081f)) (.fork (leaf 0x16a2cc52835) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xea1cc31833) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1622a453889) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x16e27c4c897) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1ee3cc6b8d3)) (leaf 0x1f62ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1a233c4784f)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1822844e821) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1a224447889) (leaf 0x10d613266))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x2023e440879)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xee1cc33837) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2402803004003004)) (.fork (leaf 0x1822c4568a9) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1762744d88b) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xbf57723a)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 4 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1d234464889)) (.fork (leaf 0xea19431825) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x14227c4e891) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1c23746d89d)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x107607262))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xf21d439855) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x20238460881)) (.fork (leaf 0x17a2b4558a5) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1722644b889) (leaf 0x11f637270))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xb6565234)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1e2344678c9)) (.fork (leaf 0xe21bc3582f) (leaf 0x12781e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x202384688a1)) (.fork (leaf 0x1aa2644a893) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1ee39c5b8a7)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1c23646b8c9)) (.fork (leaf 0x2022043f87d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1da3945686d)) (.fork (leaf 0x17a2844e895) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xc6d8623e)) (leaf 0x1c631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 1 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 6 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x19231c62889)) (.fork (leaf 0xd619c31843) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1f63cc69873)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b634c6585b)) (.fork (leaf 0x19626c45883) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x101147) (leaf 0xda1ac1682b)) (.fork (leaf 0x17e2e45b897) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ba354698c5)) (.fork (leaf 0x1e61cc31833) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x2023fc7e881)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xb255d2b8)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfa1b43584d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x16625449883) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1be35c4f897)) (.fork (leaf 0x1722d44c839) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x104a07) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x12222408809)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13c848))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xc357f23c)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 0 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 5 4 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1de344678cb)) (.fork (leaf 0x1ce19c31827) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1c22844f891) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x19e27c4788b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xda1742680d) (leaf 0xba16c2a853)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1aa3144a855)) (.fork (leaf 0xf21d42a835) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x5702e)) (.fork (leaf 0x1da2b44682d) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1ce38c63867)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xba56d236)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ae354698c3)) (.fork (leaf 0xfe1bc2782f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e639c718c3)) (.fork (leaf 0x1aa2744a815) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ea3946a8c5)) (leaf 0x1f62fc5d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1c23646a899)) (.fork (leaf 0x14624c41803) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x4207c0e81b)) (.fork (leaf 0x1e62dc59893) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x2023c4688b1)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xca58d240)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 2 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 7 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ce324638c3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1f63d4798d3)) (.fork (leaf 0x14227c4d897) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ba36c6985b)) (.fork (leaf 0x15226444809) (leaf 0x130830))) (.fork (.fork (leaf 0xca15426845) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1722d459835) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1b635469893)) (.fork (leaf 0x1e61dc3a873) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1131a7) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1da3a4728c5)) (.fork (leaf 0x16e2644b893) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1ea3cc6a8d3)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1de3446788f)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1c22844e891) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x14224447889) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xee1cc33863)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfe1dc39867) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x2102202402803004)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1762744d893) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x11d80a)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1d232462889)) (.fork (leaf 0x1c61cc35863) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x15a2744680d) (leaf 0x106605262))) (.fork (.fork (leaf 0xb214424809) (leaf 0xea1cc1a833)) (.fork (leaf 0x1ee2dc59837) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1aa34c4a855)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023e460881)) (.fork (leaf 0x1161ab) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x13225c4a889) (leaf 0x11e635270))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xb5563234)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1da1b42682d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ee35c5b877)) (.fork (leaf 0x16a2b4548a5) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x2023846c8d1)) (.fork (leaf 0x13a2644a893) (leaf 0x11161b434))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1da394568a5)) (leaf 0x17a2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021fc3785f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x13a2340e80d)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x11f88e)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(bitC h 20 1 4 (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 1 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ae33c63847)) (.fork (leaf 0xe619431823) (leaf 0xd159b244))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f63cc718b3)) (.fork (leaf 0x17e27c4b81f) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1be36c4d85b)) (.fork (leaf 0x15623c45883) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x620bc1682b)) (.fork (leaf 0x1ea2d44a835) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e636c698c3)) (.fork (leaf 0xe618c29833) (leaf 0x129822))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x2023fc778bf)) (.fork (leaf 0x1d22c454889) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1da394628a5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb155b2b4)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1de37c6788f)) (.fork (leaf 0xda1ac3284d) (leaf 0x12689c))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1662ac51883) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1be35c6789f)) (.fork (leaf 0x1a22c448889) (leaf 0x134838))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ba3544e895)) (.fork (leaf 0x1722d454839) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1021e42c839) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x14620c11803)) (.fork (leaf 0x1622b448831) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1d239c72869)) (.fork (leaf 0x1b627c4d893) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x11e88c)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 0 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 5 1 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1181cb)) (.fork (leaf 0x1ce1bc33863) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x14227c4c821) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1fa3746a89d)) (.fork (leaf 0x19e2444788b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xda17426845) (leaf 0xea1942a845)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ea3646a855)) (.fork (leaf 0xea1cc2a835) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x4f01e)) (.fork (leaf 0x1da2c45688d) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1b22844c889) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xb956b236)) (leaf 0x1822f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1a233c48851)) (.fork (leaf 0xde1ac2782f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e6394718c3)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1ee3cc5b8b3)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f23646b859)) (.fork (leaf 0x14622c41803) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x2023c4778d1)) (.fork (leaf 0x1ba2744681d) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x120890)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(bitC h 36 1 5 (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 2 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ae33c638c3)) (.fork (leaf 0xd619431843) (leaf 0xcf597242))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f63dc79873)) (.fork (leaf 0x17e2844f81f) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x13623445883) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x103145) (leaf 0x15a29416825)) (.fork (leaf 0x1ea2d459835) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b635c69853)) (.fork (leaf 0x1e61d439853) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1d22a453889) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ea3a472865)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1d239c728e3)) (leaf 0x1f62ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1de33c6588f)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1f23dc798d7)) (.fork (leaf 0x14e29451883) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1be36c6b89f)) (.fork (leaf 0x16224446889) (leaf 0x10de14266))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x2023fc4087f)) (.fork (leaf 0x1722dc54839) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfe1dc33837) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622b454831) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xc05792f0)) (leaf 0x1fe2fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 4 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ca19422825) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1c22844f89d) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x10f18d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xfa1d439855) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x85)) (.fork (leaf 0x1da2b45588d) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1422644a889) (leaf 0x139842))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x11b806)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1c234467891)) (.fork (leaf 0xde1ac3384f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ca2b452825) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e639c728e3)) (.fork (leaf 0x1aa2744a893) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1722dc5a8b3)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1c23646b859)) (.fork (leaf 0x2022043f861) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x7a0d40e815)) (.fork (leaf 0x1762dc598a3) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x17a2844e81d) (leaf 0x13065927a))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xc758730c)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 6 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b232463889)) (.fork (leaf 0xe619c31843) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1e638c69873)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b634c4d85b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1318b2))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xde1ac1782b)) (.fork (leaf 0x1722dc53837) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba35469855)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2023fc70881)) (.fork (leaf 0x1762b45588b) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x10d197) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb355f2bc)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xda1ac2682d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fe37c6789f)) (.fork (leaf 0x16625c49883) (leaf 0x110619430))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x14227c4e89b)) (.fork (leaf 0x1101b9) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12e82c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x15222414809)) (.fork (leaf 0x16e2d459893) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d239c64869)) (.fork (leaf 0x17627c4d81b) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xc3d802fe)) (leaf 0x2023045c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 0 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(bitC h 27 1 1 (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 5 5 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1a233c6584f)) (.fork (leaf 0xde1b435863) (leaf 0x12581a))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1822844e899) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x10f1dd)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x20238440861)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xea1942a835) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x5d03a)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x13e2744d88b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xbc5712e0)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ae35469893)) (.fork (leaf 0x10416f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x11562326a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1de39c678c7)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f81b) (leaf 0x1f23646a899)) (.fork (leaf 0x18628c41803) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xca15422843) (leaf 0xba16c0e81b)) (.fork (leaf 0x1e62ec59893) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xcb58f240)) (leaf 0x388350660c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(bitC h 45 1 1 (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 3 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 31] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 7 6 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2e34513440192f625f413843ff86ee0dcc46983fd94b22b121fac5ff15690fc6265849e87db250c4a68ad087d313345338abc877b238c1de43e187b60f0c1efc37d06fe09821dec8e705010ee63018ab4876f02441324393881a109c5258392874f049c094827c872b2cb438c43938ff6274c4cf439190f621fc138438f957a09bc58a826a870f0f6c55a438386220db61ba837104c10dae1bd837904c10d9e7a98f6286170c2c6dd4363861636e21b0c30b1b6d0d761858db486b70c2c6d942bb8576333a1acc2bb19990d5e15d8cca86a70aec66443518576331a169c2d319810d3e1698cbe869b0b4c65e434b85a632ea1a4c2d319710b8e1718ca2868f0b8c650433585c6327a199c2e319390cc61718c9a865b002c649432b85e630ea194c2f318710c9e1798c36864b0bcc61a432385ca3062175c2eb18110c861758c0685db0bb45fd42f785da2fe216ccbeb05ee0b645ee431f85ee2f6218ecab30b390c6e559853e86332abc295431394b220544e0431187a60f0a187cab5007a03ba186c2870ae2221c2b2430b9b5e00046d84303839a2aea177c07b00e10ba655c86c516a21b0a173cc1118260222171cc9705163262169ccb5196e05ae55d816b0cfa2af2166cca5161e329a163ccd119a606760ce8aba8577330c14a8cc4819717440658abe8217320c6408c551612315a080c10118d9002e0058c7d18da050c00582f105e631f40858c2b1876313400582f305ca31f40858c7f18c6319462a8c57189230e41818c28828730fc5838c40821731b46108af91845002e185810b05e630f41788c2f05de307c1758c0f02860b1c16682d305c60aec0058f611ebe2e7a005c00b17590aee15d8bba85c70b9c5e242d385c62f4a166c2d317c50b1e1638bf282870ba4600410b85e60bc417282eb05da31446298c3f188230ec6158c2d1842306c6048bfb02160b641668bdb17ba2f5c5e581431791042e5f58be502150c2e17982f105ca319c6348c5518ae0be46268c3b185a0c0e60c8c1115e6304a17ccc5718aa30fc5808c4085ef0bdc5e3828317910bde1668bca85e730c41478c3285e30b941778c1c85cb0bc417982e505b20b345f68bef17ce2f6c5ee8bd7179605045e442f385da2ff2178c2eb18150bbe17782ed05d22ffa177c2eb18190bb65fa800317ed0bae601828718090ba616382e517e10b1e16982c717c10b4e17182d317a10b8e17382e317850b9e17382e91ebe3d745ce42e980162eaa173c2bb17710b9616382d917bd0b1e16982c7179d0b4e17182d317810b8e17182e51eba3d6c5cd42e580162ea2171c2bb176d0b6616382cd17990b1e16982c7177d0b4e16982d91eb63d645cc42d980162e9a169c2bb17690b361638bbd059a0b4c7ab8f5517290b4e0058ba2859b0aec5d842c7858e0b347ac8f57172d0b360058ba4858f2ecc15dcab1175d002e5568ba0801300245a7800a856b00245a6800a856700245a5800a853700245a4800a8533002459f800a800f0024598800a800b00145708006852b001456f8006851f001456e80068007001456d80068003000456c80028517000456b8002850f000456a800285070004569800285032acc5578acc84fb2ac45568aca84e32abc5598ac884c32ab45588ac684bf002c555800884bb002c554800884b7002c552800884b3002c551800884af2a5c0054255952a002a129ca8b00150946538800a849f27e4005424193ee002a11cc967001508de4b2800a846b20b400342319052001a116c825000d08ae41180068453207c0034227903a001a111c81b000d08863f78002843b1fac001421b8fca000a10bc7e1001508363ef800a83eb1f6c00541f38fb2002a0f6c697000d079634a800683bf1a4400341c98d1e001a0e3c68d000d0716345800683871a2400341c18caa000a0dfc653000506f62dc8006837716dc00341ab8b6a001a0d4c5af000d069e2d68006834716ac00341838b52001a0bfc5a7000d05f62b1800282f7158400141798aae001a0bbc555000d05d62a9800682e7154400341718a9e001a0b7c54d000d05b62a5800682cf1524003414d8a8e001a0a5c545000d052628d8002828f146400141458a2e000a0a1c50f000505062868002827f001c2858004827b001c28480048277001c28380048267001c2828004825b001c28180048257001c2808004823f000c27f80008237000c27e8000822f000c27d80008227000c27c800081d7000c27b800081d3000c27a800081cb138c00440df89a6002206ec4010011036e1ff800881b30c9c00240d7864a001206ac3230009029e1788000814b0bb400040a385d20022050c2e70011027e1718008813b05fc002409b82fa001204cc17b0009025e0bc8004812b05dc002408782ea0012039c173000901be0b8800480db05bc002406b82da0012034c14d0001019e053800480cb0294002406381460012030c0a10009017e04f800480bb0274002405b8132001202cc0950009015e037800080ab0194000405380c60012023c05f0009010602d800480530164002402780ae0012012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2ae2309c6c51571184635f8ab88c1f289c562460b94562b12303c0091531180e5118ac48c031e6c55f45ff945a2b122fcca29158917c65128ac48943128456245c385462afa152c2a5157d13a61438564866b1e7455f43278f2e2afa176c793157d050e00484e881670cd40598c8b190632040a180b31916042c6408c83191a18c46368c7118b60bb461f80cb1881050e55a812e8167170c1938c6d028617c42e180b305da317462183250b5e0b9c19082f70b720c7c5ea8ae717ad17c62e18ab518ae316c05982ec8287315462d814305d902ce61f80b3188117be0fb82d1055117ae73785191ce114a655f87ad0a5106be0d78ab88bd32b1452d86f30b05178606380c304c1177e55d819702c60c0a2edcabb02c207640eb45d385b6012408c45d1882209822dcc5b917d10c9e1938c748b6716cc79345c58b663c922e1c32718ed0b9e1738c148b5f16bc61245bf9c3a0d7c70f45bd9aae1d346ac45bb9cde23a473840d5867a035419f451f86da0f5c1e444c5800a09f21f8cd95058e364a1c3cd651ace355c6ac8d4b165e350a196c737157903b655a80ef15f603b2191c5dd0f250c3e3d3879485f30d14572834085e70e1c55a80bd061d0bc6561841d05cb11c422242e381920aa20eac1d515750b8647288e115a10b4e1f88ac481ef2ad407b8ae501e50b3623b818908a10b1e1708aba85771314562415d81f614fa080c2830a3d03ee0ae866f1571034e55e86790e8e1cea005c2cd0b760aec16982eb19660b8c19182c700160b9417882f31926320464a8c3f05f203ec6208c3f190632046088c1301a617a455a40fb983230b40808c3f1902308407d4101987630a461c8c4f18c6040463c42c7858e3124196810b18bd0c8e196810b0646318c63d800b192916ee0c98cdc859b33c467785bb19be0b3467045bb85d632bc1a78359068f064c66d42eb868e16ec1938c7b05d60c8c63245bb99220c9c63a8c6d191e320c5858c80864f0bac6308c5f05f20bb616c8c4485d70b641638c4a85b30c9c2dd85bd05d60bb42dc82d88b7b0b9c60b45bb8b5e309a2dccbe500a22f9a2dbcda1000e368a2dacddb000a37721fcce9f07f23a82233c4671dee27ac77c446795723bdc2338ef88b673c8c25c8f2086573d0c15a8f4486533d2c0048f4c86470b1c627832b0b5e0bc461542c786520b1c1738322858f16bc614419399a2064c66882c7157e1a8466941939572334c0c98ac28b63373440b8dce84cb099455e42939aae0a4c6ac446d958a11b42198a228b5f30840498c2283a3320464186490c860a020e6c5230bf501b655d81cd00da07422d6c281051e09f2218c40f05fe10c22d5c5250d8d16a625c8a03094d1676434859c8b4f15cc38c459d90de0a022cdc16b01261cd4132459993422dec4d1459186de0d9413e458580720dbc19f4583958a288c5c38a2a84df09bc55e44a389462b122c0c6c1157115fe0ce86a1157d12e651f84b9158915f6315828083f707e40fd82608af70e9c01b80f08ac728ec4b78a2c8ac31ec41608ab88abf114c22d8ace8abb205446e455b9586117c0c684468ab3180455a424d84ea055c126455781e603e43d6803b157115561d3827d006e03e205cc1fb00e101460288aba816b02d405c82608aa710942118260846b237411a88d28aa309d4136454f84ca09ac037827784ee09f22a6c08501dd152e15782c50f291526322864715a1151e4ea89d1139e274c140863f0c822b422a2cedd13ae3b7a29fc24715de092a29ec94512a22b4229acabd093a125413245338c96193456845318ade17ea296c6d50da22b42295c6d30db22b42219c899086514a655f869d0dfa1e5228ecabf0f8e1bcc3cc451b8f5a1e5228cc8f911e60a0228bc4bf073111e655d841708f2145658981d28a27110c51145119a1a348a287cd5704f63562286c8dd16b6235a285cac30832142623884fa8a0f23745ae88da853f0a7c55f4505938a2dfc4e4450385aa048a280c69d09ff198c32d44fd958611145a0844889f71114561429b9e160a6c78644f995a223c446e44f78cc609c211ac1a7046913d655f82cf08b113ce76e8edf13be2784140448f902a296424744f185b6048a277c94f083d13b657b811c89d7289c5bc8a2c89cf0f1459d83c089cb390472b44e39d560a6475644d39e5a134a270c419093d137659e84a489b71d0455e44d9881a128226bc811043a271a26acabf0b9e2a043cc447d88fa3cda269c47d1e6913464e889cf15a1133e2e185fc898f29545268ad0898b129c593849e85432afc1508b250539130653e8a550f962a62256cab90d82077c35f448194b21202248c6690501123e22188d2891312dc0fe84a2890f12dc2514483873a2cdc1cf4481902a234a23fc8f515a111f679882b31e6511ce37f86fd04e1110e449844288df1e5c5bc879c88db1bec37b827088d32ad43d685c10bf505f60be827088b32afc108829c8887224413841d783ae2aea213cabf0f7e109a11ac235050110d62008312853b0a7455f4433912e09c2217c6f31589024e049859b15790a9e55f82d5054d10b655d816908e20c0a114c8d304522362215cabd02c209ba214c67b04e1109e0fb82a68843204c469441f91b62e0446c441793e210560e88aba8827002453d89ef14aa2a62203c7530da61f8a202c85f16fe218a201cac51456) (ReplayFast.packedGroup 6 0x7f4251472d85da2db431a47278daa2aea391c18d04c11c8655a84df0e06149415a471f8fea200c31e471d859e0aa238ac50b15751c3634f869d04e113fe34e84fe8e172ad42ba862907e91c264b8897304e11c1e0cd818915721e9c2bf83348b17115c36a44db8b161d2426d8b6b0c8d1be64b886f88e0b09840fd814e8e07274c4ea828083bb066c0c48ab90afe146a01ccab903ba00e40d845159576145420a4701896e12e42f846fb81761ada37cc7f70ac51b562238b1f089d174620785d08a9b2ad415e854c85bb0b2c16e8ace8d8f1f0c3d1846e8d8b0bec17a46c3805e02ec0c3861e8d832b1425b820b09451afe25b807d073112262448ac48d7b0854109826088c700cc23146bb83b2077413e46b9810a0e62231c30708c60cf235bc031033e187a35ac5d509d11ac64bb897904e11abe4bb880f0c79020604080f28b5f16bc73246ad9c963992343ce4b1cbd1a167118e388cb737e470645b59bf2384a1f8c3f10b6919666ae8d728caf35746bc4655880e351a329cd311a8d19466988d4c86a30d446914193832633fa327cce519fd17f60c98cf88b73339467c45b78b62196c73a45b18b5e196473045af8b5e195c72645af86b6195471d435b8696194c712434b864216dc70743218b5e0c841a5835b1b8916be2d88dfa864316b419086511b1516b62bd864f1ae915ee2b585fd1abd15ae20385b91a91101e20385af1a65101e1a8856b1a490d461a483511a1d0d260c9834919f50bbe143801306d60bba0c9c3310326339a187c19b157e06240d0830f1571012e00e801b156a02c42bd402b8506012c015436f8f6a001c203436586de21b443b83650b59140614589790dfa14022d2c9610b4916ce4f986868b4329a4400454194d21a12233ca850b410d9e542854086b32a0c49e42d985b20d6217bc2d918e20bdc2338c8886630b64198836718e50a6e14d85b28cdf19bc2d946ab9db23ba2353cedb1dcd1a8676c8ee68d373b0476746999d823b3234bce8f06c11a567358e808d2739ac73f46919c823962347ce191c5d1a3670d8e2e8d17386c718468986ae3812185cd7f06151a0e6c0830a8d0335546b4467f9aa635a233ecd551ad519d66958d3c8017002c68d4673801634621accc7106610b661ac82d9188d0d666218c5c86533cec194434f9e720ca21a3cf391e7d02ce0598d02863f02cc680400b8166002c68242eb863e33a2059c673068e0d641a780b305d632c2339c31f19d919c618f8cea86533cf4194447d9e5e11f22d9cf1d0b65171678c85c485373bd414d466f9de60a6a1b1cef106c5138e777836286c33a741b0435d9d360d721fcce9909c60fe475244e389c63ac232dce5d0cb3392432bce370cab3884329ce0b0b6f16c46fb43579b960d5a1a9cdc906a50d366e3834c8b6b370c1a545b186b616dc2da8dc10b6237422dac5b51bbd16de6f48dea8617364418543339b1e0cca192cd8d06490fc66c4832086b719441ad85b71b0e0fc46cb45b78b6e3692328cd710c9f356c2fecd450b7334bc2d7cd210ad7342c1a8ccf70693064c6714331990e0bda0c9c46703260d441a48ca9190a0cc20c9c19319a9119e637836798863162173cbd705cd0cae5ea82e686530d9c194832b1e910ca61948f5086cf0d9c233832b1e8d119e1948f4e85370a6c78484671dfd0a6e14d8f1286c70d8c78384671df90d8e14d8f1086c30d841fc8ea886c3138c75a435d86ba0fe4753435d89c63aca1abc35706ba16c46ec435d8b6a379a1abcde91be50d4e1a983570b62375a1abc5b51bc90d4e6f48df0869b0d341a985b11ba90d4e2da8de2869b37a46f7434b86960d342d88dd2869b16d46f0434b9bd237b2185c30b06960fc46cf434b8b6e36b2199c36306660fc46ce43338b6e36aa192c361064a0fc46cd43258b6e36a2190c35d06420fc46cc43218b6e369a18fc31f06ae02cc656834c863f064c66c42f785ee0d4c1a5833319550bde0c98cd685cf0c942d782e706420bdc18f85b88a4f149c01e8ab48acb3c044f88f0287bb3a541ee8e92899b13342ae454f8a9e2af205cc287012202e20a7c28b032e058c0a74563800220c440887f28aa30a1c2b5856480e30a1c03c80708a930a1c055809100e113fe14584fe8a8f0a1c05c45318ac62b12276cabd02c2154226fc9cf13a215242a344c1956a171c29844278f5a109a004c0090981111616387d2861b111456140478bc61b941864027808e009c09142b5956a17f45ab83b885472afc14f8b1d054506ce1ec82b508b6137a0d8cab903622c340d9412189da0482237c46f157d02a614780a8894b1294562449f893e2b12253c4a71589193639f8abc8c971cec55e46478e7a2af2322c7391579190600387e28c7f1b1c55c463d80021fca159c2b314e518ee002882e8c730ad426f40f381e62ad22fdc5fb156918de2fe8ab48c6b1e6455f46338f2a2afa209c95108250c76049831c8c4f05ac559867e85eb000417a46258516053a311c2950d351886143807081df03bc55a40f181e22ad207ac0f51569187e141802a83a7074c55d4181852a06020e7c1cf157506de0db8ab88c3b06c455c41b5836a2ae2226c44d1585111e2238ac28897112c561444988922b0a30dc28b0cb509a61348abc84d709ac55e426784ce2af2136c26d1579113e2278ac28c331b0c55c46178d7a))) (q (ReplayFast.packedGroup 6 0x244a3d2cabf0f821e9431a41b7957206dc57481b492a32afc1768b610c0104be0978643156917262e4856d0dbe069242bc8571569253606c827c92932af46a085bd128b352c6b048a3956a315c45147d1874e1f4213bc27504ed250e1b984b7095124f6444888d04e10696446859509d102d60d2800d006202d249cc03106790e1e6b383871a82352a298ca590a6124de062861e816b098405a861e926b148c08049318fc61d4414047579aae1d5c6ac492d86822ccc19f4929815602b413041af90d63b220c6cab9031a06ba489c47706052446180827c921f2ccc1ce49098bca178c13849038126234a480cabf0bca23ca47fc94b11a523f60b586248a372afc386851a91e7044c07488f3157d23ee51d896f11c5152e386854a835f2ae422f81ae91e71e9c386863291cb1b9c5208a2e9183230455d48e3933e2d9c4d248db8de6296c51741af807606ba468c0371045233e409863c8bcf28f451740f58b9e179c45a80f484d32af41368af704d1233655d81d315d60752465c153057a0912464c3090fee0e6207acab5006e0f9407a48c7858a0912462c095074d230e55f82c705b62104396455d92961572460c045117f0b6c18148bb92de296451748b58b9e04a455a44d589aa0b1c20a4221873a0e8403e82fb04c105f6041839c82930524110817c916338247148df50cb5175e2eb876c915b296c30140f181de0174078457d8c5215f2455c30708ae0cf204ac245012a0922454c3010689229e55c866d13d61842360c9eb0891136656284b309b1129656284a5084a1b042a944a5958a12dc25284a704120daa360c36b0d81228e1988800913f0db43d54887896e0e6204fc0a3013e10523cec29505011a5e05880c9156a032c19a42eb865633d455d8ab919c21f741758cfd1a2115962b2879c87bb0f7434b43f987ba0fe2338c32b0ce10fc63dc83f086430cac3dc82e70642384a1a6c7b9069915ee19582e70af635e21a9c7b906a51a263dc8688863f0cac18f487386560baa0c9c2e70656064a059c32b01650d2e19587b905ce0d2a32ac32b05ce19522b5c32b05ce15aa2d8c2e70f720cac2d8435b85ce0cac3dc835b1c7117f6173832b0bf916b619582e70b59200e173832b0af635ca1a8c32b05ce0d421a4c32b05ce0d22198c32b05ce0cc2085c32b05ce042a203c32b05ce101c6a64675801619d22d7c32b0f720b9c2d7466f8aca19ba14dc56505350d8e2b2836289c71594271469b90061a6a34cc8030d310d761ee835c86c30f74748836090df200c75e486b90063afa434c5c70b9609c20cac195033209823adc50f1ac91d5e3ad87570501217e4f884fa90af03d457180f282cb11c40b283028fd728ec3f54581957218fc5b3858090a3073c58f81d6909b38741b28e1e90972b0c23b819f09f521266ab82911ab1210e56286f314ba180a420c6f3157920f62c788d685472afc15782a29077320c3188c8090731c0c4b785048f272afc3798abf0a3a1f1c5b68792906f25bc38189a2906b2afc0cd82cf054920be3fd8280905b2ae429187bb0c2120ae55f82d1015e170a414c2e7065633d41a84827888e2d1422448259066252c4934823956a03c457780f488972b0c22f81890895153655a803b07ca1532410c16903a90ca623e85c509a60ca240fc505102a13444f789c0903b02f415782a290371eb40428ab48ce71fdc4ce423192b2252c273400b865619cc40d8cf3103208c4005481b863e002a40cc7dd19bd200e75b89751d710cae65280fb194d0b9e40182e70a4e0caa401cab9065600fc17343299e820ca2118c2eb0165089e113823111b52006641812f19011ff61eb83cc8f0f08c411388d4845b1e1c55e4223845a088c46e47f98462089c46e47f3805e187a317cb550c6d18b6316862f15a1010e01680430c3d1fc623884508fdf2afc0cd87ed85aa0a823dbc7b707710c5618a82f48fd725bc30747b1957e0b3c3d841a791a61ebc46e81a705011fa652e87e78b2e234a3f2cd0703de34223f1cd570e9e356217bccf50b710b667318e7682170b6408582f68fc337f470847df9a0e1b3c684402981e600a407747dd9a0e078468447db8b2609c23eccab90cce1b3c30947d79a5a34d23a8cd570ea235623e9c201040609823e8c08f01511d2e46e81a711a5197632e861a8e8b1d143a5473b957a1d1c39d47cf8afe2ae23e6c2d502311d2e3a58ad08f8b399c73d47bd8b2a09c23dccdbd061236fa3d9cabf05aa1ec60cd829c8d8701343614317862e0bd23d7c80911ba08c443247838f060ef446c445985a211623c1cb5d0b1e1e0a3d5c3d7078505c630881710c251e8e76a8ee28f430eb413e479d8cde138c23e85c5068e134c1a7479b8cda185a3ccc74905010b5e16b8ace8f2f34d46a547958dae185a36ac6d515851e3656184710ed11e1e3a4858f0c8d1e0e1de8281101223723bec56d09d11de655f829d1632170a3bbcac5040a1dbe25b84a08ecb1d94561476d8b2613a23b5cab50af21eec2fd47699586066c27d476583361d8e23b84fa8ec321d44388ad08ebf117c55c866d13d6268a26dc4db157902ee05b80bb04c11d764f884488ea724ac49984d08e9b27c423b885a8e831fe42b1473f88be00ec19e473d84d22c4c135473b8cf2193239cc9f10891187655c80d50d761872284c1890a111cde51d8ac50972) (q (ReplayFast.packedGroup 6 0x2a3c3ad86548ad72a3c3ad856a8b632aac3ad8a8f144616c22feca8f0bf916b6547875b0b59200e547875b10050d46547875b06a10d26547834882172a3c08545118eb61442203c75b151e101a33ac75b0ce9002e3ad800b1a5634fa2d7caab0eb62a3c51185ae88fb2ab423e44d3955a134a56acaab1c792b4e3ad8d28959b1d6c69342b7955638fa0edc2b703b606d2565c9570a76216a564c8151395129e56284a7165612821e0c3f307811e661e18b0507951d1e3a38798958f0f9c19e4ac1806629c255bc5e107810d6e1ed873e86971d6c5558a8f06961a14557835a86532ab414d83288497143c6a041b79572055c0db809904952ace0038ace9563358c696865294d729ac042428985122b3a32bc65706492abe4a98e08955b3ca45318f2a955738cc1bb8e34870f35441c34297858e0a5c31a429185220a3413e475b9a3a07fc68f46f59586117c36a4207957a350c6a7875a83ff081c55f86f503fe2af2554c0bd07b60f0a553c1af1da92a96418883304e124e61f289389547274c4d2472383221c8a550c65907e100fe293803f15712a7e4e988e284ff355c13f8d588ef32afc16880c90ef12a761f980b107892a6e1f980b107912a6646b8b8911a92a5e2308448952b2b0c206858a950b173c5424a9384e224f431e4a91912a222c1e983c882ab05540a748a384ee09ba198ca8f0662228a547cc3f188202fa526cd371a962932546c3f91c291366259840d09b22cac2534a8b82b6286a544c6e30dca09c2543c08515690cc6198810b107631b2542c7ad064d2a0e0c78a7b88be112238ec19b0e3929d60198ab90a4e16024e4c9c7170227223dcc0fb02b626723cec197033e0f7a1ecc3d107b116de70e85911c3d0d761928d611aed0cae70e879d1c3d01861cc806107410b9e511835d06561ee417385b71d110c96511832487e3288c1f8433394460cca341ca230d050c2e511830a8697288c1a5435b94460d6a539c457158529c606380490c3d29be156871c94db2b14540888b0c051f5e6b283870b7a1f5a535c4b9147a0912534c3e90996270a533cac308be063c2234a65957e20d457e87b094af341c36b8d0894ab387443b8e1e949b143c6b0499b88c2115c4cd44b1896218e2523c9c1171e270a521c01700220f7a51fca3b117528e60028280946f01fc07c4a33877a280c2c7841e945b2a0423988ba8fa301fc3e84967811e259a515ca8111b528a613c8273159d15462c48550944f1bac3768270944b19ec30d4955958a2254301470b956a25545a8870a944736141608d82816702cc67a8cfc94430dcc3d54a1f933628765c7899c8bdf0ab4064818f0bdd028612280a1048d286e04282bd048a1ba6591824289c31b6c37386e9157a2b14265837309c10bf622b82fd06792866562836b0edd285649482ee8bb32aec0c483028bab17542ec82708adf15bc2744a1391a62e1446a40a992b2252c1e5406392420f0a02ec27d04ee020c02cc05d00c601640544a1183360aa222cc459157d1c760fb871c941f224421049ff957214944ff447f91da11fa505c94f12b20f12502c0850489280e1de8281101a23724ffc1670b0127f633c89c487b30f64567429f957e0abc05e829e93670f4c1e5499f8a4a18da4aacab50aea18a42ac482f94761c0c41b88fb0cd220ba435cabf01921fba340cd57051a35621cfc39f15ea0e82152cabf053e2c0c152467d8d0219f46ab8d591a9e350c5978d40835318dc0d485fa8d370abc34cc20505510f762688ad1148a267a1b0c3dd0d350d361b08698864b0c941a6431f863e3452059c0b31a2d1a6e435869a90df21ac765435786ba39cc744435386a61ee41ab8e068f7f0d4c70143f986a638021aec3f910dd0b16746835c819b03344d942c185822ae416287bf156919ae096866a900f201c4aa49fb958a081c4564981855e02f40cd871c843b087440884d716d6272a35cc4bf0d71229e22f88a691870b544614165832e05923f5c7eb15891d064b887409107115c56147158afe1c52284c50915851d7e22b875e8e4f1c9c56146af91221aba35ac6e50ae21ad2363c6c7157d162e2c58ac285df00341774851809226022ebc88d0bad1e76436859110ee1e7236fc8511575161e36f85690b0e13a2396c72d157d198637186610d3a186a37cc8830df127e625c8a0909450676103819d0f0a0a723ffc309155e1ffa327c6710c9d02060408ab4834b1b7c0d249f794b217fa1e3c959129603241e349f5948217e24f9ca5d0bf1279620d841d04c1278e060862093c32b142a984a093bf154c17a49db958a21f452c87ea93b3296420149bf88ae111a18ac41b062926f6745835c937721fc2c9841e936f013430f446588ca18e24dac2b105562b3a4d9c0cf04c126be293833c934f21f4562466b8e0619ac4cf49978cca186a0d2c571034926461f983cc9313033431040cb8182031413040bf817e032c55a498387ba1a624c0c0ad030e1fca02cc05900b609224bfce7712db21bc74383f892d71eb44ae49699a0e14ac684473d8e7a2af2031c06100ce092202ec05d00c609224b3c02100322af4168854e92cb2ad41fa8b510ab1258e37886ef04e11f46010801f003209dc3e849619cde0ecc7384131990632040984561957e15844aec32716ea18ca4aac7090fea18f24a9ce1d1672387a489cabb0336) (ReplayFast.packedGroup 6 0xcde77584e2814f079c36f40a5814a029c21283368c971bbc2e38270871b149415a81750b010d5639084df0aea259219bcb8107190cbe1ed8b80814b013c23b83f309f6113c0cb832f066e0d540528b808c8b19143258b7515792f06261855e80e3082c03849bb833e065c1ef483f80fe0ef4141841f137616343818b310b32198c138883f119d01fe33489d51341016603f80589753029c2128ba88b27164c4694bbf8e06238a53dc18914f52ef60b4826497771e9c5448632977334d44a2c94515fd2ede22f82cc87d7116c1f542f78c9e0bdc566499d8cc6267234dc0af0d3519764f5844e81ef19dc32e4055956a24a4130807100aa02541d380f6976b2bec1304bb38afe13ea5d8c47710962ebc27d4b43833e065c13085e116852ade1f98ab6975f065c1304bad809a1bea34dc19b05aa1a6a5d5c1e303d209f25d4c0bb07c12e9e3d485cf0c652e966b0833292a7194c198895297471d242d349c793962dac4e34b5787f22d5a297c52f06350a1614281809743165c32347d38fa628425cfce2b056d2e7655085bd0de1195637886550b7a2a825cdcb650c012e661ed879896bf2d7c73d4b4d86da2d325bec6f30c1d2366001829091af23645be88d6972f01443a64b95880228aa4a1c1fd128504e609c8c82964f195c59383248acb1c8c22342d9869a393c16c8564972739dc16247e38fc607425c6c0b113212e263df8e148a9339e4162407983fa10942a983df00f1085610a8548970f29641f48486970317844c84b7f800e2b425bdca3b15e52dde641853319012dce2f285e312121c245b7c7f7119d2d9e36d87470e31197e32f861a959312e451d84a0869f29645644347868e0d3a5b1c67b15492d86019855296bf2d547334b2981962ca25aeca81106620c459e4b478ede2d1c2434b5b968e12825acc10b0b712d5e70a8b559c562b4a5a8ce5b0d0d2d3e1b98b4d87a61e62169c3df05a5121e1b984869647275411a4a3f830a28fa579c96f145528565308815148d201e6968d350ca22c8a378cd2d0ad62a8412588028b8f171c37842899aae356414982888d23004c00a8a148d07044c08d8806816b004400780b486a71a0c1a9430b86160d4a344c6830d1111f61858688868f11f41a342b7856e1a4256dc2b71ca92b4e15b8e52863f0c7c56940b381662b4a199cd7d06652b366898acc945b222c51643c1817e0f022abc2c10aad0c8e1918abe95072bcc55a4a4d92e22b6a0edc1db157126065418ac28cd704ec335494983ee260236ec9730db90a5e05f829682cb059455d46ef8dde25cc33d84fe8cb329344a443f18cb20fc203cc0790a912d2e1b983d707852d264ea8677139112d625a84a0968b39ec72d8e669687024408c4b4180fa02e203ac08b00e92b064e489cb14c6166a401c80307e1061e0c38ac080b7099402d826c965f358432b4a4d965e293259fce5b1cc52cc61de870316620a0259ec47312b515ee1b98310864b15ec1924b3b8e06272a586ce7b16192ce633c83bc966f05141384b358b1e237a3bcc1f70ef1270e0f689c28acb3b4476185450ac92cce288865095eb04ec57a46598caa143c32c4b31901a1fec31d42d985b20b12175c2eb15992b567148ad4965f2c9c6b04b2d98da042a595cc83026a3202594c2d5055104e66408137027115be2b78270964f16f46a14a5594aa0fc2405c9d31016272a592c2db02310c8e3e38322962321bc76a4afd807e17ea18dc0510635295658486588dbb1b7457e486d9c3a387c52a886c82df05bc2fd495399c22ae455d8cf50fba2c42458cad512a622c2591c9490a1e358258ec28d03012c666bd8332929b014c4a64b179a222b32589ce2715a92c462dc8510961f0824105826084cf2c8c1334b0d937a1592585c5111a6d2c262888652960f37fc7084b059cc62c0e7138ad51c9d2c0638189c692630a440028930929334dc4a44ab1800a07424a4cd411292352c5584aff9aee0c92574c5111a6e352a03ac0750c4104e609c8ace8f470d1457483428b5b16b41f845658d4206bc3d18564947f0ab41028a3e8fdb2afc06487ec95fb19ec4cb4afb809202b435b4af98baa09c429d81008a5f0d9c29744b18b1a107a1f5c2c307d612c257bc2710d6b164c35a46858cb61a1257ac12b077a163427744d9958a0dcc26c408f811e09f24fdc20503ee27ec55e4af38a4a18ac15a4af1936a0aa2577c00304ed1436406850c8f672afc06487b295d70b741324ae18afa0ad241ec8e710791bc63788ae095cf29445684ae583fe0844319416f82de0fd21e8c3ef07a20f12571c3e7125e0f0a570c5950add28fe16a82e28783173c1e0436387ce24bc1e2432986c60ca2067c0cf0fa520d655f81f710690196032827c92b721f451f460792b6181a56fc27304dd14f629e892695bb04b409d8ad895471fec5514adb8fee204431e46af8fee1aba0dbc2c10f5a06da148cd570522356256cc703139614144058ad78cf20a02563c7030a092ab633c85048edf2b141b9876e95570a3c1404a8f958e0fd2529ca5315a121b6436828087b30f64567834501ba0f32511c81512ae1d6e2cb8a61142517160b5850489a7171426942e795561d6c54782e690531d6c54788288acb2ab42b2468595561a12190c75b151e288c190457b951e1d6c2bd469195561a42272caab09c9064e54781928cab)))) (q (q (ReplayFast.packedGroup 6 0x252c2834ac99296120255bc90302452a8e73c896c8bcf1b9c2f34a9f80061462541c3b10abd021e03580870dbd10864a7842094672aec13e86bb00de2332502c2bd14092896028885a940717942f18067880209c42198562807300e413e405f80be019a4fec07b10ad26ee1cc833d01122bf24dbca3d1177222c45d499d8f92104a225c4710895243e54084a6915b2aec23b804f06a922961308195136d0e6e487839a80cf019c48788a48faf34d41038d510fad22ae55a8579125e0fd2452c06700be0e6a32cc475158503c655c8ab5007603c430e4407866219c467e8b171a6e101c32c824a91430f5c5c644e98dca13a222acac3031211ac22a8448913b11ac22448858ad62c9a401cd43100521160488b24907f29c4130474395ae1d0a415c5d1178920962c484e88fcb00341b5807d0c41079e6838d0915761f940f3426b957a07f4249826a900f2b1437988ac8f0f01ac04388cc8eb70f4c45546578de6180a325cac514b229b231dc37312a9144655f82af03ee20aa192c8311211092e198867119fa2c5c2dc8511100e34b42b583250496195a306c1ff040a1cb2304c19b089102960ac82428057029401585308b072b14200858280572a54015457583fa2af2293c401144914362e781dc87130b1c1c440a782c2029a258c171092100ae01580a50a6111a63fd8a9e836712f40d943c183fa35021b1c88516f5089e272869282331bcc4ad402b8c962af43ad8ab50f5a11dc1e08469009e0b6c28689750846109425883f30bc22d0c08c836302421b0404980910aee154c0158527056a06a4324828116622114113450d8c962af40fe850d12de1dba286c75b156a1eb43258abd078211dc5d98bb7071a19740fe873710960f7c56484910aea2d3a258c38110f22ada234c75b156a0f043258abd03fa1eb405284771506255c40a84b112ea108c212846913d2279c360819b0afe26ec19387c30f960b842868879156d143646e8b8688d311a428644b18eb6255c55a87ad07822a0c0528477176e12c432e8bb3156a1eb43048769064d12c630688e709610f0623b80bf0b9e0f041f9879d06fe0f1427d855300560cec224460d8c962af40fe84770cba20bc3b7450d8aee0ef455e841f0b1a0a0428687fb107e0f7a304cab50f5a0e042348b8510fa21fc5c787090576148c1f482b51546182430687fb101a1e1c31d464b8eb62ad405288a1113a24bc43c894b104a249c418864a913b11dc4528423084a0fcc55b85e10f3a0f7c1e2889d0055229645080a508ee22945ba81dd09f5229623b8bb311421eb40528765064d228623b80bf0b9e0f041f9879d06fe0f1427d85530056227619d844884f32af40fe84c304f209aa39bc013002e1cda44dc3db07be2e3241ecb0f14311d6e1ed8bad0eb610941ef8b8c8c0f297c303475b88ee0f6c27d879d17191cde2128bb08e1702ec1e146e98fbe295c140457591ce2ad449788790aea25940c1894b083d18c63d3866d0c2515de33489d50b310b5e53083bd166a2cc2164c2c905ad13de2bb8b6686ab0b6c2ef432f92e22dba18bc873162e33d467e40b985821ba2052c0a5158a2de44ed40a588ee228453c8a7f16ca2484486891d014a25d4206842501721e741df83df0d820a0c026861f16de149c5d68ab50f5a0d5426084f70b3102e60528419084a108c4ba88a1123a243448a892116ca29fc53c8477017202942128423065d02e655a87ad06aa29ec38586c101362ad43d6835516de013c1f985e1102a0c5c55a875b157a0b6c04880b9024a02243184317914a0c5c53089fc8e1710344ba85990cd211dc2068a7b084a108c4ba8b6f0e6e2ad43d68a830e16288c2868abc8e6f013c1f985e11702205418b8abd05b62d0c08c844901220cec39b46318c62259239bc02b0aa50c5e55a87ad0b8e298441e870d071a280a052c8a115022d9448e8477113626745d98ab50f5a13ec39b80a50f3a212c58784b70941029623b8bb309f6062455a879d014a000418b889d157a129c25b499d88ee13ec3ce83db1719229655e82db168512d658784b491430fcc23b88a1084610942f08ab7078a1e741ef8a7106761122450c8a106fa0dfc5d8483d94c220f2450c3f3136522763d68a610c9620f429184ad16622114519489b88c2113a39bcab508ee0e340c484fa8a1b1c0c24885990e6e19a41f4850c88d311a43318ab50f5a1704541899d0b32227438587028a1b0ef4286828088d32ad43d685c115060e4429182b50c521c0c45288e31142226c23448a5914a22742344aa3956a17043d684ad15c1124638189a3154612425e3c82d04e12676551899d0cd227544d1499d956a170457082810a461c2c1c8889b13392b8655a87ad15c1016613b805904f9160e52c858282ab07e40aa4bc584c207ec0aa4b058f5a2c124f9cac50de627ca5e1c19b08a12b7e04d8261009a10b2052cadf014a14c2582c8690c65079e0f3827c95bf02945628b7913b50ede16d83b6941f024c50742cb85962b7a4facac50dce27d20f1c1e3159d231e4b68b051ced1ba637488c68a632b1443e853085732b3c51482b90491025e04b8242943b1eb42e0846e933728744cd4b9b83362e6c3834baf85b610b20d2c5e303492bde2ee86db0f8e1c1a390c39115ed026e0cf8bae80e701cc04d88cc871305ac18140a5814a0e22271c819162d) (q (ReplayFast.packedGroup 6 0x115c230845f00972ae412983e700ea044c0748a0d147618cc28d82c1156a012c1b9805884a70d64275407f95760a7c55f8b511066158456183e7102a252c52c888b05060404237885b06be1d3401f845f08ce2ae455e852300562ad42a384eb04a628c403f429f957620cc2b08ac316a20f9c40a894b03920d7c22f8ab910662d44074896f053e066c55d429f9116044c4fd829f156a148c0808abb0e1a1fb20e4c8151296296444580510a76072417980c9132115865618561157e252c40a81451066167c4c0874d1575167e55c8abb0d3e21aa2b0c83315861a7c55c845f157606240a2881512961d34224446787ce232c2b085f501da2a1a18ec52313ee2ae211bc88b12de296455f8283129620541f388330e9a2ad42a384eb1462094c4fb8ab900ff2d4441981010a4225bc55f881512962964445811301d22d0c2ae88d3046e24ec49f894108ce168418e80090d8e2b444f389ed10ce1fe403f82808a8f02145be8b7107be0bec13080bb1206151a276c81512961d3401f895b0a6207fc5e889f710c62ae40b9859f08c2197419f82db092613b42c8459f9476252c445807488df2d444198101007e2b0c3ad444591160a0c5618abb159229644b7844515760a0c5a88ac300aa0d62222c5ff0daa154c21280c30fc90d6651d825312de2aec55e82db157e2d4440a894b14b2222c07480eb168615744698703046e0c742cf85a30b4a0d642d987d5127611143d68ab903122c6c4e5850513e21762222c96f157a2aec237866903ea11144f789cd038a189a334c58103122c6c4e5850513e20e2203ac96f168619a202acabf07ce296444588cb0de60b044b785e706c6210c57984b900aa117c55c87ad17ca206c3e6405586e60b0436a80d90f5e10942a9842300aa01d428680388f9b0ce4076426784ce09921afc85b10ce04041af8bc48f5f07fc5f441c9929620544b7883314b2222c0288145028214dc29d8abb0336032416a8ab705e60f345a183f707de040c0e4845708c2117c2298ab9105e27ec15482c1136a12b40be8281000a1fc43d741c994b21d743e687af069e072418947f193e22b820e4c1c905011f3655d84710fe210ec18142f381920eec3e6809311a503be15780ee853f0a7c157869f020217dc179808496a32b0c55d85e5017e1fba333c6670d9e18fa23fc58f08fe237a4b6c96d16a239e25f4c49b0c0529ae042824514d612dc2ff4b5b958a2d6c25142e185c21f8c1cd4bd795721c343084699855a1a625eacac308e210642264bd1958627dc0158ab897632b0c20e84fa92bf1e7428548a186e62282004c9ef12be0022410cabb08e220825d7c03f0771010e0218260974f06243f84b2186120cf23a8c50f0ea22af20dec1bd0e052b260498ac88d470f4c1d0431f863e341c059887319c2337c5908d0883172aec55c818b0d4524ee55a83e512750c6655a803d063100e63d48038896312c455c47d3817a1f4a442c88504952b7e56f8aba871b0e3455c4b7390f22dca203c41917a101d600a807486a30d44203452781d6149a41fc09b107d06de3d481b6896b12d45624b05960a2afa5c5cbb115852dd63d68bd6968f252c5ea444b88962b0a58dcbaf15751f9610587e48c13182456147378e6e2b0a1aac35515750b2e1658abc814f029c55d4a1d943a2afa53dcba7157d27de53d8ac2890f121c562460b968e2b1226ecac509ba127a2f8cac50c162e2c2f84327864e2afa275c4eb158925761bd8b7482ab10440aa48cb92ba2afa2e3c87f0b8d1ad643f86b48f431e84737482593ee2b12289c113023e2b1452c8512803b007400c81e68fff008c00f81e68b5312e451e8085119511b65628a5b08d9159e2b38824889f2b0c27d8b1b089d0fa60ff84b9141a1282158c3e90b5106ce15881b2881f2b0c207858a858b0b1473b8e790b76391c343407f8ffe01fa5f3c96f13ed2a0e1d48a8282df2ad43d6816e97cb206c5b846578cae2b12334c8370e06296433488e317c7088c14047e794c21f9a5f0c2950bd52f7e52c88dc97bb0c1c28b4a7394e61b525edcabf17771c345dd4bd9958a2c3c3b74059896e07f40428399073a025406b80588b870b043d685c286533b8478a83288bb305ac2ec4bd7858220d259bc1bf166d2f564ac80b107912f4e1848398830309d40ec818097a3132c4a147a19ce225843d04bcf8cd220da5e6c09311a900e63d681b700712f2e3738a3d0c152f2655c87ad135e18425e2c03f067d036618088a901b20e7a25dc3070d710ebe08280f885d30bec1cc4081824e02020f7c27d0d7607bc174417d89760ebc0be47d3855e1f4a5e0c45f12592dc625b8373073101d62f08074864f0c9c5b882ec95370f5c54d4b8f82d60c0a421c8431589253605f85cf0a990186030894d0741228e4518abc93e72b14540888b108727cc5c88842971b1b9c51e860e970b13245e04b7d9586065c212830c96f72b0c22b840d0da9277e4ef826096eb01ec10a4b6f92ea0c325a1c94b14b22054445874a966b2b1452d8b7c966312e425b860a964f2b0c2308446964b12e451e84a695fb0ad41dc863701120f9c1cc4841858e0b5416d8abf10822542043c0870486026403786de95c301b420a802704f91f8e47788f715a11b8632a87e3154114fe56286e114b6100a134c5bb1c8d01ae55e827704fa14fc035826895af) (ReplayFast.packedGroup 6 0xe5c24c8495093a0eb447b83b311de01ac13e8a2b133a0a5404a8a3513320a04160852d129a05c430b85d902e6052c431459f817e28820e5ca3b10fa25bc40a83db132e0f141e18959092a290c509874b156e2aec0e580fb0b3d072e55d809b12be1c141868a470df6072c2cd4ab790be026c55d453596ba2dca280c28b0a021bbc0b58abd15760b6c57d8535103609821fdcab9017e2534510411d823a256455b414385be0fec0a14803973a200a4cbc499078521160278844931326244a5899693831a0418e4997902a2624445800d00260dac52c80bf11a6024c0384989801a004c05f83828c9b05ac46644c582622cac26281d0851b090c146864c8f6b0124181464188e22702107c9970cca26c44d141a383461c0a046c7b50c8101de03b808d06ea083c4c44bf587660e5a5f9cac506d61dda5f8c30906b52fbe561847113ed00f601e803b0c2119ce52586728d9f1b3c5624bed8c022d9419a40af957e02bc3f749fd956a02ec4fe48df91be216a5f5c97506191e4e5628abf0b821e4a26dcabd0db61f1c26d4be98fba2aea458c8b116252f9644a8ac497c302fc2e7829c97ab004c006836d06212b5625b84190951196e5898ad5155e196a5cbcaa1003b007452b893089770f9425d4b8f971e2c3a596c3e505d100b601682608ec72b0c187876292d72b14449884285ef2cb417b47e38186240c310461994b22e3228bc07d0a2d16962d286188c731f043f144bd958606245ea43d5897a0afc1ea863883ab2aec0eb8b9703a924b63b0892c8c5f2afc2e7896a849b0af412645598c5e15625e7c95d0aa52f160608b4093eb298c52c84dc8f37320c6408131025e0caa3a7c46108be2ae43dd879a84f71d3c13d8abc92272aec02789128f972b1443e89f484cb10ec13246cf88321b3a303c9ef0f9629fc3034ba1958606244288079088d2e3e1f2881a806b04a401a80f8888b111455f4b6d94ba2e823e9c2d50fa50a9e0c282a6946f049c51b4b698076117c1ed80d496a31c8c2244b218fae2c6258ec88f096e128a54bca9715852a4e4098a9295f32f843d04af39572148c2c0475b8eb639ba47fc81511fd1afe1bd86be95db07640ab8b1c8d1b0f5c385468b8d161a345578e14878335941e08d4e95c32b0c23b84fa8b730cc42dc48bf94c60aea0b4cabb02d222fa565ccfd162d2ace1ed870a95631d044844aab963208146b6444f93e2113a325c96f0c9515f62f185e5064a0d7a0f6c1c503da1412267cab50afa133a339c9710ce520164a5880f11a51fd640287f515252a3e6a78d64950f2cac498446794ae119a4dfc43f082926964d28ac28d8f33d455d8ab919c21b1a263c4c715a228c451749a588ee27da4d0c97513e210dc4e5499b92ea05ac21d89c493031c0c4e3496782f216024a0c8a904f924fe445888f0eed24ee7378e7107522acc3f148fb92ce2af246fc16d10c9220e4b7880a90cf165c4a78228906f253c3f3482f8fea0a02411c9f108ee20764b9894b102a164c3848aa515950bce5c8834e8387275409d812d14b225bc41c834f03862b0c17988368b2722342c946cf958a132c26e4465897a1192169c2d31589197e33b865e83c307843678ab888f739bc1d48e70828711ec0a1481b810a12dc174480d958a1bf4325480980a227c418147f993e20c0a3eac9a516d22682360c4770d811f3e2a989750c951f3638189c48f6f02245b847af971e265a215c27508551d6e3f18e708d8f1f74125444d93e21132003c00704a519a609887df1562079a0f4c1e9159d0106020834285f30d141f382f886832ebc54742f9868200fc17c86368baf15b42eb45f5937e2b0a2eccabb08ee2edc5d98ab883cb205452f89ef1395077e0ef81e50e31113e22787cf09f514360cd850d157d16ce3368bd683632ae422f81d9036116965b686168483216c12088628b472aec0cf80491635168658784230575167e36a86f513d612c22b0c5d10b15151e4f5899a8a43203447588dc89db163c47388de88df2aec0ea8aed03ad10862cb8a610841119e3ef8aab03cd1116102881c86bf09c44078a9286b32b0c21286d4863b17ac00187a085e711844f8844c853f0ef4404887915ad022e03b808b0c41094e2358475159d08de21283de83930c141d6839682030dcc59240ef8a4214dc08040e980562edc55c405594b2234a025c88b12962d44419804b124e2a0455f8abb01920152025c90d009501fe3ff884c80eb2f3c1404059956a15cc3db405595021fbc561404b92de2d44419856115860f9c02c89f11576012c0e4898102022ae401f8523156a02f455a808501dd012e02c8abb13e22d444198561158603ac07483e702262afc03a804b0a762be401f8467157a0c7411b8abd007e20cc56184ed051e27dc55c8521105e1c0c2308b2111f5012e02c8075157e2aec4f88b511066158456183e700960144080803f08ce2af418e8ab50162208c09384ed046d012e02c80751116296455f8abb0bce27c42b08ac316a2252c1418055157a01fc0a0853704a6118422f804a84a715840a08537088901fe4458283129620545a888330ac22b0c02a8abd05b6296455f83e702020c7455a80b1156e049c276823680eb1584441846f00a2050429b853b088901662b0829f157601fc02885370a760a0c4a58b51158601544458abd02822afc52c85e7088a))) (q (ReplayFast.packedGroup 6 0x27c442989ed0712294c4e242e59586106417249cd9c3e38245ab499d807e187a4b9c9750de9236e0a583b88def2b144b786f689670c1c25983a0919f25cc27f469982d61c920c2c185058e032434c4887819235b203fc653154237d4342807f06951f9e55e82db177907362e587ad0a461812075c0eb022607323d9c96f11b51e9643e8a2e8e4b1064580470b86e60f4c4c846a3957a350c2878a548d07143c5dc45e79a9616d6287835c8a7b34b457f411b8226046c19e83090e12233a28ec085110d0ede1db8abc877f0efc74144f58262079a263c5e71a5a1f5a246cac5161e182a219ca810a3908762dc8b0915423824342879b0695053e00786bd029d070e4ab87e6823f37fc2da4075969e2aec0008113023e10cc37c874107a61c2c55d811f022610cc37c874100ea2af40e183d31062046c0338b71010a2ad4435806b150226745ca898b146228d410e81130236047c0338075157a10cc408897b15761be452d874107a621ac5ca898b0d7e12344f8885f0aa6266c024830305aa2aea246c8311022273433c8b20843b1e9424689ed0a160872246c53d1256131a0e1c1ff0de61eca03ac6f907a6047c08984330e822aec00080750d7e026a03ac1c303fe252c5a186f906e62044418811f022610cc3418741157625ec27a8a59100a1c9450681ff023e044c219855d12962d0c1b989f110be13f44fb8a97091a124c55c86a3141201d41d68aee9413128c39e8a59141d13d646f8703069e2c7456a41c394b22014049811f022610cc2ae86f906e620441e987410236019c55d897b00022bac52c88111062047c08984331576282454084f5157e2dec3c687690336070c4f88b2095d722ec4c5840703fa1afc1cf834f138a026c1d883a9156e1d740b587350926116c2298aea89eb2afc0cd84f500021094066470b8d7e026a361c3db0e15027601586c31571025e04e8096811f2af404788a28343068455d4ba188be11425cecac50886210a5cdc0b7113d2e365ac8b0888cf119c5844b7396aa25345578e1096bb18b43e1808c831f063c15682a8943f19b452489e9143d191e32383890c892d6e08b811b0dfe2c12533c97514cd0cc61988acd19ea16e25a8c95907892cd655f80c905aa0a72595c4b9147a128a0deca63163a06f446a41a383462c72590c94b034d2c7653184cb13950a9e62a82a695ff2ccc1ae88e515b7143c4c44ad39576013c16a806c95630f5c35c42a7957e16e466f82ad054d2a3e221882494d72c5c40c810a94572c2440c8652944312fc50d48db947621f446d450995861b54284878d08c216cc55f4a03958611c45be491395760b54489477f8a420a02317c62f157d1686561896f158a16844af8aba8b4316843bf896f158a25d42ca8abd09960aea3bfc96f12ea1c243bf828305762f6421e86c48eff2b0c4b78ac512be2aea0e6c8690f5a0732196c77f0f120cb24fec36b137118c63188ab891eb231410342b3856623d447882809373132c0fe8ad48b4325bc56285a1169d18be386862e8b4316844b78ac5137223fc44784b716b516864fe8709050626e4561896f158a25d447f888f161e1b1421e85a093fb26e44cbc88d11fd26266a08b088acb2b0c22f8564886f2c9c21b8a968a3b2afc2ee851c92b7352c5d249459bea2d544a6884d1c221ffc13f8dfd16162512085c10b159a33d45ac494f8c9e2c2c5f48cde833319d40cc47af92e61eba263c96f098d064e3dc8192929b38b456947bf9c5a2b6a15bce2d056d1a2e3df868a91ef1efc70b43f987f21a2a199cd63066523966b18afe863f0c7c69c400b863e002a059c0b31a7123160598d3a905302cc005465190521942329c8290ca5193e4148d3686630cc43274671866219c2085c10b0c9d1fd63fa8270910b06845cd43fb87f62b0a43fcaa5169d005600a89fc90f72c74562435f954a0d7a2d0c5a115890d461a88884871b0e3455a42a7854e2afa42bcbe71589201644488048c97192c562442b88562af237bcbcb158902060408ab4853f04fc14f4551971a2b12293c6f70a4d14d643f85508187030c29a45598ab22ad232fc9730cbd164e4a78592865f21ec1974845929e24f44934803870224f45cc47e592de2cd22d9cab90f4e16ca29fc96f0a7d12ee0aa84ba833319f4590830a806300c40cc8a708f73042c33844bb86da12ea382cabd1a86143c54745e7957a35042de8a8e8b4b169455c459f902a2f7a2b5c56b100514d61ba8b408a0327c42388434893b0fcc42243fb88be2d42035c0bf00d62ad42e7837306210c9600987e480d72b0c0358457158601ac20686d51575072e1ed83c4834f237c0d341198df60f82035c06b150202fc51040f582ce052c2c086f5157501ae561806b08c203d424d872681eb25bc52c80bf01ea256c37e85350f021d9c08c8abd14b201ac5618989017e072c561846102322af45d08aba8397072c55c40f586e603d455c831106e60f5c05f85cf1116179c04284b716e20af442b839d01ae231207ac37307ae2b0c4c48a59017e0214188888b11fe024c5b88501156101ae4b78ac31312296405f806b10fa239408c895b14762af40ff86fd0ece1e0429a81cb15720af45f887b914d501ae4b788151586262452c83fb010a167c2f185e511162d0c4a5855d11fe179c1eb8093096e03d42808909064a280c3fa87411192) (q (ReplayFast.packedGroup 6 0x1ea43188611007e187c0a3816b0dbe028c369825512ea1dda12ac211102a252c0b28a2f139624644e884d110ca0a6425b892d170a128a128ca63165507d640a894b145e298c24441ed92ea051c39289c9016a187c2b984df175d059653189b11656268a0a3ca4714c6129209ac5b90a3a3152091c7030ebd022e02882c7004e07fc36d86e7157a2b0c0458165085a067c562841905a5022e56180270dce2b1436d8abd03fe0b1c0288815059a0dcc1e980a90246062422f85db0eba04d4141814710ca161437a83590846154c2f0808b0b22250209ac6e7158a117c0c4875d12e60f4c1b980a90db61b9437181ff1512016c5a741239586009c3738ac506e61b6c55e87730ee207fc16387a900a22ae44ff866d02461b9c56286e50dc621fa091c2510506050429d8af3105a229c0fa80a713d2093c1ac86d5169e25d421185530bc22574048808b0246188404485fb077224ac09a86430c0a09f40f68a3884a31dd455c86e7158a19b41e983730db62af426c87730ee21b943718a89169e1c2455c80a9102a1ea449e8a930e82249c499892b04a2095c12a8a2e84a3189c4d78bc90b02093c4c3899503ea181456881ed04a2157202dc815154a24f446f88650e8228bc3d18a6313ea1644147805a8c4f2ae44f5863103ea1d4c5048441125624cc55c866d0b9e0b1c3d488a70c6217b40fa8753068117ce0b58a68859b2b0c01386e7158a1b6c55e82c700a211dc2ef837307a617cc22f82cd08462e022f9c6e7158a0f4c1b986e50dc62ae433685f31701181612a8ae68bef00fc45345f395720004211865d141d179e6a585b4893b178424e82608563399c70882b08b4f1d242c786448ac7391c5aa4543802e2d322a0cb130f7d105e3338ab88807189c2a0854284a3094415943658a322a62174c7d509722f4a170c84710b2273216cc6cd0bd50ac65898e7b05b10a7e1e98b80844b39bc1d88e7083e71f7c0e841f19bfa18120f4c53b0e4104e66838d0903e204e20e7ce6f1ce22be41d883a903d101de58585e6804f2b0c03b819f032e073c5a78027158601dc48e850c839f2b145a681bb9502143204ccb0b1665017e1d681e6804f2d3c5618077033e065c1b583d301522a540dd881503122ae433687a9034227fc58f85cf0a1a29fc53c8a81056225d421184410aa60a1c0f98a4b06ca25d440a82e9097224341e9836b102a0b1c02886bd13f2298c47f899b0126185439881cf04de026402f85e112ba009c48889ba83e719b414f80a9102a1ea411280a9080619b42bc84b70e32129403e81f305c21332201c4b7094a01f435f839b099a0c24335851885632ae4336865d105a07bc59282b1157a1d2c2e481a30e061c244e2436593aa26144c58235105a158c4d888cf04e10ba655e8a610346271214fc9cf0be5089655e87c114c2068c23f87cc83df2ae4336882d150222fc38484b70b92243c55e41bb958601dc0c487a9034227fc5a78ac3033e065c1ef818915721064336850d150206ec55e82250f5215e452581ee844b0f4c24684b70ede089417441ef853e2d9a0ddc9fd1585068e394872b11a501de0d18077169d068e5628a3d12de29642a88403112a0f4c3cc418582021d7c38185a70346250a03bc2e515860b1c3d485cf037627dc4d286f512e627c44a5881503de247448d89071112223446f8865030a24f45a4841708be0f4c2c280510bb60d945e088a9007e00ec019827d0352154c3928077166e29ea20bc1cd157907be17281bb134a20544a589f713e22b0c4b986f50b9e294c55e8373037a28bc5318a590911073633d8a14830b05140c28a7a837b05340a588df1216061c5e7855880b71a6402d41bb957219b42e782e515860b1c028894b102a06f448e888f1116241c444888d0bee1c3420b89f110a625d421f81bb07a62ae433687a915ca26a45958a63163a291c381898502d60a3c3188bc903ae029c18081ee83772af4530872f0dba260446a893d0ae606ec0e6485391122ae444685cf127e146a20bc88915722234386866d152e214a0dec2e5129620540de8a8100a21ea41638a950ef627fc0308a53157a105c4ba8373145e298c2444a0f95721c345e349a98cda2e1c24489cb0346169c381441786e612dc2534061902a2ae43368ac313e2217c20b875d00da2a5c4ba87d9114e00fc1e98373071216643af87d509720c240308342871326a411a41bd85ca20544a58ab90cda173c56187a9136e283c4ba8423084a295440a894b0b9e01444f8884f07122a5c49389e5037a2af41b98ad514c6122256acb230a0929565298abd14aa242c41883730bee28bc531848894ab26dc4a585cf124e0f9c1b98a551701283e4db885f14a62af41b98a0e8bef1ea40a6814b0bee16aa52ac37314a62af440a894b11be28bc53184888d9b1b343ad4a53902a298439788fe945f1d2c59d4a0f896e129a4adcd3512b5214e3d7882d127906f649589330f821f243a988528347068c0de4a0d95f6236e0a688da917f268c4ea88bf046927960b3814b0c2d26fe23b8bd08c0b23dc5b945f78ada1812225cac313ca112a2d5c16715721c342d545f393ce268a1a0c97515721ea4308863113461f542f985f7148a0c241a0852b137d28265618b250ebe1b524e3c07d0135214e42989c690ab2b0c42c885508ee2dbc4e3472f8e5e1ca4523485380a2) (ReplayFast.packedGroup 6 0x2b1454a800b0dea108c4fb89f1134a173c40a894b037a01041e98373000e20544a58ac512e6117c1e98abd0d3a19b4359870d127a2a9408d80330682085a003c815129627dc4f88ac308be2b144d281450b9e062c49e8271154a085c3528741023621941b387a300660c6c1b486bd000e29e44998844808320540df8187028d002e1698ac5157219b402c869d06e62b0c0d08145157a173c04587a900a2252c40a893d0566002c14386e50ada1db43be8567096e024c38184a705b625d421284230aa6178441f86fb0ba613c401f8baf07de04dc2fd890d0c6a08442518ac1170a1d72005c7a90b9e2b0c1698ac500b22ae434e88150cda252c159814506e62af4030805900a61e3c6b6890d14f201442e782d3158a2af456181a11572252c3d4869d102a2a5433682b3028a09c438486f9016a382449e8741154a1fd41af83d306e63bac67a8df5089e11e40208af9001600041e98ac506e60224266848511de0e82044c48709161af446486fb011217ec01f8a7080c3085c531848880a7022c2e782d3158a2af402c8ac303422ae44a587a90d3a205433682b3028a09c405a893d0e822a941e98373124e24cc02985cf129601640a28ab90d3a24f4552892705a62b1454a87a91586205433682b306e6068455e808b00a201842e7894b00b2051455c869d127a2a94493892b1266014404582d3158a2af456181a10f52205454a866d056609c438486f9016a38243a087f507a60dcc7758cf51bea27c423c809f0f0a35b40208af90015018603081ff13d624cc384835f04e224f440a894b0cda2b0c10b829914be059421f872509ae145426f836f0ea5018634e893d04e21d0437c8709102a252c33681a1158a173c3d48185087e027a029c73908920d14432836900a607fc003821680a71a74384881512962b141b985cf0f5218d4108821704a226a2003cac514c6297c52884a30ec212ac25780068017391c4238e1f1a86002c3ab867f08fa1a3c27289ef19be21cc67e8ab91d863c5c5628e5b03da1a4c58b8061118a081c6a58b1906ba0b846fe82b08083014c020409f87a62b141b986350422032420b83cd013e1c0456283a10946036c5c240b580020f4c1b987371701018609a8b0a80b30b4c045805100b20a0c0a0853b0a6e1ea42e78ac5157a0dcc56188a70daa0d644ba84230aa61af42f0895d012220542788621011217ec1dc890d0c860c9c381860913e21c9458e82cc80b726fc561405985a62b1402c87a90b9e022c02d833515121be41e98373123a1d0437286e3102a2b0c48a890d14f2248453f80f500c2117c4d289f70e7e1e8c3ae8865137621d41b488df042e21c425584af04a629445bf406181ea0b4c56280590f52173c045805b066a2a241b9891d0e82000437186e50e120d7c0ff88151586245455e805113fe02d421280dd152a1ea403082da81bb085c53184a3095612bc2f08ac5152a2ae433683d306e620545618abd0f520f3408089eb152e261c4d783450cb211ac26b863f01ba0f640b582dd03d6075a080cab90cda2af45628611133a0d0207ac2d3158a01643d485cf0116016c19a8a890df20f4c48e874100022b0c35f809a80b70164561819b05a62b1455e8815152a245448e87a906e6016c4ba8a67164e040407a81ee80b70b4c562837300b224540648ac30b9e247455e8211059e28440cd8789102a2a54490808b0f520144385822b00b61ebc4f888df03e9016e1e98abd04222b0c028827100b60f4c56180a308be06b408d40a386e62b0c3d48051014627fc030422b9586066c10882cf102a0144143856d0efa175c2b380930a06039c46d8703141214cc56040598f52022c2e7879f0dca0b4c56286e3064e2b0c38480c9127a2a944a5892707ce066c5448abd059e2b94028870b00b60b4c56285cf157a1ea4572808b0f3e1b8c3728a89064e0b3c49e8aa51296249c1f38ac303360dcc06487411422136402c845f035a0cf202cc66d0dca1c243718aa50fea24ac499893d12962a244088abd158a173c3d4805113fe02d402c89ef04ad016610b8a5f14a201642a9822b04a9016e55c845f0bb61d7402d45338aa61d742fb861e882b213c4188b371429088e0a28a61102a252c34e8855154a24f40d3822313e22fac1af408d8f521b6c2e7879f14f229fc5f680c914c220544a58ad7106e234c0d3852111e2024c4f889ed15a20b5428184150e8a14cc369808c89a32bec5e74417859e032415443dd8e7a17cc1374341884a108c35e836b02ca08aa169c6e7150226da166c16b076d0ace0d08ab902da059c0a589e50e9e2c9c360873910ca2a94143856d141a154a14cc29912de12dc2534299945e298c52c8488849f205453088d30e961cd456341ed8fbe07b44b44217927a1c2451740599572187c35b803f14ea18441278ad1042e1b2c02c828084af20543d489f10eba11e454b88a70fb217b41c482db068109560b586e30db607fc40a894b127a28bc53183b68457291c531848883db0a041c48a51148a1d6415940b5896e1282051c7a90b9e1e7c53c8a7f150227fc064881500a2028c4f38b2712ea07b40b586df03ea241448c80b50cee105c0a0893c816b252c40a886512ea1ea42e7879f14f229fc33680c916821f3c05a861f007e29d40d486d30502167411583dc814729e453f8a810cda084406482a9102a))))) (q (q (q (ReplayFast.packedGroup 6 0x126c51e896f14b62b643af844c81c32af403d8015014e1f1c56181ff156a142c0cb819f0e0e02fc1f040d589c60cc2053c07b002a07fc29c853b014e2ae455e87c70bba1bbc07a40ab9472079a053c07b0a72136c3818ac3157a2bdc22f81c480f701ec0fe801481232b0c57d809080f72d3c03d8ab5002a2b0c57d808d84120dac5c7407b957a069443c894b011a1e9c56180ab156a005455e80a715862bec0d2841900f62c3c00081bf0a1102ae37786f904e21c340a08537114e06f44ba86d480f7059c0a5807a814f2b0c57d8ac3041602462a986f4811b005410f8ab515862ae40c4845f07b602c407840538b1215a42744015956a014400a8a4b00a62b0c54a86fb01222ae4336808d0a761ad438480a708c21b541ac823708461b0a053c8150d6a2d4c29d85390ce615dc2488a8903d21c341de858d041e2352046cab5002a014c0288ac30df602440538abd157219b43d38a95149602c45cc82db0232257c11b879d102a058c59389e50ce602340df8a6317ae09b437285710729029e55c866d0f4e2b0c02886fb07b602c45cc8b5106fe0df41c0895f046e1e7440a8a61156e2c9c2838a4713ca2ce2048cac30dea2ea41ad405380a614e402981670296005455a80a7156a01445618afb031202440298537002a1be4561845f097a05b40d282710dba20544a5841500ee27da048cabd05b6176c06a80ab012213c45b483a681ab2b0c2a986f4814f2ae43d3866d13ca16045618461028a1a7457d86f904e20a1c2a986d480f72ae43d385810afe0b92029c01515861be4053853b1512014c4ba841910f207a457a866507260a0433b8b49119e27c44fb8ab880a7005437c80a70a762a245a9807b157a21e437a8ab90f4e1ad40f487090e1a198407b83bd09de014c30a818a814f01ec55e80150df22b0c55a805115f60b6c0f58ab90f4e19b40f68423084a154c4948287012213c438681bf0c7e229c05383a707b60f7c07080d483db07ac55c866d0f4e2b0c0f681a1163e06fc32e861081c3038410a41ed80f607ac55c866d0f4e005440a8abd05b61be418689f103da1c340df8b270c2107b655e8a4b0dca15c402385e30a6a0e54049870307b907ae55a807b157a0b6c5618afb00a2062437a8423084a154c494809109e2176c5b483a680f70054511807b1586005437c81eb15721e9c43c81a512961c340de81bf12ea229c36a41eb802a2b0c22f818910f2298440a894b09da1c0c01941bd902a2984276870315b21414423867905ad034e38d871880f72b0c1728189157219b43d381a1083211c457b81bf0cba184200acb4f00f62ad400a8ac309a2034c56184d10de9034e55c87a70cda27942308726802b2b0c55e807b02ce052c55a801515721e9c33686ef13ca1604230814503422bec22385530d2229844a58815127a240a03dcb4f002a2b0c55a82d3102a01ec36781bd158601ec55a80d309a106f657d82db12ba13444fa81bd06f20ddc1b5809b11fe058c4048a470e6a02320decab51586134425b84a6811b2b0c55c866d0f4e1b5423081bf114e16940a2844f0d3a023418d8403148d034e1698ac30d9e20544a589f501a60dec1bc8377013606f418640d385a612dc253407b902a2b0c55a83e5157a1b6c5308afb03d610942a9836b00f61a4404980d31532146425b839c83d72ad400a8ab9157a1bbc0f58ac315f607b455e8a610db620544a582d3158607bc1bd837906ee0dac04d88ff05e22df42ca89f1154a069c39780a283df12dc25041ed95862ae433687a708ee176432e81bf0c2107ae55e86db0bba14ec3e380f4802b2ad45618afb08be1b54211842501760dac00a87fc838b2af440a8a61006700cc36a40f5927a165c530842110ce03d43a38742837f0504297831882cb11c420c81648207130c2544015956a02c41eb84250aa6005408182ee837b27c44118a2e835b29842ca899681eb24f407a418b859e2fb20c2c0bf169505960c48ba0828f102c3ce847108ae114209bcab919be1f7c5c64135800e04d42708ac2826b04d42e78b4e826b001c045811b9586040638382e481eb161c13840dd8cb6393a05accfd14d502262f58e5b118a0f043448aab0d1e2a342728b550d26399c4c1808881472af4530873a813f1e2c289870c811b07144e140899da217ac2798b0c80ef27c423b886480c3061c2a940599a8601dc55e4053883e13342cd40418c9e2064585400b881a17d2003c00b000e2b1452c896f07a61e641bb855080672684224400b969e001e00385c9000e0b4c562800b134a1bd44ba8ac30312117c3ae86db01161ea42e7894b102a298450a8add0cf621fc0d3891d127a05143cf400b800e17240058ab90cda001c55c82d3158a1bbc56185cf0f52252c40a8033056627fa019c0070db6022c530873b045a1c0c140808b000e1b6c3d48ac3110a21543778aa50b9e0144111879f123a0232005c0070b920b4c003800b15722b1404586db0dde2b0c33687a9110a2a940198167029616ac3a7800110221ce41ac85e10462237a019c00715721bbc4a58033028a1c2449e824e8067001c169800b158a022c36d8ab9152a252c3d48ac3110a173c3cf8bed123a0b3c051400b958a022c36d8ac30f5222141e9837308ee1cdc18684231701001e1698ac51586002c37a8007050e061c2a9400780b205141698abd1586) (q (ReplayFast.packedGroup 6 0x194a20fc183083d10fe54083f309cd092e6368c55156a2cbc1d2824a836b0b043d681b487570f4c1d5443381920fcc27343cf879e0f321a5c3f30bc2139a168c0c90e15023e6968685027e03d42db829102620d2a010cabd05a207dc00f802111f62c5404741339a5a31542dc8b0902662ad20a2ce0916322a340538b5506ba05144264421974a2b6c1994185830a393a20ac6b10f49102e3bc8abe874b069454341338dc204cc1d2440392de28ba1fcc96f100d0f7e351868487bb07442fe43d982ee0ee21eacdf506950f062a281ae877b0744329414b82962be21d5c3750a2d0ea60a289c0874b34b45508a870ad50ca67718ec51da606bc1944265887209921d0c267068d08ae52e822a868321e41a043899586114c44e434194c20d020f1c1e306610dbe5658bb886d32c2427a8a2a86cf287c568435b8ffe16da1acce6f150639c21abc19b05c90d162358bc28687083c0f64341902a252c276420f82e6083a19fc5c9178d0cf61d283ab159d052e0a58686865b1cc439988d2838720540e143278a322f320f1c8191595073e0e7800303c500f6085881900790c6e4ab87db091d0c662e8858a861f099c1a342d99d8a0b6217ecdf507f1078e7378e710f420ec41d481e285df203c3f442e78b6239e417342e99cee0d5a170ccfd15990b7643786a6835f06bc35342d9835e3b5a16bce691cf90b367338694856719d433f42b1905219f214dc6750cf90a6678a866e84f73c5414d42679e2a134a12bcf170cdd095678b84d284a32a0456241d788de075a111c5990445027e3c0809e849f2a4c138423993560e2211bc83d158908ce5478ac4842b004c5cd420788ae151a0f5ca85157d07a65ad8abe837b222c43d41a392be2b0a0c9c5cb03d105962198abe81d703ac55a414797da2afa09ac2671579046e4138ac2822f024432840ed83422faa074c45d07a9027608b852681230cc43274089808a047203dc8690379011e3ff831c802b0054561403d83262c5a013c5eb0d960b6200ac027002a1b9c5628207169d005601e8afb002a25741b98553169e0b4c25b84a6807b2b14078864b112a2e62013c027158a29744f98b9906ee25bc2a8402786e600545a784d105a612dc253401580f6005455e8027007a027407484251135005655e802700f6005401ecac514ba1f2a00ac07b157a00f40c48015102a29841ed816512e600ec22f80ed067e1d7443c894b03da21dc517403d957a2ae4013807b0f662bec02383db157219b43d38a4b0b4211c420c87150cba00f40b8808909620bf40a384b4808f03b434d804680f72af403d83d7153a22844f9407b87ae009c55e807b06e62d1c00a811b031220545cc816508be1d7450a885b0cf6024208dcabd15721bbc1eb802700f60dcc5a3881514c22e6409a811b123e24243a0851c82372af436d8027061e01ec00a837317322bec55c83d7168e20543a684fb0aa60a1c34d811a826b246c1158aa48237009c55e807b0dde0f5c1b986db11e608cc40187410a3903b640a86db13b600540588a6107b62bec5cc8b5111020dfc1be82370f3a2adc50a885d0cf22c9c3c1856502f205cc55c866d0b49009e01380ed004e2d3a076cac501e222545cc40e192ea13ea044c13d09ed009e4908a79123a29fc5408abd13e624544928027175a1cdc44d402793e62054013816513ee03843a6402794c227cc0588afb11fe024c013823700e2154a013ca6113e623fc2ca88150e96157457d8ab90dde19b43d383db0db61b5423080ed0daa118455c866d0f4e2dec1ed86db0b4211c408d87150f82009c0b884050e060222076c0e1080a090442d874d0472217c2278b7d110a00f43e081a3042a07ac0764015826a0052119c9011775087e2ee87c70e5903b604280ed043e28620ebc8cd03ae27c4512422b8b2a234a111c2e91345085e0968af880ff1f7c03f40898cda197401e89a30faa291452483090ec20d0a013c02701110246552828701210856302881e842314944b34207957a0b6c57d82d3158a13444ae820701360de425b84a6840f2af440a894b05a62b14103837706f20dac35e81630c4a27d44698093046609ba107c1790c2d081e56284b7094d050e264814283eb0c1c49c41ef81260cb20f6c85d170621820f5c5cf0e122a940f4c69f1269038600380e0829f10940a740d39bea1f82023c66d0db624043d38a4b0df21bbc4848bdb0e5a15c40698046838b119c55040d58e6a2712020c67119fa03542fe80410bcd06fe3cd83f0837b09c4386893481571f7c52b80aa834b320c3248c8083171e6c32a41859bfe3844458414b825a1a120a2cd5904f6355a09fc023004216da096c12b025a21b208cc13d027e21b207ac019003616da070cab5002a2b1407a889501c22e6207ac01501e32b144b7861881c32b14373864a814f37d40f840a38fca2b1203dcac514b61bda00ac01503fa01ea044c01503fa01ee03d8ac3002a07fc55a8abd0f8e029c04484770e6e03d427d849708462aca044c0a700f62af43e38ac3002a07fc55a8089032e067c38380bf07c1022603d80e109b62af462b867119ea33f406a801516a614e470480a70f8e2b0c0ff8ab50b2e205453080a30112288c55e408987ae03c446a85191e2e0dcc72384db10da2af42de8e831052350433f8eeb09663b0c6fa808881eb1c1c0c240f18e06) (ReplayFast.packedGroup 6 0x14dc55f80151575162655382570b1116364c1830f8f8a1a844de8299154e0c3c1a34589866e09541a34587960e16fc5814577911615da2c2c9591296072a2c1c9470a4115de44a87aa892f125c56245378a6e2aea251c7c5094613a20d7ca8d0fc206ba15bc5250e9d06be72d854109d20adc0d745718a8a0cda2b6c7bb174506be4de8983035d14de561819b002a1fb2260c983098113de025840087db0fb427b44e389c62b121b7ccdf10e62ae43e284e91cde39c44b087e111f202ac1b744e3947a138a258cac5009628f44c984e30dd6019a214c3ff06210da65618075009610a41b443b7957214943ca43939296205450a8b6311bd083e55a87bb129620542928171041e185c34e886302ea12c45524387876e154a0b9c94b102a2ad446f81730ada2a921a1c9e506850bd617d843d05e9002e0058ac2863315140d7407f809621f4520885700fe138a13dc3191585081e3368a4b15861fec1c982070da906be55381af04f500b6016883e8273315455a835d0a6e1a0409c41c59c122e241c3413f9606046609f811901ea07122b7cb0301ea2a822b5c2b5157101066368cf518aa337c2dc8ab900822aea2b4c2fb074513c62728e630f8a260c4bf8b9305bb0b6416e43a1956a24bc278427b866e09ec1d042dd8a8a0b72260c9bd118e13020a2cb1902890c3e19b826685bb0b7418744c196221aac14c834704ce0ca62a28336861f0a6419b830e85272c447618545065104ce55e813305262a820d8cac3157206245db8b61036100761ae801d0a7911a655a85cf15861bcc54080750a350ad6561845f03121d720a6c6f90dde053455a87ad0b9e24bc03d8271028203ac0d488bd08d2121c140414d956a1eb42e7892f0a4a130415a814d00f50e3655a87ad0a4a0e34260870c8acf25d44b787768aa3066c5944549937a09fe5538336828b029c13f814488a72ad42928548868b2b0c22983448a9318ac1dc453d813214de2da898911c903d609f80f505210f6672d83d889d31f1416b85bb0a790f6629b82d71cc60b1214ec5cf0ada2234274417391b621740b983d884331d2c5f140c1957e0864060829c8a8f315467a81e3156a045c334809889e31734278413799ea315466f85b9026e2aea2a1ce0918aa19c419888c505fa1a3c58c879b01210e1e704838709db37d43f0405f89ca089c0f88e6f1ce2258402f80588083350c55e8c5503c62ad402c84ed0081062e62a85b91c12078c574835d0fc231540c2818b160506fe62a8185037e2c0a0c2ce09030914fe3aa89dd0c4503766fa80dc8a7b391c58143238342066c19142b79cb60ada232caa7066e09521f6c8eb12d10c861a8856b1bfe0c8212cc25904be0fb21f1c3e3057e1192191cabf15020c8a10ac00d0429078e33881e3157502d655d87b9016909ee771827a866f3b8c19b453b9bfe23da12bceeb04ad0a667758298859b2e7c16642b7856e0b32272c4e5059914e65cf8692870f0adc349409181220e1a29bcb131ca114d616082af0c651466552851888a3114456244e1844a24ea0cac195157d00f601e84e088bb1174562421f843e2afa299ca2b157514be0088542829f005c0a7403d807a253a08bc03d19ea17f44a781171575149e1a982fc8a472c640cc82fc822f2ccc40c81168a331fd413882810b1e201228bc16b0ff114561bd8bc489e313c455a4139898a17f2099cd4119be3154099813909090e461c888690add144e5628a31149e17fa03dcaa500f50ef662a8cdf0b72350c69683bc867b0cf41cb40219c120082114c189019229ba002c00511462964049822887db0fb449589268a132b0c22f87230235102656184090b15140e562889112ee13aa03fca170dda1bac51387f706bd008603f83d48033006401044f792d223b437444f590621aba18ac2fb062913ce44a888b062113c6291876a807b00f455d443594c2121a1b4c04b086904de09b800506d113be356814b9cb6052a13fc27f06b913b63ff87df0989138e562896f13b1138629e87dd0691136e2d1826089672b14259860289b3263c01943f987f22b120c0c0c909cd05860b0818089af2b1452c896f147621f427544d393e21932268c4710696130e0cb8bb0896b2aec16d80c3115a2b7a259cb910bf10c561b88314896315b41dc43958f7619b41ca44af958a28f429f448b8fba2ae2134c97f04d2122a255c81d1639065616a81950539128e09685ea892f12ac26184a2820712ac08144918846129a245c6ad12d90b5e59f82d68303055c0c0414b9726052c2a4448793aa2ab21d2c849074912166968cdf1a82194c55e8ab9172e1bc222ccabf019611621decaa1077a001409b447992b20fcc0d3446f957e032c3f74467915e18f2177c95711220bba1d5c3070755117637f88930c050ef66968abd1a86143c22e413198aa04c20f9cb6d157904c61a481311a5a315466f83311a6a2ae457f81f3027a02aa09bccdf18aa2ad409b83bc83e734b462a8cdf066234d455c8ab5069207cc57f445d86d22a821e7c3ef079d11462398582889b266c181424b98aa16e469683311a6a352c125444798aa19c467a81e2869334b466f83311a6a2ae408b834906ba21246968aff06ba0e963a880aa842f03d410b43238de60c8a125cb0904950cce6968c6d021634d46a08d4b157a315433880b30fae2ad45d28333074a))) (q (ReplayFast.packedGroup 6 0x2b0c41a823b029e08143d8819b00a5024655e85c9012201d4025836904e227c4145808a81232af45618205102a024411d80c50846109423740c594c22b0c1ab84b7040a066c18684a113e20dec1bc8a47032a23f406540919586066c152408b861a108c237405f9586014e22c80c508462fca003c1eb15862aec003840d14e5001e0208abb1572014c020820501922b0c55d819b15720b54154823d05a619b402f8ab500822b0c55c804306ae001c336819b0f762054292820f13d61d740f6817302f21a742c0405f8e06017a029c053156a2b0c1ab80070f76252c06a808b10f222ac473841e811712dc029812b027608140648ac30336252c16a82a9045e08f440a808b106220cc0488aa515121c2453184ff0e9605ac447826f0736024c47c8a9881172ad4561804306ae001c4a5881510b6064c0458709047226b4330893c81ab051c55a4091906620c45448ab504da1cf40b58093119e0a74138405f902a1dbc5c389a100bd022e56182050192066c4a58ab506ae001c16a82a9047a19b440a874d00bf0c344ba837307a62a5c111404195722aec55f8ab50f76252c40a81eb0cda01042bc83a1125e21e4455816f16f6292c10386f916ce2a2455e83950e3207f40d5820d0e060a040ef81c70a7e233c1c880930e7a133453488b311c227bc4f6836680832aec54a8ab90cda2aec55f80431296205455a808b157e37d416985451d86391c55d8d6d18aa19c466f8331118a2ae40218e0915862ad40768c6d03fa1b3c72d8ed1000e010409d812b051e04f402985eb03a2024458c8a8d028e050a020cabf05a607f43b78abb157e2ad456182d303fa1b3c00380ed1bea3b0c55c866d1ada010c40a8975008229842e486ef154a044c03d820f111218f4402898701a9010656181fd0d9e3b4472d8cdf18aa19c419888c5056211f463685430a8a391c67a85b91572382455a8d4311ea010458c80a70fc2017c1b9848914c605dc4ea89d310da074425186e916060fc47318685018105de5618abb05b620544d0899b0186048a045cabd14c2172436d86ef154a05dc2b6822d14921f2404587c100f60904444847e82ef2afc1698abb158606fc55f8177157506fe0df82e51406067c1b584a505ea08da0f5c2d3158904065618ab50116040400341bf80862ad42e48ab90dde2a943dd894b102a2b0c003807b080a1d3444489710e3e0c3421a8281034208420bbc043156a172455c86ef154a2b0c33687bb129625d420c8435000e01ec20288890e3e1d04140820f02ee21dc4f582f8828f2984377858f100a01ea0a1ccdf18aa19c419888c5056237d423e8c6d0a86089c67a85b91c12350c02089450fc21f142c48e63037e0d6c581412388462aec2a9809b0f6903b655f82d315762ad455c87bb158607f407685730c522ebc3b780c30846109441f40ed95762afc55a8ac305a607f43678007096e2ae43368043102a048c0a18abf15722b0c3368abb156a0b4c0fe86cf000e048c1b98abf15722b0c211897505a62aec40a8489163a27b4076875f0eba030c04d414393ea128426e837b06f2026c18689f10955048e0218607156a2ae43dd89d5139e274c4e887030a4a114c10784cf0e2227a449587530a5a2d72076cabf0c0e2ad43dd8a49148a1c5c38787130c5a0fd41dc892b15a21f0c5ae86a9028d03061a685890d42258412b832b068e0f64232404395862aec23b858b00862afc0cd82d50fde030406285530ed1010e2c58b4f0086269455d404381da0324091828f0b162b0c55d847700b61cdc3b2819b084611241c4891315a605ac0f58ac308b6066c2c584b70e3a0aac11e85150286229402181ee83d72af453085a681db2ae455d8ab50b9e048c02980ed0b161cdc15b808b000e1c540f54053911a014a15bcab50b9e03b42c5833b1216064c15b433b956a048c2b985cf01da162c07582b797b600042cc41238246269455d41ef86720cec19e827c8247162c5618abb0e6e2ad42e7812308461662091c58b157219b439b884b06d62b0c2ec8ab9156a1ea4076858b08ee1b543b1865d0dca0fa441681710e12048a076c0ed134a2aea076c0ed0b162d3a076c1ef157e2a0455c858b15862ad43368abb0e6e11dc2ce8461009e03b415b81ef157e162c55d8a810e6e12dc24842b7957a29842c786ef0db61d2411686470ef611040cf833f000208da076cac30b3a11842c58abb16f611dc39b8ab90cda07bc55f8a7f16ca2ad43dd80ed0b1607bc55f8a8115761cdc25b849081db2af453085c901da14940b882b7076e16cc0d08bb302ea1b4446688130b421562076cabf157a1b6c55a85c914c22b0c2308ab90e0616943bd80ed0e1a1cec41787d48b4b2afc55c86ef156a2b0c230858b0cda0cfc00085988b431d4c4cd449195860dcc24885988b3b2b0c55d858b0daa108c39b859882272ad421a8519022601ea2ccc373053d07be561858b15761d94211819b08ee112455c8ab50e6e16643dd8ac31576066c2c582051226013c065846f165205ac3c7823d114e00fc49b88a506d6129428a89e314c607ba2ccc58b15862a0455d87370eca108c237458b8b1616620d7ced1035d1666561886b1575162e56286e709c603c41bb83d30f311046561858b0a5e10441a543b58a6e2afc00a8aba82430ed40904589869a1a845c985888ab72b0c212855a8b23) (q (ReplayFast.packedGroup 6 0x2ae40ab8a050312126c570406d93e6017a01ccab5037603043258ad300da2ae40d881d908be082c01c84d480db173c54088c300d901be37988c3010e01b42bf853480bf0fcc02f80bf09cd017e5618b4f07e6060423b805f009e1bcc52e806f156a1bcc0ee83f912d62244548851b0f0e01b455c829703b2117c0da406f969e0fcc0588a910965017e741805f18da1ee402787ff052a2b0c23b843f086602c40638887005a31540038411169a135c2df89f71a5a3b0c0a881971762057c7238cdf1cb61a0405984491da20cc467a807300da0d540cc85b900fe0b7c07f8d41066614f41ac8c810b5a0c8434582270a76150425184c080bf017c561847700de27dc55c84330dde2ad43e38a1d0d3e110c0e1406f80be2b0c23b8ab50b821f1c3798a5d150206ec32580c100de183410581b080df06dc0b28ad280bf1bcc00a8085015e1f1c54085dd0122297406080c500be2ae40ab824300de025a02fc6f30f8e2a042ee809100be025452e821f0c1a27ec101820112aa17a444b88990e1a034c04e867b0195034e2368283165a0982065c0fb05190316561847706460382060c96f1661017e13a8249048607dc0ab805f157102be1eb8a9c812f0054042815712de2cc404b8a1b15da07ca048c2c1055e18d2030c06109161082045c10b12b501fe011801f17560a1203dc2ff156101de54080ae80c334b45d283a50841017e55f8a81043d016e0588a3680a7029c18740438b722d6462b8a1d18d901061eb851c802b14dc00a8abe805b00b402081a31575010655f802d00822aec2858ac3156a26e455e86f303762d3a020c02d15862aec20c850b0346067c15d843d0d8a2f62016cabb15862afc016804312de01040c382b5062605ac37a849b00a60d8c5a7404195862afc0168043157200ac03a8a3b00822d3a029c493070d010e5a78ab5005a2afc02185c700b62dec1a08053157221e455a892f0b8e29840a6870901d622e42ae4053902a25cc15a83931301010e1b9802d00862d3c55f894b0df221e455a892f0b9e2af40fe881516f612245c3876f00a613343a58975071a22dc4598bbe80872af455c80528083012c516402d805a2d3c020837307a62afc40a80a90096017c03089a500862ae2030c4690ad60da202fc88b045500b655e805315862d3c020888b15922afc55a804b06e60f4c0548815150225bc52c806115721eb4294804300ea11cc516831b0376017c55e82db04f2030c0fe837307a62b0c21184250926154c13585e1005a174c13983cf0a9e0fdc2af80d880bf217c593834f145e26341a1405380be1bd2021cabf15862d3c5408061156a14a41b98737053e000421182710bb207a2020cabf00c22dec76184b706e60f4c561804114c22d3c02186f50ab627dc4b98187134a108c4f88553044217841438325102a121c1c9809306c9010e5a780411572010c1b983d30152205455f804115721bbc55a87ad169e298425b8d6d00ee315433880071a5a02cc66f833103321f5c58c881514c233d42dc8ab900a635043cb801d0d160dcc56183d301522d3c7238ed10a8a2ad44ba8423084a121c2cc85e11c12029c72d81ad11fe070c3a583cd079e139443f809318da21b41fb8479064a04dc4f8855301360a0c1c484490a32116c6fa81a514ae0a24099818b023e08741b785af018101de3b781ff041201dc40a86ef156a1eb45618b4f14c20dcc1e98599132217640008697035a23fc03d88590e5d01de0d6850710fe01dc55f8ac3156a27bc4f6885f089e14340cf833514f218e41104077942a19e40d34061956a02fc2e7857a8087010c55a4053902a29841b98ac307a602a45a784b70912129c06182db035a098c4ba855310fe048c243828300ee1d340b6851880872224446891d0c5d010625b837315862afc55a8abd091207f42538a6312ea108c2128b4f01860b6c02f85990bc2026c016883f13c22ae440a8427046200fc14180411112223448e8907127a1c3428d8637035229d40e08175158d01067238c550ce2001c69680b305361c146b68b190a4e2af472d850f1a86337c198879706ba029c2728e091da21514469809308561e843e285891cc6061466f8ab91ada001c6968c5519ea16e408c80d31605001e5618007157621aa003c041000e0f4c3cc837701e101065a78007800e010455d4007800e2b0c55d808b157601fc4a58007157e018455e8ab50b922aec36d810115762b0c22f84bd0312014c021408b83d62afc1568835095e2af203fc205000e2b0c064818f05a9018655d80070dea017e56180c300c1016655a86ef00f5014e43f875d0399010e56188150e9a27da003c0071576010655a85cf017e1fbc56140078082001c56180531576066c5618457158a296440a84e30dda12c401940078086014c562804b111629640038d6f18aa337c67a85b9157601043388331118a0ac455c894b102a38245618ec30a8a138c257807f12de07fc5138abd11ea20c43a0871f0f6220d41678b191bea0f4c11e822f047e149c1cb83990e9623fc2ae83b3077e1ba4049832b00b20e3c0d7405380822aec5618357000e066c0218ab50122010455d8ac306ae0814003819b00862ad43d888350476053c02985c900be0da44f8808a80a72b0c0cd8205106a08bc16783571296014c445896f0902024c137826b02d60c344f8831280a7) (ReplayFast.packedGroup 6 0x1c3404580f70a6a017454f855c811302c4564855d065a2aec21583a701120242045c24d012a152c55c407d876a001a006c077001a004c05b83e080f3290c40d407183fe07f43254041958a010455e81fd0ede010457d8ac5157a01e2020c0d9102a252c0458ac5088a01040548ab914c22bec0468975084610942a980bb050e01c43778487154a024c4028a130e1a09c4077807c811b2bec0458ac507b612dc042876f17b2082c104808d05f621e405583a281b32b1457d80d9011a182a06ccac510f2022c20c82bb09962af41ed84b7010a182c105820915f612342b480ab871623a44ef881715ad022e5628372808302ac55e8041123e248c06c8ac500162afc2f2896307ae0dcc526808a81b302ac55e804103fe02fc37982a3157502ae02081ff015617745328aba8157144402080ab00d607fc55d8afb00f21dba06acac508022092055c5110b9e02fc55d80ab116a034c02281208157036402085110bca2b1423986fd124a13d404280d50155036602085110bca2b1423983b503fe247c48b8a5904ee140c25c815d01b209f440787d10766237206cc041140205ec2f286b108e61bf43c08767123e245c054829506be086c4ca8171043103560208a0109720f5c0bd86b1123e245c06a83ad101e237206ac39706120d7a04bc4731589010604b804114b22b12020c00b157e17942f187091246025c0058abf00820354531806b065e0aec4848abb06fa0dfc1458bb481ab298455e8abb15f601e2020c00b157e025c0548ab906e60104184857d0d3a198c30d8b8716d615d204bc0a91572025c06a8abd01b22afc2f185e501be0dcc02083090e121bbc2be40df923e249425940d9923e249400584b281ab035406c837312ba12dc0fe806b13c22bec55d40d98bca178c48f8925158a100430140d5957e252455d4097812e2aea069c12911a1025e48f8923124a02fc0548ab9012e066c55f85e50bc6067c1ed891f124a02fc0548ab90966034c37c879d04e223fc1e686ef119e024c1f78abd02d607f403c82cb093e2e1436a4097896611142f185e500562bec37c88ff04e21c3440a83730126197c5908071012d034e51d841481a31a1c17383a905d1033623388dc815302a455d402f832200bc1d787f28197056c5104035816200d2054c45f01520f6c01d8b69057a06240588a370d7606e40ab85550109031e37c8a8100962cf205ecac5150202ae0558ac4815301dc054845f158a222c025896f14b213ac5408073101a0d7c4c588151576062401940a9957621aa03bc00b005900c67618ed10631006656180a9157601dc0188abb003100c6554803104020db203bcabb01520abc05e8a1105a9006605480190d3601dc56240a995760b540548ac31576066c00c80c905422a040058ac48153031c55c801915862aec0cd8d091a0e1b4c36c80d115760b540058ac51586031c55c8abb0336006406580cd030605fc4b280c907ce0f0c44a80a8819b205406480cc81a31ba416a80c900162b1452c8815054208c42798a7714fa148427c40cd846210a2065c79101a20a82063c7dd1575006655d8019158503165188ac4815f222c56240ab9116215a03ec4b700fa0c94193839a803300641bb800b07a62b14445879880331f7455c8a571a12341c0f0800b158a215c52c896f146a28c443580c9100e205411880a90b3e08d405583ed00320792054ca59102a2d0c3a5895903010276141804b13c1024613e854f092a024204bc55310bd024604183b30739022e3a0851c80c3066c20b405183e201445aa40599a5a0182028c0f5165d002e1b9809715862ad402880c915c608142bd83d3170e159c40a8879157602a42ae874b033628fc59a82d5116e22cc45c800b17c22ae4471816f0e05014604b82051586022c06483730af60b441e981b3170e159c40a83cf157602a41e6819b147e2cd416a83f715720b8c155850b07122b3c0be8091120e157446983b101260e7c13c83010e8210d40e181ad00b22c8402887f08123025c56182d11576066c10282d505c60aac0648373079e0f4c1e683f703662cd42bd8a3f15720e24567850b156a2f8405488150ace2e1c045809d012e2b0c55d819b040a2cd4064857b147e2ae41c48ab50f5a0b545f0837307a602a440a8b87096e27c43ae885f16fa108c048803f06721edc2fd4091833603241e983cd036620fc538807d0fc6088404881bc813b237c55a87ad10b628bc4e5888b111a1c0c4ea849703522af40a086ef0a31025e561869b1575022e561802d0116066c55d408b87a62b0c0168205170e0dcc0458423084a03342bd83cd12362aec1c483cf166a28fc16a855107ee23fc55c89b5012609e42ca86ef10fd022e561802d040a1dbc1e98b8706e62aec40a885f078e0d14064808b169e0f3c16a83cd09e60aa447f83f706ae26d4049872f04f1024607280db01be0b24578408b840a296455a80c901162d3c490890b1246246c45d8a35102a2aec42f84130dea0b541ab82f309be2ae42e1899f0805022e5a7820515762cd437e86ff154901fe5628a5d0cad01ce56288990dfe180a037cabd0a1e350c69687b901661c14045406d96aa253455784ec80bf1f5c29140399576005401c8ac2802b0054003403988ee017c540804f0de6008c00f8a5d007211dc02f8a81009e021403684b700e601ac0374073896e)))) (q (q (ReplayFast.packedGroup 6 0x1fa0bec039108503be01c80ee81db00e4076417b807217c20bbc03909d505d601c882482e700e45a18ac481d700e407540678072019a0b8c0390a6105be01c8a591589039601c80e482db00e45364169807225520b2c03913b5038601c80e082bf00e45f240df8072037a0aec0390fd5036601c80d881af00e406b40978072025a063c039018d02de01c80b6815f00e405741578072281c56241518072104c5624141807210ba055c039015504be01c89a6818b00e4062409580720252048c0390121023601c808c823300e4301408b8072022a044c039011101f601c807c820700e4128406b807201aa080c10107a6255c2cb881507fe1e62080c039015e070a06dc039102a02541fe80e50a2e271200cc01918da001c6968ac318aa040c00c80071a5a31540808cdf06621e5c6a180db0072006463680071a5a31540808cdf06621e5c6a1859702322afc4f9881507a61e64005813d07fd040e55c8ce101520cc43cb8d4307a61e640a081c2820300e408c801918da001c6968ac3156a05443cb8d431a8217bc20585c100fa1eb437787c7066a1a7c0818100823300640038d2d025e04646708157007231b45618ab51a8635042f7879282af05443cb4119825e001c6968c5506622aec67a87dd023105462238aba825f00e400c8c6d000e34b462a8ab51572337c19887971a861e4c06dc03918da0f4c06488151416044c06d4117830e030c22540fd9366002c273401980722b0c00c80071a5a0ff462a8ab5157633d408b881503c6320c64081a50f2e04bc6a08703018614bc04d803308be054200cc039000e34b404a8ac318aa2ad455d8cf5022e078c64087971a8635044f982db157e00640fb819b01320a9c5ac80fd19be176c58d84350989054662a8ab919be16e42a3410f957a2aec63687e7021e05a20a7ce5b028d02b66968abd1a86143c056414d819235b20a3c4e9042e1f12016cb110d560ca40164143844e13943d081f10d020d72099c2d9078215c4016403980722b0a01ecd2d0a6600f43f0856f001d00361fe894b04a2008c00641198b720262067ce5b019d03d63e280d59d8626f41a6806d9da23b0c2a2806c81a7150427440cf8a720b342dd8562819b02a474140c19c8e396c27240bb957a350c34140ad8f2e028200ac015157502861ae8b2f1ada006458440778c262bcc4cc824e80e72ae415e8153031901a64c1806880db1a8403640698d4201a2036c27f005901a62a4802c80c3096c12e8258805b00b408c8298805f02b40174059800e0ef202bc0d31569014e0fb8060808312dc0608ac4807b00f455d4039808201da011c25100e5007e03a880c8037005402c400f8b0e0612006c815134e0ff4025811f08a2035441880cc80170dc455d81470192003c058812b0a8a001c5618c55156a396c1b9800b077e015c0a08abf1ada135c723827b1d86070c04d82f11da2028c06284b907f2022c0448d2d19ea078c3eb8b19033202540918c6d090e003467a8039134a22b418e84c506921214345853b044e01b42c6400d8a46014c00d801f00461ffc0a8800d03a22ddc4f6880a801b33d42fe803d014e13944c186a105320d1c0068337154e26f43e282d71cde11ec1128185070a1bc412280a1048e337c15f82531465014e18e84c5044e17f44c1803d00a500b60068346801701a4005837d005a082405d406983fe0efc02b8141024602c462a8ac3000e04ac25987eb012a34b47238e5b0c1e0dc404880cf157e35b40448abb19ea026c1c481e30fae2c640a3800f00d207e4178827b0aca2e2c0a186d509f6350476180130a4631b422d89f108ea04dc05380f50266273c0c284e109e1051e1b885e08287070c0a0c38117c904f64ac89150789013602686b6827733d455d80151a5a0c7a098c591000d04ae0038d2d18aa19c4059400d84ce003412a4041801a010201cc0391589048e52e8ac48087010c56241218aee2b1208fc4f7158904660068256800b0014562411389e62b12085c43f1589040e1778ac482030c6c56240ff89022b1207dc59f158903de2808ac481eb0bcc56240f191062b12004c0091589012e0258ac481df16a456240ed90822b12075cac91589019e0338ac481cb0d3c56240e191862b1206fc8391589036e3f48ac481b3123c56240d788862b12063c891158902de4bd8ac481571bfc562409592de2b12048ca35158902364bc8ac4811729dc562408994fa2b1203ecb79158901d64be8ac480d71bf4562404180d62aec0208b9880d72b141b9405d90e602cc38287d703860bda02ac0b10b090036561800d00ed004e6368cdf18aa16e4098824b003235b2006c8a1001a01dc058857a801b002c0068abd157e01d402581ad04e202a43778ab8801b2aec006805d00ee02c457d83e0801b01ac0098017156e084c55d800d10fa017403b840712de02c45cc82db039612544ac88150626166c02a407982c62aea035c05d00ee108c21284990d85003655d837300ee02141eb84b7073a017403c83cb01b6003403b801507d612dc0fe805d06e601ac2a984a90206132404d8389057101ae00780110d1901764458a5903fa02a455c800b157e2a0403b896f00d62054063804b12960f5c1b984b7010a2dc41ce80d70e8211cc39682c7011201f403b8085096e0f5c1b9839d16e2035c184881503fa02a455c859306be) (q (ReplayFast.packedGroup 6 0x315455a813708be045c3ee82b500662c2407889d507b901460038d2d0256315467a81e30fae00642878ba5151a2b0c55d881510d602540d481a707a61e640af81770a5e0dd404d81a31d06391c59780510fc203040a7807115862aec29783d30f320dd404d8e8302aa0bc406a407189b6035200fcac3157621ac55a87ad034e205404a81a9015e02a40bf85cf0206008c0b680bd003e252c0258aa500fa2af40ca80ed0122025c0338061018600044ca898b133201dc308803f107e01e417881d703ca14aa018cac3157621ac04a81a900622af4061804f02da02f403884b9010600041b8809d012d020e0578abb00122b0c45683f3093a178407585d2809f2b0c0188abd115a06b2018c3f315862aec435817f01f900b65618abb10d60c5425a8abd02fe1344561402781ba029c16b40099576040455e809503522b0c0138171102a020c0c7800908ae055420783ab04c2026c1418449034603dc0bd81c103150026013804f000e34b4095829b02021c1400c8abd0a1e2e941a982fd1c1205c47238c5519ea078c55d8d43158637d40188ab919be16e405680a70fc20304004814d027e00b416b8e8301aa0b6c08680c30a5e026c2164009956a2b0c0808abd157600c455c8b75004e020c00480950352063c2e08957102a05c406480af003e02f40c0804b00ce06545528091132a262c030807d005a35b4167819d00ee14ac41085c503a903260138171000e34b4095829b02021c1400c8abd0a1e2e941a9804f05fa391c62a8cf503c600c466f85b9015a029c0608df51c121f845618abb1d062f54188814f06e2035404d82f10706168a016c1a91576020c0278027012a063c0b8807d000e34b4095829b02021c1400c8abd0a1e2e941a982fd1c8e315467a81e30062337c2dc80ad014e03046fa8e090fc22ae47618d43027e0b5c1a6802d00da020c05e804f003e009c04a81a9031e012c033898b157605c403e802d0a0a05ac07289f1000e04ac080870500322af42878ba51c8e315467a81e30062337c2dc80ad014e350c6fa8e090fc22ae409f82d71a5a02bc0ca809100122ad42e08aa500c225a43518e5b1cc623040a5407d8302007c1e98ac3033e065c1b6807c805b2aec0808abd158611c40418071061a10e4087802702e2391c00381011a8637d40278e0918aa33d40f1803119be16e405687e1157204fc6968abd0a1e2ad441d8095015e065404180bd012200242e081a9031e007c552806112d20f54356812b0e0a00645d280a705ae012c033830909720f4c55d8e5b02e615741628053005a0cac06840319bea009c0278ac3102a001c696812b053604043828019157a143c5d2835305fa38240b88e47157606a422f818917de08a405480331da235b44eb89d5028a0304018408395762b0c435404f95762b0c4358027012a06a40c78abb158611dc0808abd102a030c16d804f035e007c05e81810096019c4c5809700022e2c04d844c80fb2b0c05e804b00ce12e404b8309073200044e3405381062fd2018c101157a143c00c835d1bea1f84741802702e2391c55d8161063a213458182d7137a0d840188ac308be0f4c55d8101157a12fc0ad843108c60eac4154031833225fc72d8e62804f009c03e8abf15862aec0ff819b1669009e013803100a60324085405395762b0c435403195762b0c4358165000e34b4095829b02021c1400c8abd0a1e2e941a98c5519ea078c0138abb1586014c1568cdf0b7202b43458e47014e03044ab88151c120b3c0cd81f7012a06a4064810302263a0c0bb88d31cb6024c6fa87e1028e26f41b081a3006209943c641a383522b0c22b84d8804f05947238abb000e34b4095829b02021c1400c8abd0a1e2e941a98d4303522b0c62a8abf1ada040c045808906ba3a0c3458027137a068c55f8103035d068e053881501820d840d18abb1d0605940038d2d02560a6c080870500322af42878ba506a60d743458e47014e03041b0802d102a0f4c5618ab50b8202540d48b750356117c0c48bef006601b426f898f060e12fc0bb89af02be2bf20d5ce091d0606ac62a8cf519be16e40808abd000e143c00c835d02ca391c6a1813f1bea1f820d5ce5b1cc6315467a8cdf0b7205947238101000e34b44bf8aa31cde39c44b08687075a23e40f3832b1bea0f7a0d1cab912a6117c0c483e308aa27dc550803308ea06144e784e11cb606aa016c02d034506ae73181a512fe00b6761802d08123b4209fcd2d027e003a013cd6d157e0224045810319ea31540d58ab919be16e40d7800702022af4287801906ba391c0958705174a34b470480a705ae003c3518d0914ae009c5a241af82022af456188ad035b14bc1a541ab82022af4287801906ba391c55d812b0e0a2e9404a8ac307c611545f789f7014e27c423a80e5139e138472d87c4835300e41fe41a78072135a0d2c03909e101d601c8074804700e401140bd807202f2018c0390061048e01c8122808700e402141218072048208fc039023d068e01c82dc833300e414941958072144a002c0390009044e01c8112832700e425941918072135a085c0390215063e01c845c814700e4051418d80722e720c5c039046503fe01c80fe81f700e407d40f7807203da0c1c03912d5060601c864a803f00e400f40f1807203c20bfc03913e5002601c8008809700e4025407f8072) (ReplayFast.packedGroup 6 0x7e0068001012a005c55f8141024620540108001001a001c55d83d7158608542d1801f0f31008650a8ad90cf61cd4058805500020f5c46f83ff00c604640a482ec803f2b0c238837106da026c5d84019825e006200ec9f10c81006600b8abf0282048c0ae4017801a000456189491575003e7418007958600040068007157e252455d400d801e0034561852f1576000457d87d2801f2b0c003886b157500360008ac3001a2ae455d8189057a0f6c01d845f00b61872005c959027a002c1e5400d9586000455e800d157e0504091819302be04bc04283d7001e0c040208398801f00040068abd157e0504091819302be001c0588183018e1c341eb83c9002a021400c83a7020a041c00780e7160a021c0468b30801f000455f800707ae2af40068015010a007c05881410246064c097815f17ba3b0c7418d2d002e35b463687b901662a6c02f84c71632391c6a08797003204a4148835d014e03044c18e091002315c2a68cdf0ca62a840078b07004e26f40008abf000e396c731812703ce3b0c4008c6d1d0635b467a83d504d204ca00cc001157e001c1eb8abd001a0054042801f016205040918193025e057c5ee8ec31a5a005c6b68c6d0f7202cc54d805f1c12060c063870d1c8e131c58c8d410f2e396c4008e830aae232c67a801d014e03044c186ef10d2315c02b854d00460a4466f800f160e009c01080188047315c2a68484803b35b41ae88d90039005e6368cf50169003600f8c6d0f722afc0988d2d016635b46a08abd157633d405a84c70f2e2c6400b8003957e001c67a8abb004a000455f80b10322391c04a8545021604c46968d6d0f7202cc05a805f010a382472d83d7086a0034001812d1bea008a012c00108e22bec2618b4c80473b447618e5b157e001c7418d6d151a050c5aa801b01aa1f843e289c106b900360988d2d1ada1ee405980b500be2afc0038e83003a17ac0068078803b000405a8d6d06ba00744988b5919be0af401a401780022bec01140118002004400b889e803f007c55f40238002001c10a8560803f000455e80070386057c5cc4007800e2aea00dce5b019e034c03440199cc63b0c4de82690265004e00084bf010a0204014827d04ee0292003c00702fe2af2006c227038a00ac72340098002115c0fa84bb0001001e000800707ca021416d818100d602ac0a081ff02062a9405781a90096047c0ba824f01d602c425c830908560e641cb855d00a60eb41d3827d008a0eec0924007830202ac08f8039001900065618009000e2aec43581a707a6391c696812b18aa33d40f187d7102a31b400c80950352009400f81a10d3a1a7c06b8177018a02440d1801300023a0c3cc804f1c12008c005807f086a08c4044878f0a0e35b41f68b1900be04e40538df501821f8400d4023800e34b4095829b18aa33d40f187d700322af42878ba506a6000402782fd1c122b0c012801f034201c46fa80508037053c06a400180262b0c0048abb102a001c4358025003e068404a81a90d3a1a7c06b817703463b0c04880c5034e391c696812b18aa33d40f187d718da006414d8ab5015205fc2e78103004605b466f8abd1a8601bc070870d03fe1e143b88df50b72143c0508353000235b434581f1010601640608e09030a2a9403380eb02a20b5c030898b08560d344b480db011e01b402284ee80272b0c55d886b004a007c34e869f01ae068455a847105e20c3420d84390876178411880ff0126004c0bf85cf0206038409a4013800e34b4095829b18aa33d40f187d700322aec561800910d6009400f8bef19be16e400d8353005a0bf40d381a105e211c4186841b1cb610ec46685e10236116c7048815012a06a434e869f01ae05dc0d18ec30712391c6368e830706139c2d1804907ee2af46a08303039e00c4003801280630b540838df5014e35b4640803d034900965618abb07a62ae422f80a9030e1e641b68025083a2e9a012cac30012001c55d886b034e34b4095829b18aa33d40f187d700322ae43ee8ce10b7210841a980a905fa391c63682b5012a03944ea8ab5035203c40e886c7014e03041e9879902be05dc4c7818908be061c1b6815303b60dd472d852f01d203341fd80d50f8a11ec1128252803f2b0c55d886b07a6205404a81a9156a1eb4018801f1d0614bc3cc815f06ea05dc04d8077001601fc118808903461d2c0198ac3157621ac1e9801f0f32057c0d48815156a1eb403b800b04621d2c04a807f011205dc04880c50a5e0dd404d8471086e0bc4284830d107e098421d803f14ea00940e984ad0dae1dfc2954033886a01f422f82b5006626044c2898d0a4a1b240b3817910b901f60d48ac3157620543a5886d000e21ac04a81770122031407d83ed1cb6382455a87ad034e391c696812b18aa33d40f187d700320a6c66f85b908420d4c17e807d000e34b4095829b18aa33d40f187d7003216e4210835305fa2b0c0048abb10d6069c7238c6d156a097c12e8b770eb60d44113807880fb01f40d48ac3157620543a5886b012a05dc04880c50a5614b406f84d3145d01f62c085250bd637d41138a8d16be035203cc0a701e901de0038d2d02560a6c62a8cf503c61f5c00c8abd0a1e2e941a98ac3157600c417e801f0a5e0f4c3cc8375013638240388df500a101c65618009000e2aec6a18abd102a33d46368d2d0352))) (q (q (ReplayFast.packedGroup 4 0xb6c41f8283009209c406b8595023a235c07181c90025007e0068001000e006400a800307ae02dc00e80751586002c10a8abb10560a0c3de80d8803b00041b8807a8037000c55c81310002032c0064015802e2afc091801502ee057c01040158002003400b80190006006c55c84b907ae2afc0a08123002a0004006815700062b0c05880c3003a2aea00ac169002a1cb40c780bf003e00e404f401f810a1ae44a8860109060c1416080b901e600a40ac8064803b001c00688150022048c04d823109fa03fc39a801c8037003400084b902622a2a001c017157e050409180950006001c00080b11536042c31d4003802e2afc00d8003000e000400680b1057a021456180c30022008c039802480072afc56181311a5a35b40918ab919be1bbc34f818d19ea035c04580890146070c02e80c518da2c6400f8b5900061ba42c18968800702640014025800e0004058801107ae098401784e68047003400086ef0d3e2aec06b8851014609840fd80ee803f33d405a401b801e007c4f8813b19ea04c46968e09012a151476180191c8e005c6b681231cb6006c55d8007004a2b0a00dced1090e21b4011801b13ee2aea00dccdf10e6010c170805f0fae2c646fa8a8d16aa033c00d80d50fc21f14023853c80472aec4fb8ab88043000400383d70f31) (ReplayFast.packedGroup 3 0x456189491ada000c0058b19001a004c000800f002e005456189491ada000c6a182b31c8e0c2c053868b018237d400487e1029e035400e80071586006c0cf8197070500761788afb000e006c1c1400b82761c12001c00100320f5c0018b4702be002a001c8150006057c0104003801a048c3a5832d0005006e00080b0803300040068abf03ee2aec5328ac2802f143c0064015826234b2009ce090025002e003800b02f9004e003800d000202c41f98ac3157622b4026851e800700040068017157e2b0c00c801b0282007c39680bf002a02dc03a85d507ae04c406188690006007425f80850246205455d81551056)) (q (ReplayFast.packedGroup 2 0x2c01d8cdf062e00dc67a80b515f60b6c6368957003600441c1812103f6058c002816f0dd220543a5400b802a001c000800d00062b0c4a48d6d001202ec67a80b505b631b400d808507ae002c0fc816307a2072c1fb8115021204442ef80f904de11ac1618a288017001c0008ac315f6006c1c14009801a) (ReplayFast.packedGroup 0 0x40c8801880032aec00a8007000200340018ac3129235b400480bb05d6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4a000809000000040000000000004000000086024000020000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4a000809000000040000000000004000000086024000020000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4a000809000000040000000000004000000086024000020000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 74, 77, 85, 86, 91, 122, 174, 204, 207, 215, 229, 231, 234] 0x4a000809000000040000000000004000000086024000020000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j11.mp hpred)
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
