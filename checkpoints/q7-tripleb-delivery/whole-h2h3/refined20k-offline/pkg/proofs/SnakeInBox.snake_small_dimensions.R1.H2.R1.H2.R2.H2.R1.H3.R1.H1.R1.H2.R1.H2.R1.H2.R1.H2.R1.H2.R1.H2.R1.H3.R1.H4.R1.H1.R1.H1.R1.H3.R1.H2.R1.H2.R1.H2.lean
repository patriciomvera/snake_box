import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x10f1c5)) (.fork (leaf 0x1ba1742a81d) (leaf 0x12789e))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1e638c698b3)) (.fork (leaf 0x16228448889) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xfe1bc2782f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ea3545a895)) (leaf 0x1ca2d4568a5)))) (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x15222414809)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e6394718a3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13065927a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xc6d8623e)) (leaf 0x1e62d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1a23346584d)) (.fork (leaf 0xe61ac31843) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x110a1f)) (.fork (leaf 0x17627c4e89b) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1ea1d439865) (leaf 0x1398c2))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xb6565234)) (leaf 0x1de2fc5782f)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b635c69893)) (.fork (leaf 0x1d61ec35863) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1622bc1882f)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e23b4728cd)) (.fork (leaf 0x15a2744888d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xd5da4246)) (leaf 0x1fa2f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 1 6 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 10 6 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d633c668cb)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1aa2744a815) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1b235c4c859)) (.fork (leaf 0x1e61cc31853) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1ea3cc6a8d3)) (leaf 0x3b05e0b015a2a85202c)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1c234466851)) (.fork (leaf 0xe21a432849) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1be2844f89b) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x13224444809) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xce595242)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1a233c6388f)) (.fork (leaf 0x1ca1b432825) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x6704e)) (.fork (leaf 0x1422744d895) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1be36c6b89f)) (.fork (leaf 0xee1cc33837) (leaf 0x128649276))) (.fork (.fork (leaf 0xe214427849) (leaf 0xbf57723a)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfa1b42682d) (leaf 0x10de14266))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xf61cc2d853)) (.fork (leaf 0x14227448821) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x114a27)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xdc5b1360)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 8 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 12 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1a232463889)) (.fork (leaf 0xfe17c2d81f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x13a2644a893) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61ec3b873) (leaf 0x115623444))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ea3cc5a8b3)) (leaf 0x1622a452889)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1c2344678cd)) (.fork (leaf 0xd219c32829) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x7a0d40e815)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ea39462865)) (.fork (leaf 0x20220438841) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xca58d240)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1ca1b434865) (leaf 0xf15db256))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x85)) (.fork (leaf 0x1762744d81b) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1fa3746689d)) (.fork (leaf 0xea1942a835) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xba56d236)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ea3646a895)) (.fork (leaf 0xda1ac3282d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xca15426845) (leaf 0xde19c27847)) (.fork (leaf 0x1c22844f89d) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x15e2444788b) (leaf 0x13e675282))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xd95ab248)) (leaf 0x17e2ec4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 7 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(inc h 11 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1d63346584b)) (.fork (leaf 0xe619431843) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1b22644b889) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x138840))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xb255d2b8)) (leaf 0x1622bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ae35469853)) (.fork (leaf 0xf61b43582b) (leaf 0x1318b2))) (.fork (.fork (leaf 0xa611421803) (leaf 0xea1941a825)) (.fork (leaf 0x1be27c4d81f) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1e23b4758ad)) (.fork (leaf 0x13623c45883) (leaf 0x140850))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xd1d9c336)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1de33c6588f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x12e82c))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17a2744d81d) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1be33c4f85f)) (.fork (leaf 0xfa1ec3985b) (leaf 0x12c651278))) (.fork (.fork (leaf 0xc214426811) (leaf 0xc357f23c)) (leaf 0x1e22c456831)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1de1bc35867) (leaf 0x110619430))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023fc4087f)) (.fork (leaf 0x15a2a4528a3) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x11518f) (leaf 0x144681286))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xdf5b736c)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 0 5 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ae33c638c3)) (.fork (leaf 0xc217c2d81f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x16625449883) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf61d439833) (leaf 0x114621440))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x17e2ec4f89b)) (leaf 0x15e2a4538a3)))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xda1341680d)) (.fork (leaf 0x17a2744a81d) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1da39471865)) (.fork (leaf 0x2022043f841) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x101153) (leaf 0xc8589310)) (leaf 0x17a2d452895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1da344668c5)) (.fork (leaf 0x1ca19431825) (leaf 0x12b826))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b62744d893) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xf21d42a835) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xb8569236)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e635c69853)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x1722d41c835)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x15a2744680d) (leaf 0x1418d2))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x124898)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(prev h 6 7 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 2 3 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1d6334658c3)) (.fork (leaf 0xce19431823) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1ae27c4b817) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1be36c4d85b)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1ea3cc728e3)) (leaf 0x17e2c45788f)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1d21a432849) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x10ca17) (leaf 0x14227c1081f)) (.fork (leaf 0x17e2844f81f) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x19226444809) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x122894)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1de3446784f)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2102202402803004)) (.fork (leaf 0x17a2744d895) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1be35c6785f)) (.fork (leaf 0x1021e43b859) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xe214427811) (leaf 0xc157b2f4)) (leaf 0x1822c456891)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1b235c698c7)) (.fork (leaf 0xe21bc3382f) (leaf 0x134838))) (.fork (.fork (leaf 0xa212423809) (leaf 0xf61cc35863)) (.fork (leaf 0x1c629451883) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x2023c4688b1)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xdd5b3364)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 12 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b234464889)) (.fork (leaf 0x1021842f859) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1e61ec39863) (leaf 0x11762726c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1a233c668cb)) (leaf 0x1da2b45282d)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1e234467891)) (.fork (leaf 0x1d21c434867) (leaf 0x130830))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1da3ac7186b)) (.fork (leaf 0x18622c41803) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x121812)) (leaf 0x17e2ec5989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xd219422825) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x5602c)) (.fork (leaf 0x1b627c4d88b) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1c237c6b89f)) (.fork (leaf 0xf21dc39837) (leaf 0x126645274))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xbd5732e4)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xe21b43282d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xde1ac2784b)) (.fork (leaf 0x1822844f891) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1fe3bc678af)) (.fork (leaf 0x15e27c4788b) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xdb5af24a)) (leaf 0x1161bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 12 3 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1b633c6588b)) (.fork (leaf 0xd619c31823) (leaf 0x12a824))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1b22844c889) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfa1d439855) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xb4561234)) (leaf 0x17e2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e6354698c3)) (.fork (leaf 0xf61bc3582b) (leaf 0x106605262))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x620bc1682b)) (.fork (leaf 0x17e27c4781f) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x19a2444688b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x123896)) (leaf 0x17a2ec5683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1de33c6384f)) (.fork (leaf 0xee19c31847) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x14620c11803)) (.fork (leaf 0x17a2844e88d) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e63ac728e3)) (.fork (leaf 0xf61cc3585b) (leaf 0x13d84a))) (.fork (.fork (leaf 0xb615429813) (leaf 0xc4d82302)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xfe1bc3382f) (leaf 0x11161b434))) (.fork (.fork (leaf 0xd216424809) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1a224447889) (leaf 0x145683504))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xe05b9370)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 1 2 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 13 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ae324638c3)) (.fork (leaf 0x10c15d) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1e638c59873)) (.fork (leaf 0x12e25449883) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x14227c4e89b)) (leaf 0x3483905a0a814a28842024)))) (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12f82e))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x13a2544681d) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1021fc3b85f) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xc758730c)) (leaf 0x1e62ec59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ba3346584d)) (.fork (leaf 0x1ca1d432863) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x13e2744d81b) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c23746a89d)) (.fork (leaf 0xf21d432855) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x11b806)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e635c698c3)) (.fork (leaf 0x1d61ec3582b) (leaf 0x10960b414))) (.fork (.fork (leaf 0xca13422843) (leaf 0xea1cc1a833)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x19a2b44888d) (leaf 0x13be704de))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0xd65a5348)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(bitC h 45 0 5 (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(low h 82 [81, 84, 90, 66, 114, 18] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x19e3346584b)) (.fork (leaf 0xe619c32863) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1378be))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1ee3cc6b8d3)) (leaf 0x3b05e0b015a2a85208c)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1e234466851)) (.fork (leaf 0xf21a432849) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17e2844f88f) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x19224444809) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xcf597242)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1be3446788f)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x6b056)) (.fork (leaf 0x1422744d81d) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xfe1dc33837) (leaf 0x12964b276))) (.fork (.fork (leaf 0xc214427811) (leaf 0xc05792f0)) (leaf 0x1e22c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xe21bc3584f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x101147) (leaf 0xd219c32863)) (.fork (leaf 0x1c22844e821) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x2023c4778d1)) (.fork (leaf 0x19e27c4780f) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xdcdb2362)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 8 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 12 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1a232462889)) (.fork (leaf 0xfe17c2781f) (leaf 0x128820))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16a2744a893) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1c23646b899)) (.fork (leaf 0x1e61dc39853) (leaf 0x1368bc))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ea3946a8c5)) (leaf 0x1da2f4588ad)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1a233c66891)) (.fork (leaf 0xe21a433849) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x13a2540e815)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x12622c41803) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xba15422815) (leaf 0xcb58f240)) (leaf 0x17e2f45d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xea1a432825) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x87)) (.fork (leaf 0x1b627c4d893) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1ea1d432835) (leaf 0x125643484))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xbc5712e0)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ea3746a855)) (.fork (leaf 0xda1ac2682d) (leaf 0x1338b6))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xba16c2684b)) (.fork (leaf 0x1822844f899) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1de3ac678af)) (.fork (leaf 0x19e27c4888f) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x12581a)) (leaf 0x37c3f8600bf16c2b84f03e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1d633c658c3)) (.fork (leaf 0xe61ac33863) (leaf 0xeadce252))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1ea3545a875)) (.fork (leaf 0x1b22644a889) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf21d439835) (leaf 0x11de34270))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xb355f2bc)) (leaf 0x17e2bc5388f)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1d61b43584b) (leaf 0x105e04262))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xde19c17827)) (.fork (leaf 0x13e25c4781f) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1da3ac728cd)) (.fork (leaf 0x13a2444688b) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xd2d9e33a)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x19e32c4784f)) (.fork (leaf 0xde1a433827) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x11620c05803)) (.fork (leaf 0x1422744a88d) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x2023846c8d1)) (.fork (leaf 0xfe1ec3985b) (leaf 0x12d653278))) (.fork (.fork (leaf 0xb615429843) (leaf 0xc3d802fe)) (leaf 0x1101b1)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ee3646b897)) (.fork (leaf 0xde1ac2782f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ea3cc71873)) (.fork (leaf 0x14224447889) (leaf 0x144e82502))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xdfdb836e)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 0 7 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 5 5 (by decide))⟩,(bitC h 23 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 13 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ae33c63847)) (.fork (leaf 0xbe16c2781f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16625c49883) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1e61d439853) (leaf 0x114e22442))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1da394568a5)) (leaf 0x1622a453889)))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xf21a433865) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ea3b472865)) (.fork (leaf 0x2022043c871) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x120890)) (leaf 0x1ea2f45a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1da3346284d)) (.fork (leaf 0xda1a432845) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x2023e470881)) (.fork (leaf 0x1b62744d88b) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ba3546685d)) (.fork (leaf 0xfa1d432835) (leaf 0x13a844))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xb956b236)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e636c69893)) (.fork (leaf 0xfa1b435865) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xca13424845) (leaf 0xda19426845)) (.fork (leaf 0x14227c4e891) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1e23bc758af)) (.fork (leaf 0x19a2b44680d) (leaf 0x13de74282))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xd85a9248)) (leaf 0x17e2ec5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 2 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1b63346588b)) (.fork (leaf 0xd619431843) (leaf 0x1298a2))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1422644b889) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1b634c4d85b)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xb155b2b4)) (leaf 0x17e2c45782f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1d61bc3686b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xda19416825)) (.fork (leaf 0x13e26c4b81f) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e23b4758e5)) (.fork (leaf 0x11e23445883) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xd159b244)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x19e32c6388f)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x2402803004003004)) (.fork (leaf 0x13a26c4a81d) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1021e434859) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xc214426849) (leaf 0x11e88c)) (leaf 0x1e22c456891)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xde1ac3384f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023e440879)) (.fork (leaf 0x1c629c51883) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x143856))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xdedb624c)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 0 3 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 13 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x19e334658c3)) (.fork (leaf 0x1021842e821) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f23646b899)) (.fork (leaf 0x1e61ec39833) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1de3ac678cb)) (leaf 0x3b05e0b015a2a84602c)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1a233464851)) (.fork (leaf 0xf21a433829) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x4207c0e81b)) (.fork (leaf 0x14227c4d897) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1de3ac7186b)) (.fork (leaf 0x18624c41803) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xcd593242)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1a233c6584f)) (.fork (leaf 0x1ca1a432825) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x5b036)) (.fork (leaf 0x1b62ec4d893) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfe1dc39867) (leaf 0x13b846))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x11d80a)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfa1b43282d) (leaf 0x10d613266))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1a233c2884f)) (.fork (leaf 0x1c22844e899) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x13e23c4580f) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xdbdb035e)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 8 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 12 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1d636c658c3)) (.fork (leaf 0xe619c31823) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x2023e47a8b9)) (.fork (leaf 0x13e2744d893) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xea1cc32855) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xb5563234)) (leaf 0x1de2fc5788f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b635c698c3)) (.fork (leaf 0x1d61bc3584b) (leaf 0x107607262))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xde1ac1782b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1da3ac668ad)) (.fork (leaf 0x19a2744688b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xd4da2246)) (leaf 0x1822f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1de37c6784f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x12222408809)) (.fork (leaf 0x1422744681d) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d6394718a3)) (.fork (leaf 0x1021f43685d) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xe615429843) (leaf 0x11f88e)) (leaf 0x1762d459833)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1de1bc3384f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1de33c5788f)) (.fork (leaf 0x16a2b4548a5) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ee3cc71873)) (.fork (leaf 0x16224446889) (leaf 0x145e84506))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xe0dba372)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(inc h 1 4 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 13 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x19e324638c3)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e638c69873)) (.fork (leaf 0x1a22c448889) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1de1bc2782f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1be35c4f897)) (leaf 0x1ca2b452825)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x398370680ce18823026) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x19222424809)) (.fork (leaf 0x17a2744a88d) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1021fc3d83f) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xc758723e)) (leaf 0x1e62ec598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x19a32c6284d)) (.fork (leaf 0xe61ac31823) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1b627c4e89b) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fa3746d89d)) (.fork (leaf 0xea1cc2a835) (leaf 0x12163b272))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xb6d66234)) (leaf 0x1de2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b635c69853)) (.fork (leaf 0x1d61ac3182b) (leaf 0x10960b264))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x720dc1a833)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e23b4668ad)) (.fork (leaf 0x19a2744888d) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xd5da4346)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(inc h 1 7 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 10 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x19e3346588b)) (.fork (leaf 0xd619c32863) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ae2644b893) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1be3746d85b)) (.fork (leaf 0x1e61cc29833) (leaf 0x13783e))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1be36c6b8d3)) (leaf 0x2f0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e234466891)) (.fork (leaf 0xe21a432829) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0xbe16c0f81b)) (.fork (leaf 0x17e2844f897) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x15224444809) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xced96242)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1de37c688cf)) (.fork (leaf 0x1ca19422825) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x6a054)) (.fork (leaf 0x1ba2844e89b) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be36c6789f)) (.fork (leaf 0x1ee1dc39837) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xbfd782ee)) (leaf 0x1822c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xe21bc35867) (leaf 0x10de14426))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x20238440861)) (.fork (leaf 0x1822844e821) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1161ef)) (.fork (leaf 0x15e27c4780f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xdcdb224a)) (leaf 0x1c631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 8 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 12 6 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b232463889)) (.fork (leaf 0x1be17c2d81f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1aa2644a893) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1e61dc39863) (leaf 0x13683c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ba354668c5)) (leaf 0x1722c454889)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e2344678cd)) (.fork (leaf 0x1d21a433865) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xba1540e815)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ea39452865)) (.fork (leaf 0x20220430841) (leaf 0x13466127c))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xcad8e240)) (leaf 0x17e2f45d8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xea1a432845) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x7)) (.fork (leaf 0x17627c4d893) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1ea1d432855) (leaf 0x125643274))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xbbd702de)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b23544a855)) (.fork (leaf 0xfa1b43582d) (leaf 0x133836))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xa213c2684b)) (.fork (leaf 0x14227c4e821) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1fe3bc758af)) (.fork (leaf 0x15e27c4888f) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xd9dac248)) (leaf 0x1fe2fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1b633c658c3)) (.fork (leaf 0xe619431823) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1422644a889) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf21d439865) (leaf 0x1388c0))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xb2d5e2ba)) (leaf 0x1de2c45782f)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b6354698c3)) (.fork (leaf 0x1d61ec3686b) (leaf 0x105603262))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x7e0dc17827)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1408d0))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xd259d338)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1de33c6584f)) (.fork (leaf 0xee1bc34867) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ba2744d81d) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x116a2b)) (.fork (leaf 0xfa1ec3585b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xe214426811) (leaf 0xc357f2fc)) (leaf 0x3603c0600b115c2a048030)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1b235c63897)) (.fork (leaf 0xfe1bc3584f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xd212422809) (leaf 0x17a2b44e88d)) (.fork (leaf 0x16a2a4528a3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x12223c46889) (leaf 0x144e82286))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xdfdb824c)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 0 6 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 5 4 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ae31c61847)) (.fork (leaf 0xfe17c2d84f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x13625c49883) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61ec3a873) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x17a2d4568a5)) (leaf 0x15229c52889)))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe21a433865) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17a2744681d) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ca38c52865)) (.fork (leaf 0x2022043e841) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x120810)) (leaf 0x17a2d44a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1da3446688d)) (.fork (leaf 0xea1b434865) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x2023fc70881)) (.fork (leaf 0x1762744d88b) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ba3546689d)) (.fork (leaf 0xfa1d432855) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xb8d6a236)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e636c698c3)) (.fork (leaf 0xe21b435865) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x20230440841)) (.fork (leaf 0x14227c4e899) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1e23bc758cf)) (.fork (leaf 0x19a2744680d) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xd7da8248)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 2 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1d636c668cb)) (.fork (leaf 0xe61ac32863) (leaf 0x129822))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1f23d4728d5)) (.fork (leaf 0x13225c4a889) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1b634c6585b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xb0d5a2b2)) (leaf 0x1de2fc588af)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ae354698c3)) (.fork (leaf 0x1d21a432829) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x7a0d416825)) (.fork (leaf 0x13e26c4b88f) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1922a444809) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xd0d9a244)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1a233c4784f)) (.fork (leaf 0x390360680ca18822024) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x610a212422843084)) (.fork (leaf 0x1ba2744d895) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1021e43a839) (leaf 0x13c848))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x11e80c)) (leaf 0x1822c456831)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1be3646b8c7)) (.fork (leaf 0xfe1bc35867) (leaf 0x1348b8))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023c440871)) (.fork (leaf 0x16629c51883) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x12681c)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(prev h 0 2 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1021842e851) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1aa2744c895) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b235c64859)) (.fork (leaf 0x1e61ec39853) (leaf 0x11762744c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1da3ac668cb)) (leaf 0x3b05e0ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1c2344668c9)) (.fork (leaf 0xf21a433849) (leaf 0x1308b0))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x13e25c0f817)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1da3ac6586b)) (.fork (leaf 0x14624c41803) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x121892)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1ca1a432845) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x5702e)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1c237c6789f)) (.fork (leaf 0xf21dc33837) (leaf 0x126e46274))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xbdd742e6)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfa1b43284d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xce12423843) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1c22844f891) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1de33c5786f)) (.fork (leaf 0x19e27c4788b) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xdbdb024a)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 12 4 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1d633c6588b)) (.fork (leaf 0xe619c31843) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfa1d439835) (leaf 0x11f637270))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xb4d62234)) (leaf 0x1de2bc5388f)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e635469893)) (.fork (leaf 0x1d61ec3786b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xda1ac1682b)) (.fork (leaf 0x1be27c4781f) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x15a2744688b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0xd45a1246)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1de37c6788f)) (.fork (leaf 0xce18c23827) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x18620c21803)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d6394718c3)) (.fork (leaf 0x102a03) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x11f80e)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ee35c63897)) (.fork (leaf 0xde19c2782f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x14224446889) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xe0dba24c)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(inc h 1 3 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 13 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ae33c648c7)) (.fork (leaf 0xc217c2d84f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1e634c59873)) (.fork (leaf 0x13625449883) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1e61dc3a873) (leaf 0x11462126a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x17a2ec4e89b)) (leaf 0x10f1a5)))) (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ba2f44e895) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e63ac71863)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13e84c))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0xc7d8830e)) (leaf 0x16a2cc52835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1da3346584d)) (.fork (leaf 0x1ca19431845) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x2023fc778bf)) (.fork (leaf 0x1762744d893) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1c23746689d)) (.fork (leaf 0xf21d432835) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xb7d68236)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e635c69893)) (.fork (leaf 0x1d61ac2582b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xca15422843) (leaf 0xee1cc1b833)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x1da394668ad)) (.fork (leaf 0x19a2b44e88d) (leaf 0x141852))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x124818)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(bitC h 17 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(prev h 6 6 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 2 2 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1b6334658c3)) (.fork (leaf 0xce19431843) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1be36c6985b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1da3ac728e3)) (leaf 0x17e2c4578a7)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1a233448851)) (.fork (leaf 0xf21a432829) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1422741081d)) (.fork (leaf 0x1be2fc5089f) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x15226444809) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x122814)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1de3446788f)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x79072)) (.fork (leaf 0x13a26c4a88d) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1be35c6789f)) (.fork (leaf 0x1ee1dc33837) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xc0d7a2f2)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1be3646b8d3)) (.fork (leaf 0xe21bc3384f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xee1cc33863)) (.fork (leaf 0x16629451883) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x2023c4778b1)) (.fork (leaf 0x19e2bc4780f) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xdd5b324a)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 12 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b232462889)) (.fork (leaf 0x1be17c2781f) (leaf 0x1288a0))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1aa2744a893) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1c23646b859)) (.fork (leaf 0xf61cc31833) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1be35c678c7)) (leaf 0x15a2944682d)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1a233c66851)) (.fork (leaf 0xe21a433829) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xea1541a815)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1de3b47586b)) (.fork (leaf 0x14622c41803) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xcbd9031e)) (leaf 0x17a2ec5989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1ca1d434865) (leaf 0x12c828))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x4f01e)) (.fork (leaf 0x17627c4d88b) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xf21dc39867) (leaf 0x125e44274))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xbcd722e2)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ea3544a855)) (.fork (leaf 0xe21b43284d) (leaf 0x10c611266))) (.fork (.fork (leaf 0x102145) (leaf 0xbe16c2784b)) (.fork (leaf 0x1c22844f899) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1de3ac6786f)) (.fork (leaf 0x19e2bc4888f) (leaf 0x142854))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x12589a)) (leaf 0x1141bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 12 1 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1d636c678cb)) (.fork (leaf 0xd619c31843) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1722844c889) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1c23746d89d)) (.fork (leaf 0xfa1d439865) (leaf 0x11e635270))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x11a804)) (leaf 0x1de2fc578a7)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b635469893)) (.fork (leaf 0x1d61b43582b) (leaf 0x105e04406))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xee19c1b827)) (.fork (leaf 0x17e27c4b81f) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1da3ac728ad)) (.fork (leaf 0x15a2444688b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x123816)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1de33c6388f)) (.fork (leaf 0xee1a433847) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x12620c09803)) (.fork (leaf 0x17a2844e895) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfe1ec3585b) (leaf 0x12de54278))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xc4581300)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1ae34c63897)) (.fork (leaf 0xfe1bc3384f) (leaf 0x11161b268))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1da3345688d)) (.fork (leaf 0x16a2b4528a3) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x16224447889) (leaf 0x145683286))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xe05b924c)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 87 [83, 95, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 13 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x19231c62889)) (.fork (leaf 0x1be17c2d84f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1b235c6a899)) (.fork (leaf 0xf61dc39833) (leaf 0x11562326a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x17a2ec5a8b3)) (leaf 0x1d22a453889)))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1a233c668c9)) (.fork (leaf 0xd219c32849) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xde13c1780f)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ea394628a5)) (.fork (leaf 0x2022043c841) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xc9d8c240)) (leaf 0x1ea2d452895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xda1a432825) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fa3746a89d)) (.fork (leaf 0xfa1d42a835) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xb9d6c236)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b235462895)) (.fork (leaf 0xda1ac3284d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xca15424845) (leaf 0xea1942a845)) (.fork (leaf 0x1822844f89d) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1e23bc678af)) (.fork (leaf 0x13e2444788b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xd8daa248)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 7 3 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 11 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1d63346588b)) (.fork (leaf 0xd619431823) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1722644b889) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1b632c4d85b)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb1d5c2b6)) (leaf 0x1de2c45788f)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ae35469893)) (.fork (leaf 0x1d61b435863) (leaf 0x131832))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x15a29416825)) (.fork (leaf 0x17e27c4d88f) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e23b4758cd)) (.fork (leaf 0x13623445883) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xd1d9c244)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1be33c6584f)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x640a813024043084)) (.fork (leaf 0x13a26c4681d) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fe37c6789f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe214426849) (leaf 0xc2d7e23c)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1be3646b897)) (.fork (leaf 0xde1ac3382f) (leaf 0x110619268))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023f44087d)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ee3d479873)) (.fork (leaf 0x11318f) (leaf 0x1438d6))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xdf5b724c)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 0 4 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b633c668cb)) (.fork (leaf 0x1021842c851) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1f23646b859)) (.fork (leaf 0xe618c29833) (leaf 0x11862926c))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1b235c6a8d3)) (leaf 0x3b0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1c234466891)) (.fork (leaf 0x1d21e434867) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0xba16c0e81b)) (.fork (leaf 0x14227c4d88f) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1d638c6586b)) (.fork (leaf 0x18628c41803) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xcdd94242)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1de344678c7)) (.fork (leaf 0x1ca1b432845) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x5d03a)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfe1dc39837) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xc214427849) (leaf 0x11d88a)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xda1942682d) (leaf 0x10d613424))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xba16c2a853)) (.fork (leaf 0x1422744c821) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1101ef)) (.fork (leaf 0x19e2bc4788b) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xdc5b124a)) (leaf 0x1c631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 8 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 12 5 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d636c6588b)) (.fork (leaf 0x1c61cc33863) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x13e2744d88b) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ba36c6689d)) (.fork (leaf 0xea1cc32835) (leaf 0x139842))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xb5d64234)) (leaf 0x17e2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf61ac3182b) (leaf 0x1328b4))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1622b41882d)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1da3ac6686d)) (.fork (leaf 0x19a2b44688b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xd55a3246)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1de33c4784f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1322240c809)) (.fork (leaf 0x17a2844e81d) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021f42e83d) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xe615429813) (leaf 0xc658523e)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1de1bc3382f) (leaf 0x13583a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ba3544e895)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1a224446889) (leaf 0x146685286))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x12781e)) (leaf 0x3883906a0c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 1 5 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11f21ceca670efe2894505439794ba059c13341d783ae296a1c9c895111e08ba1c8c5c5112a21521c7c5610a490e362b18a5c870f242c1c3438b87ea0f6c1c4c381070608a21b0c36111be0e1e487822e86ff29742b080b304b90df6091812504590dae564879086d328d4512852c86cf22ac457822a86cb29741338ab704c50d8e0598a5c86c3298c46d821f11bd0d7e1bc837504510d6e2b08a5c86b30dfc1be822886ab0d541ad822c86af3bbc77f42ef85de352a1a8c2ef1a910d3e1778d46869b0bbc6a2434b85de350a141c28318c50d261418c60868f0a0c62f4343850631721a0c28318b50aae1558c54867f0aac629433d8556314219dc2ab189d0ce61558c4c85630ac461b4337856230d219ac2b118650cae1588c30864b0ac461743218016309a18bc2d917a10c2e16c8bce86070b645e6430185b22f2a17fc2b3175d0ae615c8b9e85fb0ae45ce42c185822e42174c2c1171d0abe5c082e9055e2dca17dc2e916dd0be652887fe85ef29542f642e394a60b8a028ca4f00a10bd652d874d15fa1d2a179c74f0dfa1c82178c11914ad0bbe69f80011a81074e0e98a5a85db295c08a803102350b9e4c18985045506ce0d9872285931c84579871e856f2e9c5d480ab8c4202ac53142b58c522992158cc2b046e30b2155cc49189605d60ba8a5c851b30e45578c3a8507315c11d8c5884f7194452f4101982e30545538bea81ff2ffc07f8c008017002c6088bff1802061c00582cb05b230440808bc117a22f8c00582d9056630440808c1317ee2fe45f58bdf179e0bb45df418797aa2a945eb410198022ffc5db8a9b1771002e177810105b22f4c1658bc505922ed415c8ba5030e0a0c14682ab056209ec0058efd1df62cd2005c00b168509ee13d8b5085630ad45ad42ab85622da2146c2ab16f10a0e1418b88830f0adc5cb410185b20b2c15982b905822f9c5f48bd517ae2f445e08bc3176e2ee45d88b9f17220404157828d16e22dcc5b68b61030e2d7a080cb8116f62df408082e685df0b6416582b317f62ff45f582eb17c62f445e182ed975e2e9c54a8ba885d72fac5ea8aa117ad0ba61748b5d04622d7a174c28d16c10b9e3558a5685b32f1c11c8bc885970acc1648bb285670b2c16c82b3055e0a345c18b8516fa2dc45b98b6d16c206145af42d985822e4a165c2b917410b2616482c1056e2e52164c2b917450b065c5800317190ae65cc823517350ade14182b3170d0a0e155828316ed0aae15882ab16cd0ac615a82b116b10ad615a82b71df63be459942b780162d0215ac27b169d0ace14182af16e90a0e155828316c90aae15882ab16ad0ac615882b31df23bdc59842b380162cfa158c27b16990abe141828d16c50a0e155828316a90aae15582af1dee3bd459742af80162cf2155c27b16950a361418b53051a0aac7798ef116550aae0058b38851b09ec5a3428385060a3477a8ef316590a360058b3a85072d2413dca531689002e5278b3680130024578800a84eb0024577800a84d30024576800a849f0024575800a849b0024571800a800f0024565800a800b001454180068477001454080068473001453f80068007001453e80068003000453d8002846f000453c8002846b000453b80028463000453a8002845f29545288a6e845b294c5278a6c8457294452a8a6a8453293c5298a68844f291c0054225948a002a111ca3d0015088640c8006843f205c003421d902a001a10dc813000d08264088006840f1f9400142058fbe000a101c7dd000508063ed800a83ff1c4c00341d18e22001a0e7c70f000d0736386800683971bb400141c98dd2000a0e3c6e70005071631c8006838318dc00341bf8c6a001a0dec633000d06ee3188006837318bc00341b78c5a001a0dac62b000d06b630580028353181c00141a58c06001a0d1c601000d06862fe8006833f17dc003419d8bea001a0cdc5f3000d06262d88002830f16bc00141858b5a000a0c1c0070b5600120c0c0070b5200120bfc0070b4e00120bec0070b4a00120bdc0070b4200120bcc0030b3e00020bbc0030b3a00020b2c0030b3600020a7c0030b3200020a5c0030b2e00020a4c0030b2a00020a3c0090b22002a0a2c0090b1e002a09ac0090b16002a090c0090b12002a089c585001104462be8008821f15b400441058ad20022081c41d001103e620c800881e70bcc00240df85de001206ec2ed00090336175800481930b9c00240c785720002062c2b70001030e15a800081830acc00040bf8562000205ec2af000102ee15580088173062400240b7830e0012054c1850009028e0c18004813b0604002409782fe0012048c17d0009023e0a48000811b0324002408b818a0012044c0c30009021e0608004810b02fc0024081817a001203fc0bb000901f605c800480f702dc00240798122000203bc08d000101d6044800080e7021c0004071810a0002037c081000901b603f800480d701f4002404f80f20012026c077000900ce0398004806301c4002402f80de0012016c02d000100ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x297a295c919120d107e2f084f10f92190420f8525836a06f436444978df208aa20fc22f0726201c410888c876f147c01c8037007a000c01580270f6a1494278841f076e1f2432089471296254434c8a6314ca1b3c365837b137a125438e822f0eaa201c2008907123229cc00484968a4b147c0268027004a086c1188a57023e0a8c3da879f0c8e26f41eb4521836e08ba28fc0270052296c28f8025009a086c28d804f053f296c0b981dd053e297c320879e8a3f1ed452f451b94ae0a6c08f4519823e295a15ac22f0fea238a10dc2b50072009c01b803d021600ec001802b137a086c52f447588f6186c3fa8475045e1d3c38f447588f6186c23a451594ae2a6408c44758c2e0ee43fa822b0de208ba10dc3d50f6a11d424a8a6304360eee1ee8adf07b10ad61dd8a5e816b02d415a8a568a0737546f4450193aa20844d2441b9c86093472243f793aa26aa1e9cec90a010eee0138025005600dc01e804d02160eec1ea841f14ae2a6452e425b809e00a401283d3137a296c20d8821134a275c0ec825b14b90f4e1fb8a670af20094015810b07ee299c01c803b006e013401e802700060f4c28a8a5f14ce26f41ea84c308ea06f45318503103e214c1c989bd0f6a125228aca5702322a6452e4513886a1492282c42b0a4d140e1bb83d888eb1ed423d87f50c3611d21e9c3d30776295c54c8a5c88eb125411743f787ee08c401380250052013c026810b08ea140a1fbc027004a00a4027804d02160fdc281ca5702322a6452e444388863b4a280c4431da1135e26b8a6289fb1f4452f44f192da2992270c4250769136e29e852e89b314bc562852489871ed4320869289731ed424a44af90e2219c42944ab8726208442944958e3a074438d43c3837e0f0a23ac9bd104212ac52f87b50c821f444d187a70f0a0b9a1e1c3c3045d0fde24a8a5f0f6a19043e8879e8217042c1fb841c888318f430743f794b6042c0278029004a297c23a81dd156a075a1f9c953127e0f6a1dbc3b7083e254c1ed43d387ee107c52f43c387e60884427421b8c9e207c3498853037a0e4a085c21b02160f0c5338579086a0ed452e43c3937a20844ea89a48217295c085804f0052009452d81d709de106a1daca670ac20f2a10dc04f007200a40138025007a295c05a810b07a600ec0158231078612bc001849504360ed453289690d0e19ac4a38951081a297c3cf879d0f8a1e0c22a84191012207447e84c309310ed64de8a5f0f6a29944b4871b0e3a11ec0e883f307d2201c117861b14c6154416983b5077e0e6a10dc003137a086c25c8a5e8787295c05a810b14ca297c2208a5f001a29941e1804f0052009411884d9137a0f5a26cca5b09de075a220c9bd1042110226bc39f159e0e82261c893080112e65328969137a11ec00187b50e361c740e883f307d2201c117861107ad0fce0df83f2843729944b486870822297c49f821b0e39088e1188a6512d200f401c8579001a103452f83c3137a297c3da800300321c6c38e875103a21d5411144af937a208425589d5134912ae52d81dd156a075a254c7510eaa29ca24fc24f093d128e73c84931cf5127e265848b09c6141224ec7290e39126e75e85531d7d12664458afd1111086e3aa875114ca251c4a5895312a2298c1ed840106f6086c481891d14e61f2c24bc9d91491125652d84ef03ad1226430886d10a511ee4288b19109d11e648e8a7288873b341348ece87a70f4c52b844314be11d63da86410fa21e7a221ca5f07a6295c15a804f005200944b8844314b6077455a81d688e726f441089a48887295c2f0844288ab1e143c1822a8833231c20c421b94ca1d543a78401043608ba222c8931386214a221ca570f92190435e4441846200341e182e71345107e3da86410d21107652f87b50f9219043cf43d3807200ec1e989bd006e02ac027803d005200ac01280270462208420f8443083a1102221c41f006e02ac026803d0056009401383bb15322972220c821137a296c20d82a714be1ed41db83c10f3e268c32382e70392299c1158ae1040a0f844a98850883f0f4c41089bd009e00a4012810b083610764ea89a4883720844de81d713ae26921fbc93f07ed0eee52f87b507751066462822a83bb077452d44179122224c539440f8d222c1434743d387a6297a1eac953127e0f721e9ca5d01560f4c05a8231001a29941ea857914ce0f0c4de857914ce0f5a1eac9bd07aa29940558231001a0f0c1eb43d594ce10d42b083ca843f07141c9822f043e213a111ca6714ca251c4a8840107aa2024403822b045e1e0c0e4879d0f46283c50486630f9623a453982230c750f5653288fd118a08ac3c187a30e561ca41ea4401946e28e453943fd88d62b3c23643cb94ce083c1e543f79296254c531837707b50fce10f822e87d329944828b2511fd0f5e4ea882105ce26aa1eac883163222021e9c3d3153229721e9ca5b009e00a401284ef03ad0ede3da83b687a31e8c52f43cd961a0f321b0c36114c50f3637c822b103a1fc442843cb8a7e14b21e4c9bd13aa0f1e41089a4878b09a42b740b5816a29721e1c8c70c8e1e1430743c18f6a0eba1dec52914cd0eee1db82f107ba19044a98690877320743f78850876f24fc3278690875f171c4de871a8757119c23780a3091e08b21d4ca5b02e613bc0e9421b91fa086c48143a582e6) (ReplayFast.packedGroup 6 0x30045ff818706062ffc2fd80d305822fc45ec83010b420adc17e82e90b5e0bec5b58a8716d9061e5f58bef030e0b02069cbd501a62f5a151ce0305463812306c79d14bd00a652f87b50051182e18883190451182606d80d90451181e52d819702da074a261c5c70985181652d816703c20772301cc990eae326a300c42f0451046e08d8a568b6708c441185df0b6517fe4d38b1b134116be2d78b7e86070c0c604411982323b0a2fec1191d8117ee1818c0a856f0adc5d545a18b422eea2fcca630ff6253446d45f784862ac412345f589ee139c53843fb94c60fec2f9c7fb11c50d766d8835d1b6517be70189111c0917b61af83f107c117ae69282a71a4517a66d888971b65179e1ec8a9f07c51796533899d1415178e3e4879a8bbb1ebc3ce45d382e612122e8c3890a61173e52e826504ba121403f853880d301a42f28a568b8726dc2c945958726165411741db83b6296a2dcca1f143229ca2d8ca251452298c168846689b30f7c56a83d8871f27542b489a086430b442a88466861724344848a7285ff22b4458838f14cd0bae166848f08d50b66168853d08cd0b2e4568a62856729741358264856313d40c884c8854f297c15882a70f9a296a158c7d114ad0aae26c8a66851b058408f4283875a244453140ff846216ca07ec48d07f9002e14685b105060aac15c8c4705620c2c17f800b05660b2c16c8c27182a30a45ea82eb01fa2f5c60b8661175103f65d78bc301fe2f5c5ea8c17182a2edc5dc80fd0d3a295a07fcbd1177e2f3c5f28bf701fe303217fc2ff17be0c840808bf286170c84080830b17ee303c0058c288b633194637428d990632042d88c71051916c615c8c43067e0d2419bcc6518d90ae619b85b10606303c15c830b17f116c6612830318122ffc6008c23182e2aa460a430385722fd45f982eb05830abc5ed42b9855e0bfc5f042af860616c42dc82b9058216bc15745b9856e2eb22d8c5a1177916be2d78a5716f617945be45af96f601a45be45ad9a62001c69945ab9ad600146b645a99af220946bd44f189e2295c71b84131c7113c671b84f11c71150674989bf1d29046608c8ebf0a823af208cc11914cd169e76f82751dc10c5e77380091dd10c2e17f8be5062e16841658bc085ff0c2c2d382b705fd169e2d08bbe8b4b29946ae880d1abd097612e8a5c8b47108c1d541d794b6079402d81d68b432edc05a8bb88b3f305460b86e10dbe08ba2cecdab1b7e37046d88db31b4a2b746cd459b885a0b1c23845998ff2238a2cbc5c10e4516563fa88588b27269c58e89a28b2318fc2dd85b28b1f22ec30b860e8927109424984808b1b296c3a381cd034a08ba0e2ca630b162c8447041bb94ae06ec0e286be8b17236453141cd94b601340e687468b13299c5048b21141d099e1338a5c8b0b023404482408b0725ec4be822a8aff295c36084fd0afb1b34117456f84160834114456d84da0564123404786fa08b402380fa8ad708340494569906a20ec115456381a2295a034c5e700d2296a29dc4d1085a119a29cc48f092208b2290c4f114ad13f652b86c1036e1af224dc8db14c511d6137822c883b0a443ce425b936a20a44d1411f84822a44122410b82b60ff2026c74514b500e630b8690806f1db43b48a7280571dac3b88a728053297c3c1879c804f0ea452e4025805200940278027083a297c3da86410f3e13f42924027806e00ac01c823104b6009c5338579137a297c3da87cd07821e7c3d181c70c8e08ac41489a513a9009e52b804d004a009c178810b023d096e0268025004e296c12d851b14b90a7e413822a806f00dc14f81b594be1ed40da429f806e013c014802514be1ed414f8a5c82333af475f849b144e298a01bc027004a013401b811d14ae046454c8a5c806f26f401b441f8e962be43a4403d8f6a1e7201bc0370f6a297a01bc03d036a00da151c921123608ba111c8291306268a0daca5f0c821f243cf403d807a1ed452f403d806e013c0148025053e297201dc551073500de0138025007a013401c810b08ea296c01b874f14be1ed438e403794ba00ec01c8231004e0094001803d009a00dc085847514b6140452b811f0546297c3da841f0e3a1e7c3d187510eaa115440e841314ca2024462849911220e4c0da8a65005625443358223080214e20dac521036a1a3a29cc1bb120d11d628d8a5c881f0e4c42a43d5920229921e1c39310a500ae1e1802a8437327c65a420399d209cc675402b806e00f40138025009a086c101811d005600ec1ea80390a72103c0018231137a11d453183bb092a14ea1e1c027004a013410d8203023a013c0148a5d0a720a7a1dbc9071606240208ec11d14ad080e1db856314b906d61e18a6508f625a43f48203036a08ba290ca6508f6087c4b485208ac71384533455391c6298a2a4c42b079514863f485210405136e21284da8a77207c32188530d261b2c1c9420394ca20241018904843f0f0c10f868e876f0edc52e452b8a8e0912292ca5b03ba2ad40eb451f882e214a255c6f90ddd107e2068a5687af3a9c1278ea8876f009c01c85390a3e086c01d804d007a00ac0128231076e000c1eb8a5f137a125438e87510eaa178427887c90c8214941178a65100e107c4ec84ab128e25441f9840114e6232429543d794ae047c1518a5f0f3e191c4de83d6876f0edc52f45398f6a))) (q (ReplayFast.packedGroup 6 0x1e7e06a80d704511e763d787a684c7098455982628f37086410b87288f331e3422a4797842a084c39447938b7a03fa3c7c193045116364408885041216323c6c5bf01fd1e2e214842704511e1e114856f0ed910fe4c3843f14cd1dd60a9877182de19823b6c153031a19823b5c9d513411da63d787a68ecb08a42b7814c8ec70a9c3424761936e26aa300c30701ae0102216c42d0c011d7e14a829d14e11d760af84df05a20c8457284648eb71f1c3d5869e8eb30b0c15d4755807e035c0c7803489b7136c53347518432085c114474d858e0aea3a5c2a705811d260b68660887710f421d82288e8f07840f2822c8e8b029c1cd473b937a164a39ac53d0a611cce5338a2112f218ba020c041033200d2397c6530c551ca618d831d04511c4e4bf898104551c464bf870f90121a2a386ca5f0f5e18d2385ce5d1cdd0d367298e2f06991b1e7048e1a8d8b37746fc46c39bba37ca360cdb71b991afe6c58da08b5b362c6d345a98b5a16a2309ccef1a0517c66778d088bbb330c66c45af9986337a2bdc57b19690c961928c908b4b31dc648434b864a322a19dcc7719150bf62d282fd06760d2c6aa45a58b4a363217ec5a705fa1b1c68d45a78b4e1b1468245a78b4e1b0c67845a78b4e1b0466d45a78b4e1afc66245a78af6184c65b457b868216bc6504341864a0d04646432586720c9463c454194be1772255ca5f0f92195c3cd4441918e185411a87810c4e11021ebc23713021e0c255433f92e617c2154ca410ee9014e154805285af15ec16b42af855e0cfa174c2af180a0ba42d38c1c86730abc19c8541180d04661eb81188b5716ac08c47079cee3a12382ce771d051c0e73a8e828deb396473446f19cb2399a377ce2706a11bb66ff8e168dd7380470a46e99bfe3852373cdd51bd51b966d68dc28dc736bc6e146df9b5e371236dc3471b2d0bbe68782ee8db3344417746d799ca33ea36acce719f91b2665e8cce8017002c6564349801632aa19fcc0506710abe19f82af17b90cfe5ec8bf0862f3b5c18b43379dae3b6a069c0d319290bee0698c928017034c0058c9685730bec63d40d38d920cdc1a4833f01a60ae462246c985f631fa2fec2fb18f90c5e76c831688873b2c22141199d7204622f5ceb50bf90f5e74883d68b573a3c1eb45a19d1a1682278ce8b0b410d4671a8350869f38cc1a7441b9c62106c2788e3c8837106c72443479ab60d1a1a1cd5906850cf66ab833c8b53354c19d45a5869616a42d58d510b4a35822d5c5ab1add16a62d48d7c85df3484177432b9a3e0caa180cd1d060116b668c82fc86971b1c1a585ad1a2e17ac69345ad8b5a34d2363cd010d8b33b4361ccd70d83330435fccb30c2732742d7cc8906830c9463a433998360ba2192c5a70b5e0d0419c8c3d18320c922d7cc6518cd169e601854197b22fb215bcb6d056d0d5e5b582b6862f0d5c18b85a71dc90c5e18b8eec86af0d5c2a085a71dc5150618b8eea87af0f5c75285411d350f5e1eb8eae8b43168475185411d3116861eb8eac86a30d442788e4086a3106c726434f869e13c471f434f8836392a1a6c34d09e238ea1a6c41b1c8d0d1e1a3834d0b4a35a21a6c5ab1aed0d1e2d48d8486870d0c1a385a51acd0d1e2d58d74868716a46c1433d867a0d0c2d28d64868716ac6b9433d8b52360219dc33b067a16946b1433d8b5635c219dc5a91afd0bbe177833b0bd634ba19dc5ad1a790cae1a8832b0bd634b2195c5ad1a750c061a783010bd634aa180c5ad1a710bf61a682fd0bd634a217ec5ad1a6d0bee17d834701a6310419e42fb98ca31aa174c2e906860cec1958c3e85d3319463442b78602168415b82fd05d20bec2d7460f92d229922c8c5690456176c2c8456b846a02cc2b5414d846e065c0b6814c87f70fc45318a2107f5148611a86130c1d09d613a8a42878f26f41e344138d7e104c29046bf92460f7a35ec237085205540a645978ea6165a35dc9b70e061c822d8ca230b61163e11a858e8d7308c42c846b5846e12aa355c2350ad5042e248810a8ac725744b489670ac60f82004c009149100e632380388d4328ec1d28a5c8b0f15e44d2452d854e1f52279c4f30012102c2bb858683171a4c57f869882b708ec248816903c2056c0c5452994ce14b457085288a2b145408e469f8f3e297a065c23901951a763a38a5a8d2f14b4533452f8a5e299a346c74b14b50e6e1cd8a628d1700043f3468784d228fa2c0c2750b011a163d08a5e8d031e7452f463b847218ea33fc8e114c519f64828a648cef23fc5324675920e2992335c8dd14c50aee00082ba8cd3237c531424d849a25da330c23702990e661cc8a62873f0e7c53143a38746298a210c24d08410e861d08a62812708d40494035846200d20ecc1d914b5196611d818a83ab075452d40838006020a32ac2370ddd09861308a5c84c7098c52e425f84be2972156c007055909961328a5c8ca309d452146459206299231ec8fd14c918e65078a668c6f282453346358f46297a319ca1114cd18c65068a668c5f282c5334117822e295a08ac11514ad149e2938a668c5b1b0c52b462b846a183a314c6bd14ad18863628a568c231afc52b45fb8f4a297a19ac6c114ad0c0e3cf8a5e85831e6c52f41878012161a069c33501a6307c0808c15182e30843698c01180a2fbc1608bd504f62f5a069c5fb0606) (q (ReplayFast.packedGroup 6 0x1fc12146d39c1a106e47d8e1f0835098e010801914ba11d40588262826304c43698a56931f02240468242810b0214045824290e71d4c439498983e60ab2412c021003e006423a88248763380c1d88e04930f305c60a8131119a295a4c0c085130121f643e8d9a905b160c3f9868a8d8f36c456e8db2869b1b1c1a6429f905a0a7a4c0c08b048125fe2f0888492ef0fb4531497594be0b0458386348faf12440b5848082870d9c3eb413f8fd204fc0a1853892e7171c3e1871a92e314e44b7c23f010e09124b6ccdd19e5232e2e388ca8493154405382488fa701140f281c280131f4c004482586fa209223ac26d08e925a61bb85430a61037623e80dd0909258e4e689d3061523065338561041e14a245ec8bd118208aa4afc551059e168a0e0c4cd03810cbe161832e92b3177c4aac5bb01fd254647c8e62929f186c117494589de11f24a0c4ef090924ee32f865d045524d608a8a9d022d24ce05a863c8ee3065c3b8492f807a297a495c92b14bd017602e8514925b1ec430f869092571ebc340491d923a296a494c05b03b9098652e826515320982493c60f0ce9249652d81d91516076a491c289047d0a464de89aa809f0a4411f402f809e00bc0ec49218536297248fc0cd0459247602d891b8536074a48cc2f100fa045248bc5e91b75244e2b085670c71241e1f8837b0fcd139626584e48afb1b2c2be409d847e02741214905824e04a453849038e0226dc38d450594ce14f42824901899e0c8247fc08b010a08f247ec53f10e9229e1af880290c3195c2ed878c8ddf298c51288988db70b4c1a4868a8bab298c2ea866a8bfb297c327860c8bf719042fd45cb914e1bba1a6c5cb114e0d3220dc8a7083516a643085fc85fb204c2d442b790c2204c15b82fd1b4d0cf6409833c8687204c1a146c990261b6a17dc86105f50ae643082b8864b0adc430832481a72184069434b856e21841a545a790c20adc2d3434190c20adc1a0433990c20adc19c410190c20adc08045ab80161b221abc3570b5504661ab81188b430d5c2d044f186ae13c237ac5cb0de91bc62e586f0869f229c1a74351914e38a41a848fb8b96395247cc5cb1cad23de323864b04551ff64a8865085a71ff41698a6291e715942758411054215dc0c348ef8c8e192c17348ed82e2198246fc7b111bd23ae1168539059e11a22f1c5e314bd239e1168539059a11a2472c17304c9236e531822b11b61fbc24d48e3840633da467c9ad136629ca2cbc5970b821d4c46748e1898e3a1a46fc7c90f4d23763358b130cd1236e45c88bb04552366277816f03a5235e52b80d10235234e39188cf961a1c720eec1d5157a0772170c2e10ce90c16182830904510e6653180a70aa20e62466cc170da63052465c7bf0e3515ee15b88610682086c2bd8603190d230e4bc8632916f2574498484d909a2992123c0a104de091a459c17303b521262a88848914b297c18186350cae1152451c35d1b4a361c6c74815888617ac1e988a486932074411822a801721841a48815190a1fb4451800a902b0bec00547ed90d231c22e5ce4f087e39421abce9f0fda223a15bc2b70b960d5a409c813102a298a453ce2d12a638aa452cedd062d228e15c80d28fa31f4453148a189da1322110c5d90f19082610482210cf9016602c8025006913fe27f84ef13492276031889c913f08ac37b81a0913b00fc01a489b8d9e1b44539489994c61ff430f849a8bab2bfc2a9457f94ae08bc2ea857e80af009402b8034912713bc264411188d2119c08887e8911f275452d488d8b8e26f424a488b937209d2443c2c711051c264ea85e111010876429821d10a11bce11587090de5220e16f82ba90eb158429846118e9e1bf41798af70e45025605780948383132c53841b983720704308484194722102439c74f045d2126053884890e339b473e486f993207dc64d42e98c06321c19d42af8a961602080c2af02020ba222ec45d090921b66c78da48ecf32643b38c9a90d7105c3ee4869993207a464d47db912a1f6a430cc3b02c230e2379c2e70de521761c383fa876f0edc532448189022b4424248578dfa1d9c390484d921e1894322484b9cbe39b216aca630ffa293c16a40f181e217da424c15f047d211e29f85308fcb22543f24845930620ca421c15f08d921064e88008907326f44d141bf8aa606fc24d48338fde1a2a418c4ff14b509de12f8485091a14e4245827714e1209e18a830f0451209605880ca9037221458b8886903317544424501937a140240bc05b03a920566a682d31a9d204e6a687fd1a9d1fa624687e890231fec4ca480f8caa08aa379c22b0de61952405cdfb1c21025604a8092900f103452b475580ca1d52402c393045e201c445480387e20f6a0d0c71b03421c823ffcb0b0e391fde20685e685070a0c11647ed9d3a13fc74f47e9891629c23f3c3df15ae0f6a3f0ccc719b91f6e3ed8b170fc11f962e287de8fc726f442947e18bae275444347df937a1f764298b1310a91f6e2eb89d511091f5e30c862a89d3122c27484848fab000411546158c2a18aa0d2c5c510a6069438e42b594c60d841c3861d05691f461c3822f0fea19fa316ca570d96189431647cd8a86149a158c4d105611ef653187fb1466126a3dcc5c7138e21423d2c6270c55139627284c88f47252c2e3861f0f7e1a423d0c7b50f4d) (ReplayFast.packedGroup 6 0x1ef630f87bc95bf252c3fd885095bb26d441089aa8c5b22a43164ad984d6099a56bc7fb09352b560a98a0c954f159c2b08632951320f44b089308b6b16d4115481382d61962373c99f0c5d01560af86e6804b009402a464d905619322f5c5db0f250f4e2f583d28a67299c29985590d2d1b9e2aa8a2108cd1b063e186808af72a9c544857a86f70dec36042b7954e2a2440982b68d330dec373450386f6140a192ca8906490d2e544834a8b4f2a2455385a686832a241a041019512040210dcaa7043516ae55385aa80172a9c0058cbd19a1110e34c844287a71a641e94ad386f63742568caa719752b3e5538cb895970dec6e94ac98aaa14fc3174ac792b20b9a1fbc9b512f220841fb47bd92961ef2316c8370c592b1611b838880ab015401a452f94ce14bc56385269583295c20683d895470f6c1f1caa307c52af605881169577010c5294ab582be14fc233412d852e04b408d470992ce1c220b1c1630cc12ace30483d88c5b24f432788b68aff295c32089670c5a15fa40ac699023220522c6c9b7134513f62f084fd0b1917c62f883009563299c51189e09497055c5254aaf936a25e44d140b9817208b2554c15f14951b1e6cd86c68d333b144e98ec686f7371c1bd8dc714ca22c46e4437b94c60dec6e446958d2a2bd434c480784f6190440383ba8e9305543a44aa7995e084465848e394ba335467088e2954b299c29e83770a4d08461088a5c8a0b299c2bc83770a092a862378ab108d52a7e23a85f680d701ac116478f92a239c20cac1950f1d2a7630982fc88cb0b442324a9b997e080c663896c848f057c1448246952f0f8456d83de952b22b45324a93881a03441ee4a8f881a03441f04a7f8c9e29fa4bbc8c9117e22b44bb83e0951b055c0a64a8b88ea099a19cc33915132f5413d8bd6950f276c6d4458b94c6252c30f858a950b14f42158505158e14ba421c4d110852a0e414882f04552a060af8902929b1ddc3bc822a86730ce408088cd1801154e53183dd07b22534464855294ff1ed41814a7d88aa297a53dc19703320e2253cc40707d60f7253bc19503260e22326c5df0c9929d611682cf07551936326879294df297c3d8860c94db297c3bd860c94d70c046798d06815302a41164a598836397a1d1ca590c6d0b6621282d881130e6c04483a294d305c435e430190260c0217ec81305f90cae409832a8db3204c36c42ef90260bba530c55102be1194572846694b32c44319469d8f921a7252ac42d099e1322529c0db00c200d2528c25704a217da2ecc0690bb2074a527c15d092211b2526c5ef1bdd292e2a8823e949332643b78c9a839b296c2f087c903991c863918af70e41291e0be81810fa129163d587b714e5253e4a78a62948700141174a41814203ea051c0a308dd18a63138628929f253c1b04825814220923fcca6312161fe251fc173128928f6138826b14e128ee00b8011071128d641883a48c4702c44c845218c4614824e6ca5d04da05ac13047a98f521f1431a4781935e27344d5477f8efe1e0411548719cbe21c2256c831095a269a518c4fb074928be2aa853d0c71204e68a87c31a25034e40980d31456323a069c0d3194d28ae64c8c9b190e2b046424a298c961e4a513c377100502ee11f80bb0481283e3208a568a0f15542838638941b082c21c88ec9207029c144877d847e0b6e561823c85770b6c15d45138ef61df452e8a670ac20ddc2bc851291871ebc48147cd942a230a1d2c56107490d6653383590f9922760ca889c8a9315245334a0b94b606440e94a098ca6195c11549f783ce078c53849f58c2e18aa4f8ca650c7a2c7c33b498f8c1e25741f148fb845a11d40528085810a263c47d80ca806300c403581d493d7103441383ba93d319043d3491593aa26aa23cc91508f126ee3a786ff0e4120364068a649193232453247f98ff2175247cc1bd137509fe674827f19d50e8653183a1152e0e8a36ac6d519aa3382349c939116a24c20dec693037a1a4237ac6530cae0b9a378c27b0d0109de13b8a5c86a30d4437a433d86a21bc2180c30106790bee17d8ca69027034c65446f591f21bd21a3c8f91cc90d0e1a18813068e36624eec3431b29276e1a18d92869f38941a741b38b9206ca4e9c56714b920c64ed8830938b00544e2482d82ee20b20a1c165028525c6225844f12e11b6e0bc89830db5237e32088de910f0c3c1ba88868e8b298c2a887448013274c00445fb94be1f242fd496594ba159c47248c39186299a44ec0cf113923660cb88d8908b20a442246cf8c821f1c367833491bb133c4df85928e23231438847758ef21864397475b831a1dd2186c75b14bd010618680408ba715842e94311862227722d9c5bf0b651dc621c87709083237453141dd83ba296a41fc96510810be616982f88b4b16a42d2411b94ae02c408d483d907e20f411549e7937a08724f2ca250c61278e21b8439045127863bd862e93bf288453349dd886e220a4ecce23069d0e7653389850739275e2f0804c939f019401a49c58876220a4e1c9bd0b8e21424e0c979144218ca4ddc21d045d26b64568a66935316ec48146558df6195208ec063023910ce5188650886310c421982288b6b16d407f499b881a0f923dcc7fb0f71265652b811b151604722e5c5cb0de10ec61d88a650bde298a4c8ca5702362a3428c48fb80f6)))) (q (q (ReplayFast.packedGroup 6 0x3cc0648b949737252c2e382d3137a11ea50eca1d0ca12e665338a65115a2d3a05fc40714f2179c05f879e96ff252c5bf49c19382299a5cbca71147a0a1c12144f38aca0a742794b9582e6120a5c9caad02290276075809c97231ed4320869e86ab08b41aa805f06a52e0614d83a89463203451846878d0e29ca33fc2b5070e19fa140c1991701024604880b7124909f6140827d04591d6e52e829b1711084e109875a85d30ba43f68b26884304a42104b8f82d225023fbc16903de077201bc0370e390b9618987f685af0b5c172483d907a24c25c6c40b07b9021605080849717176c3c64b8994ba15840b9825c91cb29742b088e4970f083c52e496d998e25b418042e98b4a2c9c1748ace95fb295c06f8afc95df065c109816f15dd037e06480df06a5188e52b81230c452e160b4849109012df61368b7c970729740b982650752017c23a4abb94ae06640cb82290c122aea226c42b08992ace2068ab2889b15e418984f5170629ec22684c8970729742bc820f0a7e21d2226ca5d09ea11342e94a55858a29545c0c19704512dfe2e389bd150621425bec15d023d1806032860083d707ac0f8822c96f71dec3d789a096f322b453246fb94661bec32a861f0f6205d41b582649613295c091811a93431a045848634894f1ec41f1c64f0d010cae679832a8273056c1164137982e305409b8138865b10fc4d04139930e129c09c431f96c20c7c19683e296c30c7c19683da8cb3276c5b0427984f2196258fcaa314ad24b6325892c8b172c7c2c54b779b7e1a625bacd9b0bd20dea5b9c3f515450f7e1f5840907bd2dc61f587e896df252c2de847a8db32dbc4a7430f861e1b625b7c7f50ba91ece47b8a6e88e313440af855108e115663d98634866f15342ac4317866e0c5a58bc645162e0f525a7c65b169d0e2e020838a92d3083c4b441398272305a57fc5df1451187630e8afe933703444cd4b6d93ba36a25b5c393100a175c40d493d8c3624f25b4c1bd045d2b560c98ad48bfb297c3bd87b10bf92d9e30b849a925b252c2de892c8e1f25ec3874b658f6217ea5b1c10106752d866d48b5f9b7e2b42582cded0d8516b66c385ac8fe7202442241cb9bfa3842026ca5b0f921c242f08809009a072c3f945ad8b5a2ce42f44b03884a14fc4604b018ef623bc537423394ba158410788c10466098232ec65d16b90dfe10c837e959704b43f448838a86230233fcb010cfd0dc6487867c86db28f41b8836c86ff297414d837e8db30e04441463b845e0e1c31d45eb904618fc2f543438db20d0a177c2ef06851b2636c86c888870bbc364433788860cda34ccacb0d312b5e5658de695a32b2c6f242fb85f62b42069c0d315a10cae686832a959f329456745538776154a3f9cb0514bd1dfe13d87f28de71dfc3794a8584221a02523cad714c520b65818a5e837f06fc531470f91561c3a29ac53514cd201e32788068d3b2a1453341838306291a0a7c69d14b505260a7882c828705240a149c58022271236dc1770db5257e010801d12bd2366211819109a2224a29bc5710a6d1ef63de8a62895b26fc25641b382c206ca443c427110d218641188609173236452d484591722112367c6cf14ad0b8e40682e28107011409281e500b6020a5aec939116d2d6e52b890511ad017652b812500b92d66059822896af0a9c1784b558a7e149a55ece111bda37ea2dac8f7033a16d255dc0b3022910c6218830986122aea2b5c09f0ad52aee0c78aba894f129c252822c8e930a9c4ba413194ae04c455e4431870610c203fc25d00fe0992218c38908621d222f8ccf30be104b60968a5686db0db423a4b539bda37da5a8c53f0862149a5a7c961161510ce4a589b908652a26218852e927b243c33f47c1843616ba219c7c10865190e49e864315112b4e6de8ad2955b0a9c31a47fd93721f043fe49f5982e04dc60a47c788de2ab423446858f8e1a1229bc4dd0a6e0fe4149858082771ec447b86808273305409c813a910b27d41154613882e221217ec61305f91d260c68748969b0a6c08a4b4b868e39c217bc06905ed184e5918612922f2b4c48b4b499b4a2ce259dc9a7134a26fc59d4b4784f60b025a2c15f09ba15342334b43828204fa5a0c2e70bfd0ace52e829505652cfe685832a967b10ec1554b2799462b3a4d3c9a5164e26822c1c583134d2cee2128ab4967336ec569436d86da28f259bc213042a08a259ac29505592cce6f08df696632b0c12f4b2f84822aac1214b2d84363322595c7c913ad2c8e10d85dc964336446d24b1d9bee2c6e6dd8ad31bc12b5e5108ad6963337dc36943019a0e0c0209dc13b14e12c562a68a70962314fc0af84df0862119a2d3c5a705f906fe3fd8a21037d2c364bc876080830184067804081ff282411585db01fd1d2610b87489313262438f4b0b927220ac4984b0594122c0a3bac6270ee92c0e3e485e3161e0c0a2acc3f90b0114d62ac85350d2d0dee35f837a95ff243c4204935926a295a4f0ca67144a278257ec37d0a292bee54189aa95f3299c1bb8a8495ef183c33e41a182c20682579ca5f0ef61a02578c0b104592bbe0ab86608d9b1704366818a95db1644115429190420a422c8c2310b212bae2e389bd09292ba652f894d14dd15f62be818a95cf1d4c2e0871c9583084434047f38c82193c560470f8fe61c3a571c5a11029) (q (ReplayFast.packedGroup 6 0xd7426480510af20d74075805f071a295c1728a930a7e0fac52b80d1081a019c27a842b0af213242668aef0712016452980e705e2265414c82a50fd204440e0815d0aae121c16e822d04fa0f12028c7b50b8e0144267894b0f6a171c4df85790856130c039864105661a8c3538a850fea29744278a6505fe0822028c94b14ae103427a842b0af2132426684cf05620c3c5778ab30c1216741bb841d07ba01645298103080601440298404883b295c0338aad05e10f8e28a820f151a039c3218388878b02041e2438d871a1ebc4d0438d80be10ac187838d09ea15e41ae84c915de10745c3879f07c60e2402c89710ba629721f1c53f0af210ac43a8a5c871b0e343d789a0871b0e3429f857904f629e427a842b06ba132426684e507c6148c52e84f3147a0ebc2e943e3885615e41da8a5c875f113c08f43979042147a1c6c5790a7e10ac1c6820f14b90e3643a8a5c86bb10ac2bc8a7b0a7e2e1c43a8a5c81d715e40758701085626dc15888ca856f268452b40eb8af203ac21584f5056e03ac4bc835c856f13244cf84cf056d03ae4db857901d50d8e3da83e281d7180452b80670a7e10ac1c680eb116a1ed41b1882b135618d41538741004d03ae21582b109ea181c26484cf0f6a0ebc52b840d1442019c549839701a218d40758b56871b180434585d486c72884509838d0c6a1a4c153853114760a041b18b888d27083c52e468b885613d41ae84c9099e20ac15b435d8856017c0cc8a7b06b9190e06780348bab10ac15884f50f6a190c52b840d00ce2a4c0688635054e0bc407585d514b9190e30384c9099e0ebe15b894b0b8e0ebc414882f0072125a303ca7b0efe00f2300c7b513410e5e5bc8a130a7e10ac27a8a650d420e3452e82dd05be2e1410d820f10ea1e7c0428397071117664548b4e8bab14fc21580650a5d16761c48ab28afb05cc52e45678c5e18cc10889648a6b084449744d986c6097222cc4550c5d114e28186e886b32cdc1ac444d854a061a21cc1910e8e077a205c89d04510d563db8354872f29ec02c435d94ce2714174434f8536181a19ec85703a90a5615c8b27052a323a194c7c3173d0c9e3a9871e8647289415a4037921a00da174cb3716a90ade4a587b8856719043da8495056503863f78a310d15019627a831314f6132426684e5070214fc158821b041e0f2c29a855f07121e7c032803514f2172451e875f03822e5c14680e113110ace3da857c80bf0c4c02f4295836a321a042c475010a08b210dc20b151902be114856f151901de4a585c708f501d63da80be80e71ed44f4407182e6250202fc42317360b1456682cd0f6a29742268a6714ca0a54193844d14ca297403982951cb62e6c1688dd7059a2fac19c85a90f6a299c45682d30c821b3404b89a104221dec3c18785197e335467f8303036a321c64782e915360c0410d844d14ce1ed45cd8acd14ca26843bd8a5d052a155452789ed04222a343c28783012e0b1416688ad036a0a7c0578191058a2a3414f8a6502e60b3427a8643098a01c423a805f03ba07dc2e3832280e30d9405a807100ee01d412084d908b2183c1598b94843717541c384a30ece321c1018cd506ba299c53288ad1bda3ac427a8e6b02e6086c638819114162e0c03482b7154d0c9e19382110f0a2a3452b829b14ce2994456833d04da293c1cb89650aaa02cc319832904510cf60b9806a864f299c4568173067a05cc2aa8a4f064e1a0219ec6310ace2e141938680865308c4173406b94ae0a6c03384f5081a1824035432794ae0a6c03384f504f61034035cabb05e2246403581de856f0b9c4cf86b8843717bc5f583390b52034c6658ce119ee002c36b8b3f0686277437185030dd2233419d821b0bba2a746c8859d15a237ec708833d064e38346fb8de116720adc5ff894b0d52130a193c34f12a239c43838e7f102a168473e86431cda386452c40af8752017c23a822d015e0d92191c9bd0e390ace40689f0853f0a04114806507510a5653388ad08b605cc4a089d3138102fe47b8680816f07bc1164097854e2e4203cc29515b101ce5cd8a5d0646025c211844d14ce01cc5328b7b173618041938a5d02e622b427a82c50ade2a34114879f046a1ed44d08783053e02dc2268a6714ca01cc5cd8b7b058a180452e856f151a08a411a83270f3e026c3da89a10f060a7c27a855513da2df403c83e100ee02fc4068328816f0acc1f08077016e176455340b784ba0a9c5c8409794ae010452b829b00ce05cc27a80d1081a24d457e8353016602f4140822903be10e405b8097128209640a6435592922872159c09b0aee15cc0b984f50c1e101c1df86ab016a0acc4e9807913e2114c4068b948567120415987e886531e0c541884508aa28245c540bf81e62e541aa845904de26042c280ca80f3026c0b9860f077e1aac05a89f1101a2e544a2845904a6047a039c423089a29745cc8b9b14ce1804193832909ea224c0cb80bf058a29543cf82350fce0f7403c80730c1e102c3da89a10ef61e0c541869308b2122c2468453017629c4147823e8d2726843c18173172a250440689d3108a27c450487990d66229214fc65b12c20a7a01bc909070e171401b429f853e1a4a4f2ca670ef6279216bc5db0f310b5616b82d48bb31314173899f13061bd43c688a5054e17625cfc2db009d2e763cf83e081e7) (ReplayFast.packedGroup 6 0x296c01784ef118a29740b9832f021e295c43084190df20f020d5c1ab1d0e108c531855114b626f44108a6307821ed42e3888d02c21c7415281ef11d608e4207808883571ed40e181aa821f22fc4648e87021e01a415781d2865f1ed40e141ab83b6131447081ab163d0abe26288e1154506ae4d0886108a905662ad825e821f0f0432186f9083100be52e8a5b02e600bc4628a5d14b61f0c0e18e87032222fc464832f021e190c2f5806914ae074c25e84bb1545043e0d58e8709a222b4531855115560a2c3e18191118a297445f88c90832115411b82af134209ec52b8a970ad60e341de82c70b36043c1d0402f9d0e29744568a630aa2057c141815f09a2296c0c8817309de00bc0ad8158865f3a1c52d819103b612f425d88d883870a9c14d88a514ad056e136815a805f296c0f2802f03850afe0af855105b62aa2141c26f057d0566211822d0a720b3c238413f8af215844b440499c0a0ec41414043918a22b4464804314ae01240ac8a6305a20fb452f8551073602ac3da8a5f027e22920acc0430832295c52f8641005104fe31f86430d4a1a52024ca6305a20fb43a24043917e3a1c18388c9115a298c1f68aa314be13040ac88bf115a298c1f68551119225e44628e87060e2a8c52f84c5097613042bc8a5d164a010c10889750c720a9c4c68993021a01244ba8a5f0f6a01d41eb85c7027d05665318e87120205840af83c0827f1c9c392410d8f6a171c38d404994c60fb452d81d7061205642b782c30eb20e84044891e8087231c46288bf1d0e0c1c46488ad14c60fb45518a5f098a12cc26085730aee29740218e8714be131452e827b06ca00a2021c9770ad601241b683651d0e0c1c53183ed046e1ed44db86f9021a1724021871a821b3a1c18383ed065e0fdc1c68a5a8093043409f404394c6010c024822908ea0b0c3ac80cd07410d96115813f00d2190a09fce8707ee2e0452d410d821a041c1b2413d827e2d0c09e85388d471bdc465469394ae10340338918881f0b4c20744af8c961e4c2de84ae8d1f08dc45c822b11ee01a43c9468b88461fa41fe45818ae61602120c0a504810afe052823c85770afc15d468795ea2152152c1e50549190e4178a2888d30b1c234460b94be1ec44a689a08067076c01981d28c0f0c0c58782c083ab2ae40ea460187e22a3a2c6c9790b19165e3da85968bb32a2c52e45d58aaa150c31c45d194be1904537455f8bde3762081c10304590af615e82ba8aaf08b416683aa8a77297c3bd870c8a670b9c4de89148a5308b429c8b8e8a4f24cc28c451f9c1e106a1b9c29b0c450dbe3e1824286db09b4137836d06de0dcc11644f3837a0e4a266ca5b0e8e08b40b48924881701a444041678c16102a0acc1e102ce076a042c28908ea02140ac811e8987057c29d41318262299a1a7ca5b09ea019c1a743ff87fe0a3a0f7c75703de296a252c7c304221a02250ca5704521824031891888d714e4227c22d08ea204a07fc56901fd112e304856a880b171c4e3872488070fc44cd43e394b6076c06e8746878b295c0598b4c877b104420489f6871b08a43948a5287030184114435d929600e21a9c4230a72210a19bc653058102be21680ae861f361c5ba42d78c36028a05bcc991936180c52d886f016d099652e82290ade05c413242b184221dec59742af8f061b02152c1f70e390a663dd8a1b11150a3e26e82ae84fb16e434342098626201a103c27b0d3d0726406847c82932a0c0a4822a80a30c4c02841318ac20ef2081c53905ba121a051c94b0b8e1a3a037c15d092211a2035ca671442028a02fc2e7052101460e487b5020601ac2e3818b0f6a295c206805114ce248403384f508461a0452e805f026205cc10d860900020b7c22a8b9506a616cc29c806f03a907260818a5701a2108c02f8a5c838f207c5ae412796fa0212081c05114ce040c532806b0f0a1e0c54187f305ae1152081c7b5134103de2668573051e0cda035c42300d503c60af892281d703dc078406d82ba08f2035c27b0c82297402fca57081a019c14d8115016601445338a65115a246428a821b00be13d40b9806d05be0b7455d829f00d6077c0ae8b8509221d5c07589d3138211aa036cb9506a601b429c40eb937e13443da80e78b8e1c72070c94b0b8e039c3f780e081cf1ed447b81c90e350386103885081471c4c317405392a62a8a028c0530f6a014421584f50af20ac4051842b0af214fc02882110332065c53d85d10a4e27e45038a05154e2972051c4c9137e133c2e3894b15d60f0401c81c716fe2a0c3f787f5034a23dc5b4406582ae047a029c0650a7e014c52b806701460144108842b09ea15e4068840d09ca132426689391056297453285151152049c094895d1262197c07085290a66157c538406580a6295c03380a30856039c2bc80d1081a2a4c1f18a5c80a7014c0518051042210ac27a8579099201943bd80eb14b9019627a842b014615e426484cd137e1394073838107060e1402882110a7e297410d82290f3e08c453c80e100ca0f2c2998a910abe2e5a075c5d30ac2112c34b40e18f061e145028a7d15060382073c53f00a2084421585790a4e14c44fc8a07140a2a9c52e40a3885615e453d8051042214fc43a8a5c80a301443da864f0d0101ce25084a512090166051846680a7176453240518856017c27a85790562))) (q (ReplayFast.packedGroup 6 0x261417384190f491b662aa853d07cd1a362e3871a8953171c03b87f5056500e601c82e682c7296c3e484a90d1905460a8816283ff055c47641dd853605cc0ee41d183a207fc3c8434984560d2457f46cb807a297a261c2c50985121e52d819900c2121a360c4e3091606aa149c573052506ee52b85e103750b2e0b0815f0e3505fe0c0817b02fe155429f8551129e0b2c53346b386ee1cd2355c3b314ad05f60be817b10e6171438e46a9915a241c531407d80fa022e045825e89f3296c27c8173006102664bc80988d4f2c5c53246958546000c02440bf817e297a056c2cf091e2a82012c31d0049026651183e68127026405680928d1f0b9c53346878c96191c3894605912a20620c7ca5b031e0a6c03086048cff299c29e8425026119762b084250fad18fe1a488328c73259431e461d9662097220dc41b160a383a2d8c5790626100a171c2110ef616c216ac0bd05aa0b8a30dc8350e1d184e21280fd845a14e407e460b8fea216a303c2e71071100e1bb84028c031f0c34f41df8536019c0ef410b89a2042a2eaca5b09de22ca2e4c68710b116de36d84668b630a24424459b80ae08a22acc191112509062a882408a97293c566806e8a8b208c3c9454184062972299c6410c36252c36585c70f6a1a6a17dc2fb1932034c15c8c71157e326a279c7770df501360268a5e822f1d0408b44c1904214ca25eca6312961b6214fc29f14b512ee33f8a62846708cc53344b9915e197225ac20f11f9079e0f38a56827f10d409f42e985d2299a03ac07514bd129e5a88a6689431ecc52f449d8ef6237a243cb8114b50dce1b98a5688e32dec52f407980f229721b1c36314bd071e45481c688cb2e4452f4459894e297a222c43d15dd10de5b28a5e885f24f453144138c3a298a207c55914bd0ffe5808a5e87fb220c53343e794ce18e4592862e87b7181c52f43d79422299a149c29307fd0d564e48354843710bc10d43cd862a1d521d9c9a114bd0c6618c889c8743287c3fe439b9606299a1cac8af0ee90e364a9841280930124701436d8046007c05b436594be1dec3d889a0865f10942e942f9854e0972063c555144a16c45318ae508c9030606080c708f90bd62dc8630856f1ea452f42af82be0aba158c97915610abe26f8320855308ec151429990e60bd2147c45914cd02a60ed8033015109a60b081530e35099652f87b50b8e26f43c1845511ee190c24e869e843b275414841f994be1f2422a897483c3297c3bd8a6e8297154416384c2800f001c0f088c71042052c29941e7881a12820f1ce7d1d622b8a0f0c007118a231c11585df0c86297a0d5c487156e120a08bc7c50e7e184a088c7cb107d01ee1898600808726f42e384b8800f231c4628a5f0f6a297452d8e87000e010c262807b0f06268452b8067170101ee52e8a5b0f6a070c743822b0c8601a41d44043937a231c4628a5f0f6a3a1c003831311921dfc34080291402115454189ab0c8621fa017c9bd0d45001e52f8b2514ba296c0b98043104222fc4568a63118e23244628e87000e1dec01789bd0f5e070c27781ab0086231445688c9117e2c944638007005e1ebc4de882114b6298c743885700f6044411c85c711861c6c15281610dee108c29c80ff07fa295c25a84b31545044646288c7000e22b44648b25008600bc3d78a5d14b6070c3bd81e115ea1ebc4de8857022208bc002839314c6208403d8e870e361c7442a82a50dee07e40f981ef05a603fc1168a57011223cc0588a2f0a9615144ce8a71103604bc2048069022d078602187af137a215c1c988210b8e214a0d5c1db098a23842a0827b07b62bac03d4111913e16dc046c76f0e3901ee3d7895307e21a8c2e388f709e6214a017c77b14ba296c0b98e87005e01ec3bd82a712e901ee03d8a5d1d0e296c0c883a900d2298c517864305cd01ee03d8979144618e42bc843510ea1e6c46c407b9042298c52d81e51d0e13440f0842314ea29740c883a900d2078c03d85650ab61a3c321808701120b1c0468a6314b615942ad80870ae60a3c0d7408d93ee0e9c26b8099045201843058a5680f7108c2778a63090a020403d84d7021e15dc46c83b3030d021e1f783e713ed01ee043807b04bd0206046808104bd043e1f783e70fd103f616787c6805f3a1c52d81910ef605cc27781db054e25d2003c8c7118a2c9452e8a5b02e6010c41088ad14c63a1c0178953000e064407e8979136a2b7441884af08aa04444568a63164a231452e8043118e00bc00380fd12f2254c4da882115ba12bc22a89cb13a20a647438a5b03220f9c1f781731192043c58387ad0e960ea40d58269142a27dc31c89130aee10d44b441ab80d2105c539839712ae19e444488e90499043e52d8a5d0322070c1d481ab03ce297456a88f300c21a044fb8a3d04f6156c2b5825f04ca1ca40588437021d06ae4d08a5682231d240ed410f85761d1a07ec3e707de296c0b98e870aa213440af80fd03ca078c530895f0d160e5423a88f30f6a0ac415b40fd9d0e057c268855114b60644277842301fa076c421848b0ebd001e53183f107ce254c4108a5b1d0e0f044de87b50b8e058410e8aeb034a1c7423d8445045e0b4c0de88ef0c82192c52b8455079a23cc2ea82f90846200408882a9000e07cc3b9402f918a297452d8173008622fc46488ad1d0e00bc27781ab1d0e) (q (ReplayFast.packedGroup 6 0x6dc33b89d305550c7e53188ad06450b6618f82d892e3193c340496f937a26924b6ca670a7a2a224b2c27b0d01157626283a8889b2e14081405396e6014a208c55d08221132445cb6d111523e63b3859e8d23363c47c405380a61a420cdc19f03361c724b0c0b10a51246e596891a8f832cb43e0495b8e020f024a7c8d911721ca24a4c8ef0e7525160b2860691f321fc47c49438d4608aa19ac94b066924f61dc86a311ed24ce4e589b1134906760ce819b0669207652b80b10246146228dc01d0036295c1be80d10a351c4640e8710925722fc42a48c38a72230a17eca5d19aa080c17e49238af22be2490cb6311471f24600488b96be228c445491f840625b248dccdd040629aa400c9d51001246627688328e83297c32d882c86470c8c53143298f5e0ca2252c551014e1d040ae826d09491e4e4c380b68df71e4c37d43358f620cd2489c53d0a5d241e144815f09a21f4e0c887d28e3f21cc11785c50e3d1ff653287f314c604fc52e47458e8a298a0a6c7af0c21003e007875102990f0e3fe83c290ab24fc42a47f193fe0eca3dcc4d115691c463f887108f5b297457885d88d0b252c52344d589aa1ee21d3c64100790e7e32087ad0d09021e53189f7010e0e9c1cf45e781aa229a286c50b0a1a179a481cb63164523f63c18785150623bc41c48f996be222c476c6c71b4923a652b840d00b918e623a85d9016a18e2470ca6311762d9a252c4a50479237e52b80db0239232e41889d514b60a6c0b9805b0cd11dae173876a82cb05940bb878500e923162a38b149187108c55048b789a2108c550433986722c9c5678a2b067519a63348a5a82a7054c0a6488f953a02dc59143018f8229ac1808203111d1d161f88744916b2c9c3f6810091672c8c3f685dc913f1544481462589da06aa1b8ca650c4a0dc2408c9c710210a56080829518012276532896713e120064ae8800911f334c591452b94e228f4295443989de10e2446ca5d19aa080c66e832a820304045938acf14562d8a3b9c8430ee5162e3fd8a330b161ef23b7c5ab0edd0c9642183249117370456848839b822b5a34ccdc10d3122066df8ad68dbf277436f487f93ba36aa437c9db0dbd0c0667a830085f70bec665485985f63332005c2fb0015034e0698cca909f034c66645af81a6002a2bdc57b0b5d17762bd85dc8b4b15ec6644339867216922d4c3390b51040608085a4822f1f2c08b452795b6149a31fc1790c7d12e640f84b89033213c52f40c59032299205ec0c5017a11dc23746218c42295a3afc75f14ad1b8e3718a6683bb077452d41ff841607fa354c8bf0d5112d621284b485630ac4533416f831a05ba14ec29d14bd148645785208ad703642b543a38746299a266c4cd14b50056008801482db082c0b6402581b60092300c27b0c010b5606482d490af208c57f4855903e22da428c36905690e2e18385790715213e325892a90931904600476f8daa1dba41dc8210ed51dbe3b782ee8d7320ec35c45bd8b7a296a421c1010b51170e4bc85c28d73176c35c483599fe110c41a8a5f01a60bec2d48c87020230043e486410f6a0c0a097ca5d19aa080c097483599aa297400582030dad20ce211843c8d7b155429f83d689f322b4532416f82de1af214ec7af15e501f609e8a5b14ba0a740b984f900fa14e22b5c3790ad50f1652b840d0789206648781b70d4d149e3cd887481c70bc43078526813b0df4071809c878b295c03383c48f1309fc34a451b80b6146a027c16101561e240274817946a223a0fbca5b03ee20520eaca5b09f605cc2c0829b00ce075240aca5b0536205a2bbc3130aee2e32409c27b0d3d201e38e8161137e119a400c81f16d51ff62e381bc8fc72a0c3f147e794b627dc0c889248f8b232453347bb94ce14fc212820f02611afe4c18592882b2ce456986c70d7d061e20a84f7030d160652d806709f61d522a7ca5f100e1ec4340444b94c622b4377409f94be06d40288a5a802b00541628b108077298c04f803a87df0c6c22587288517153c14583ef0b011ee6183857909911ede4048a64899b0644011801f003613bc266456d851215b23d9ca5f0f06178a2dfc9c70b7e1c6a08dc27314b9022e52b811b0162022a3d4c83109de269a3d2ca67115a2792164c9b705911e4e4a587268cd307540e9459193061642022c125008a03ea2c8c2e7130a164226cc9d309b1071653181c50cd20b4c02a479192f2164a397c7850e5d1dfe1ba8a628eeb048c520477394b6321430187488edf238c59f451193a6144431b46218da2256c31044eb9656296a271c4e309d629c2154c2a9009116ee2dd88d2887b0b7424781aa842710f410946e38a7e109434b46df8dbe1b8c3638da886770ce419d476d90422daa3afc067081a24d23aaca5b02e6246a3a4cc8f164d1d1e54a8aa68e8315445be473587f22dc214bc29716b51c9e2e389e68d3720ac4de869a825f338467b40e7937a039a065c12f074e032a386cd9b0bd22d2234dc93f0b8e2bac0d288f88b7b275438645a7997e080c2d343358c3e1a6a17cc3350c4202d417c425d94ba05cc5c4825d13a618da0a9c16102a61c6a0b6c16d0ed909162de8ade815325bc05482448e4b1bfc202470f9506268a328c9b30f76250c50d865081330264533450793a6141a386c9d714b51c1e4e3870111951bee0d2822e8db7) (ReplayFast.packedGroup 6 0x107453183bb0ab615cc262890503da077a001c19d09de1ebc52e817314ae0184533877b0006182402080e7043a07da020c7af14ba0184533877b001e299414e83d10c120594337867307ce287c50c8041005e039c14887e30402274420b404194c61b641f8842314ae0a6c06882d10082133c18380890b4604f41df8b08800713bc21187af02e6295c14d80d114ce1dec53287a5115a28944f089d30d421b9c2f283c7133201c4406849106fa068429c80030a36016c05a85150c1e0fa41c382f306790686584881d0c1e102a0cec06114ce0a744de8223005e23da044ca6305a21b6446e8089075504f64498197114d038e3ab871c80c30184238839b14b9022e001855711ce26fc0d0408180b6038a030ca5714ba0a6c06884250ac2018447486230409018641080610af202043bd8189128902061cd8a5c80c3067452e80610102297421283b4810314dc4108561084a295c14d80d1137a13fc2e983a50822123409e880d010220e410e8a5702e613bc0c885d507c60ef4045419d904229740b98561084a295c14d806114ca1ebc4de84ff0ba60e9406e8491101a0df4021802f0b8e1c741b380690e620674219436794ae0344212829b0c860d9c22685390006016c28d838705e202d457b444d84722c243078594810327f453288ad02e6158452b829b01c6016c0408538840b13ec22641c389a21ca42ac40c182ca1352030c0610af20f2441088390ae226f427f87af084a298c52e85d30ac205cc1d2807d101a03043bd851d0d7e11c450189fd0de2070c52b80e300b6173a060c3fd14b901864de882109fe1ebc2128a63040a1bc4513860514ba1bc4212853d06ee174c293856102e60e9443a83b30c6a123c24888390182203452b82a706fa280c4fe875100c2038a302ca63084a166c52e4325864a2c9a2e4c7af0765165641083930b9114c628186ea88bb193c532859508b9003e0078a5d0b860e6a296cd870a59003e532800f0af202621c4cb6310ae321a197c60510090c6e3cd86b2801f003c04c8a64801f10ac52e84ef065e003c18d8a7b08a2224a18dc20f0a61003e277856102e61e6c18e831b0a620e24224800e8a6313bc197856108ae14c230ccd8f0c31196632d827b0c4518663868de086ff29740b9837e81032974040882481232474048822c88bb215422e88bc8c1323bc34041898f62190c01381888287191c0a145c99036222440688168b37299c1bb89128b2b193c3d88643004e0c0a21cc05b0871162e327869a815b02b411645879b0e366c2f486588a5f225442d452d9b1e1c321d4c0690bc20ea21a5c76714920d2a12dc97b04b5149644088ed1105148660b86e1182911763bb8458870b366c5b683848893112422e44d58c86181a25dc8270b3512266c88da5122d046e675811b19d10cfe5318387067d10ce0fb8538878f18c4211838b93a603721c2c5e916bd0266533877b01310d2e52180b6833f0d2c0cf433589de10d419a418983121e9a19fc619115e210219ac19109a90c8e03488310e8619a217bc30907110ba61c484b485b331c43b389028557323c45a420584221dec55241d18ef6299a0cfccd512362972013c0270ef60e6c52e419d94ae034440e419b94ae18241e28228811f15ac0574027804e023c39f806914ba0a9c2ae408f811e299c3d8873b11de1a02047c0270af2009c39f8069054e023c52e81730cd220c43d886810bfe23bc1cd408f90421ec42e386cb137a2064320858703361c7411382f704020cfc3ec852c804f2994047819f004e29940478a630b1606744a5873f054e01a421588d9129e0c6c18e838305d210ac22587b8833b2994047819d033f298c3d88a67115a1fcc1ce80be833b023c5328821004e1cfc153806914ba05cc33488310736298c4a5844b1675023e0478a67084a023c533853d06ee14bc52e412b90422aba047c0270e7e01a40478191054e0ea452e408f811e009c39f82a700d223bc2ff88310cd205cc52e408f8f621a02015c2d305a21722013c7b1004e26f40cd402794ca009c0158043005e0672015ca65004e298c04785c70f460cd40218387137a0a9c352806914ae034409582f10c1e146405a8a65004e298c0158a670856252c2e3873f1172067c316838a833f299424489f10cfa274c45882aa833b192c531894b11ee0d9c3f784ba811f298c4a5861f0b8e1ec451288ad09361fbc0478323033e067439086f711ed023e37e81d10e45009e4de873f00560a9c03480270056023c35188f70002190452b82050501089659c8882840b15ac52e408f8f62023c5798a6682ff251c4488852818b193c495408f86ee00ac047869d14b9023e015802f0ffa01d2015ca650e7e1ec402189bd033600ac3d8802f137a023c3d8802f12b60f040b08971137a20841bb80c50c8223dc52b83c70e76081443382d90b9103161bb853d084a0a742978a5c811f299c11180be8057298c4a5831f14ce299402187b1137a066c531894b063e10cc30f85c70e3a00bc1538069084a05fc1c287d1056a12ec2aa8a2d0fde23dc19a8521018a1b7411589d3044a00ac11886970712023c292417f937a256c2128a6500861ec40cd8a6312960c7c1c383c102c220842e3859514c61ec44b8894b137a20842e387b1078e25944338b6110b60b4c3fa846702fe08ba2cac93d0fba1654244833510ca))))) (q (q (q (ReplayFast.packedGroup 6 0x386443829e80f301e41cd8a5c81b31a54151806f05a60e4201cc94b0b8e1ed439d8039104225bc4de84ae80f3297c03c80d91042295c2d58a5d02e60a6c060c96f0646030206cc07914be208452b85ab0782010c2e387b50a0225bc4de873b02c2039c418843f11de0f0c4a58a6314ba032e2a88173055e07dc120853903de23aa03cc0790736297203cca6500f1023e10885af03ae1eb203cca5f011e01e42b98e5b018a38642d58a5701c237b42f7811b14ba032c6eb8d8717d616a465f847f01a604bc3648cff167e21bc28186e90b9623cc1018cd51802128c028859f0b0e0b4c735880b116e2764245878f026e078c1928e6d198e397c66e86d314d6156203cc5ab14ae023c070842314ba23cc14d818d02e6070c06c820d016601e4133826f03020b4c2cf418189a2108c52b8b45116e168c461411b884611142bc837f03850386047894b14be171c3da88210086117422789bd0df60f0c10f80e105ae06dc4d5886310be0fa2071c63f130e038a047c5ab14c6023c53381810b56297c531808f0846299c1bb84450aa2295c2e387b50a0a15e410a879709b626f424a871b02c2046c14584a7050200941f9882113861c9c0d282d3045e01bc29b41818a0a15e43cb88d882371d3423b8468811f298c0478a5701962972047c08f14c9038e65f8beb18e20ce46638301030218e2047ca5f0f6a298c2a8842314ae16ac41083c1137a0584073808f01c6066425b84c7032e13141af846707e60b62071ca5f1cd626f40218dd91b0e2fac2d48cbf08fe034c63888e30d9233fc59f886f0a06031470c87b50b8e298c6008a57094616ac72d8a5d19aa04fc071811b1bda161c29683b51bc2172c6fb83bd13b21e3c0f18e6d1cbe1b4c0ef852085b30b4c4e141df879a0d02047c7b50aa213bc21180db10262594396821114ba05cc047861903ee14e4234418183020d2a071c4ef02e6160407181de850b31c45f582d9050918e665f8beb18e20ce4663863f11f20c02269c4d3153917c6320886108aa24ba2eec63914b9003e6388beb119a003c2f88cd50bb906360c68060889f171c3ef43c780820f1a0f7c02303de113a32dc4cf1185162e3da858a8c7f32fc638800f0c571504535461d8c86115230cc021003e00642a8824111f605844b9411b997e300408d44a794ce036406d8b37094d046e0808cc719ba046c53542af84221b2a01dca6305a20fb4157803b085911fe06983a484cb297c132447d88fe2b9423e43c79b1e202c6d289d916722ccc1e3460b87da00ea304c8070e410bb65ac82ec8c0b22b453244e189c2299a1e3c6eb0da6172c1e3426582ca1ed44de80e70446099436589750c961cac5a045e78aa21d722f2c8ab031116ae2d5839b14b9062640481888ba712246f045ab94b616ac28045c982ca13022d7c7830f0a1fcc1a445ab94be296c4ea81650522267c4778ac68b2b260c4cf88ef12b216522d2c9790ad226dc48a45a38fd2102417643c79cbe0f1a217c94b0b8e26f4410842f0b430e4c305822e897b0e1c25e424184de090203bc7fb138e01da2cfc9bd00ed165622a87a083c739fc0f14521997e0eb43c486d2879b27d429082a8878f0f1c1a3c347079913f652d84fd14ad0a162cf85dc819723cc065428386ee12d201dca6306f200ea065c08309a2257c56a814b02be15442b58195045200941a9847501620294141828501961a2a2b8cdf70b9627643c786d30ae115ee42c88e28ae339fc72f8e6d03c515662968b3283c70f140f1432f92ce0cba226cb6d0899155e3df80e6801328e40044537847223aa293c2df0905147e1b383168a3b20340a4441188220ce2278ce8709e1146e73f85a089a72c8c3c988b288bb20843f240b982e615842e980dd017111362f48b76875b376453186d30a3e380c70283b10d860eb4447830e886727543b6442994ae0344474400388ba000a17ac40105e9107637b8720879b0d5c1e644118fda1d22205c2f3062d0c9608087ed06490efe72f83be87c7366c2f486e487a7361c30c43cd862e39fc2788366868f0d1c38243c7868e39ca1e2c9510e090efe4a88e72877b37f470943b59bf61bb21d5c5ab0dad0e962d786d48017002c36a439f8b561b521abceb106ad0466758811886cf3ac41e943599d660d5a19eceb302310bce75983d2852702ac31541538416054a145c35914cd004e00985e682871de40a142778fee296a0ffc5c914bd06863428a62833b29fc52f416582ca297a0c4c1770c7d031e51180c6827b192c4aa41399246299a08bc61d14b902261cf8a5e801f003c2bd408389a60a2a030c42903fd01064458384801f0ce42d2400380060184533877b0f620eca001ca5d14ae0a6c06881730006003c47483c506e613ec3af83cd0a721e2c242843d04a604e2007c00f14ae000c041889714ba232c0308a670ef629944108975004e206a007ca5d02e6295c14d80d100c2299c3bd8a650082108c27780890006010452e8061001e0a4c53383a10f62108c085882109a213bc52b88f302e60a6c068877b14ca18241f386d9143229d458480b10c1e102413b855b0fce045c4ba408994c61e944568a2513a61a841e386e70bca20340d0852880830184533877b104206244a2400394ba05cc52b80d100c2299c3bd87af033a23cc21184ef000623a41b9840d00a220cc1898205045a) (q (ReplayFast.packedGroup 6 0x3c52f80a314ce1dec3d88680838b29940e281de83f300e40078a5f014629940fc8a670ef61ec40e283d083f300e40078a5f0146299c3bd86ca83bf299c3bd87b107a107162e38a670ef61ec44778821137a0a4407383e702fe272c4e882010b71066e52b80a314ce00e40078a5f0ef61ec41d9409394be00e400780a3012629945338a250ef60ffc1f340938146299c52f8039001e29740cd8a63038a077c189877b0f6210dc4b289750a9e0a9c53284230216221c20683ff098a1b6453481f901fa079c1bc809283f3009417641df838a028c52f8039001e299c0eec77b0f620ffc4ba802f137a039c0b2872b15f507160cd8a6314ba028c5338a5f0072003c0e1ca5b00ce0a6c3bd86cb0aba08220cdc039001e028c0c5ca6706ca295a0a9ca6714461dec1f3868714dd05265338a63129622b40e287fb144223844da873313821e0c4788a83048a052201cc0a30072299c4bc821c8073077c01c8a6514be028c533871114ba296c0c884ef05361d542ea806903d201de3da864302ca125c20240398e0e01dc6ec80a3190e2fac638833b03be16a452d8411109e0e946c38cff0886297c65f88e3198e2cfc43785030072028c5338a5f14ca1c44320886108aa1b2a01ccc0100721a440a9807714c6271c3da85c714b6019c1898a5d0536121c0b9856b069e07740cd89e306be0a9446982bb04ee1eb20a9ca5d090e299c532807714c615ac4f1820314b605cc14d8cd50e2213bc67f89c70f6a171c70c897905220f040b288d302a639ac37c81f70e520d7c114818b11ee070c15d800710f621dc2ee41a594b60a6c2b5834f053d04263da81090781062e0c58cbf1bb237b466e862b0a5a37840c68df7094627641d681a483bf295c52f864114ca028c533871110c2115436541d3965218c20e5c375062107165318a210be506f64ec81a586a22d2c1a341a38da6157c0d2413787b20eec46487bc816f298c212856105fe2142051c1bd02ca02dc52f81a3037a04dc1e48a65085615e40a680a30d66158452e41a3837a04dc52f877b14b6072c05b81c50ffa068c47b89bd0d45070e2a2822a83471e744108027137a1e344a140a38f62298c0e1861f129624b451280a311b6068c20e41cb94ca1dec32388c70882185452b80b50eb507163bd873b005e260c03a40b7837a04dc05b8a5d07ee158421281c50af21acc531894b09f21bbc3dc41c587fe20ea05bca5d14b602dc52d8a5d026e06f452f81731042071452b829b018107163bd87b10765070e531894b063d06f60de8ae10f7629720dec42514ba15841e541b7805e26f4387416d84b626d43d8816d0c96190c41789a70e7a0c0a0b6c7b1129a2ba431a84a10c8e25f432a87370b0504de00a816d14ba299452f89b514c61fec4a5847b16de186c09b839a835f20bc4d1416d8a8600544da816d0af2164c00a843f12f2230452e41a58d8a106a0c6cb530779062e6f683b482db29940b68a63002a297c30d89b50ff6252c23d8a5d16de15843718137826e115433386830d01060653b88a082db0a0c52e413794c613e40d0411b8e9e1c92084c6f9017d038e18988a0802b00541cd8a5c8113084c17b4005953a0224002828481b3272c44d40cb803210e2054c00111ed015640685dc802b003c00a805514be02a406c85f08153179c531408f94c60b4430540558b8e00540078821137a297c32087b50086015441083c102c21ae401d81650c0d0156531894b0a661b342d0403b8846240200aca650b56003c52f80a90076295c0478821061222b43f98015087e109c3c58a5d02e60a6c2b780b3065a0974191861c802b00ec2d5800f14ae297c054808f0bce252c1848a5d02e605b414d8015104211cc19184d4802b22b426f82350f0a191c30b858f0452071400a82c511ea0154318408f8bce298a01dc5ab001e295c054830914be0c1c01d88d914ca057c21184df05d613bc0c888ad14ba05cc14d815b011e1b2c47785111592045c26180b3015d02a652f8a570b56171c3da80cb0b8e297c00784cf08460594054894b14ca22b441083c1008626f43f981610642038c32588ef08aa2b2423382d30a5e10ba071c9bd1042252c3da85c7031600a407140cb8e7611cc28088210782010c4de80e7087e26144c188ef10620584065894b06ba038c0c540cb94c6032c52e40e3837a16d42d040a98846298c48081610781022665f8a5d19aa080c269407987da0d7c1f0403997d6038a007c00f07362972007ca5f001e00e452f85ab00f202a42f58a5d02e6003c32084ef032202dc06c845503f2022408d89b9133226bc2c4874b13a60ea40e98117016a0424310840114c9046e03c8a5f001e252c2e383b90be103663db8844816f108c0c68579096a0e0c0e140a994be01e400789bd0951003e03c800f0bd620840b28606801f297c2d58079001e057c531855109a2257c0c884ef0c82046c52e80970baa05cc15781af0151003e03c8a5f10c2208409b8dd91b0e2fac2d48cbf08fe034c638833911c61b246638a5f00f22234437850314c6190452e82af0782058412082030b1638642d587b501ce20844de84ff19aa010c46684230236321c0658bff001e363c34880b71bc2299452e813f084639ac41089bd0aa2128c72d80d90dd6072c6f68570826f059430340b78e1a16b421e80b70b4d046e3e485950439) (ReplayFast.packedGroup 6 0x159c108878309b201fc4f1894101ba024423a8281015200f2017ca6700aa00541fb402794be015400a8a6514ce001453188ad14ba009c52d829b02e61ccc30d87850f0611542b487a90cd201a45144027800a297c02a801514ca299c53188ad14b629740b98a2112f21ccc4e08aa7147228dc3c18785042225e452b86411442186c4b3856901fe11540c286cf05f21b4433c867b119e09d406c89aa800b0154002801514ce04aa002c055002a299c1fb8004800f25e44db80830f061ad439c83d0800b023c52e848700aa15ac4f185ab02e613bc007830707da005452f8a6514ce1ed40248005032e0a041af829b001e1314551898f117e193c1578030800b33fc02a8a5d040632fc01c85ab17d616a46438411198e299452f801519aa337453580971802299c0078307011e121c2b5829b0baa13bc3aa806900ee00146c880d311c62cfc6cd8b6d091214944f189b702e61ed4024876f07c600bc6f68e6b02ca023415486e9000e299c0b289790f6a22fc327895d106e0d8c0ce80290ec204f422a822713960004049876504021aea003ce191016001c013827b0c9601e400080ae80f3299c22a822b02fe08dc4e98079020e045a013ca6702ca00a42b4813d04560004057400794ce22b40038dd9004d00165f58c710676335465f800480ef278c0b9878703d2000403b4049853601240fb85c711a5025e04780550b56299452f801514ba121c2b589e302e619042778a670f6a00a401e864100520a6c0b989670d960abc35c878508ca106411586b7101217741c5863c807b0a6c48e804903ee00f414085bb0f0a1f52049ca670ca2024c41e408d8b820232049c93714e610043e6408f80aa297c52b801514ca299c32086cb0d721c4422a4039807201545338a5f002a059404787830b49023e53381650f6a183432587130439020e2b489148073297c52e800f0072069452b8a5b04360144047809701c1015652f8a670ef6015447786ca80ab299c52f877b14ca0f9c02a800f0106003c46e4083818e05841e0405594ce297c3d8877b14ca020c02a85e7001d020e53188ad13c223bc340405594be026453240438f7e26a201cc2c3039500c652e81730eb20af402a402f9b361132013cde1163200e2007c00f14ba083c0178a6514be003c0138083042200c4015c85714ce20841d083ff022200ac1f382b70f02202450c85b9082e255c24c403194ce297c007802714ba020c3d8821114b605cc05180311042010c060403194be003c0418a5d14ce299404c8093004e010c0a5856f090e295c238402b8f62183432386f2804f003c52e820f004e020c53383ff0439009e52d8a5f14ce2994041802b004e00ac007821114ba297c04187b114ce296c051817310420302013c949004d00ae007821114be020c0568a5b09de020c5328a5f0132108c007821114ba1ec40518173005e024c41084d10322042c334803300d200c41c9881b132e00ac53040ad838a1b2a052c3ff1075021e4ea864d125619245a0404994b607944944031847202b2017c02f001e083c52e402f805e299453388ad0106297c3d8800f04222784477860c805f020c0078211010e00c452f8a6f12ea191c0178087010601240078a5f006205b4531821108b2221c2e88a57081a25d41538a5d0f621bc405283770a2e142428785750432085c3a8865d104e079c031861307c20bc408a813304ae043c24040a5810600c40438a6707fe20ea017c02f0aae26f4541872b134900c602480870106003c1088a5b14be1ec452e80a3006229740ea80a4806300bc4de81ff0d9623dc3788a570c8e20a4111869300ce10340db89a514ce2e4c178843f1062143c12b80310409029652f8a57001e020c3d882110765028e14d8a0f0ec501260418a63001e084402480a314ba086410b845913d609ec06d837703c225b2051c04914be020c3d88a63001e084452e8a650146259420683bb110e0c542b7404994be012404187b1001e08442fd8a568093298c041800f0422012452e8219042e209c2a7404994be021c0418a67014a01240418a6706ca295a052c02f053a26f411188f6810f297c0438a630af20824041857903c22be452e408794be021c53380830f6229b4325864714ce1302043ca5d14c6297c53380830386062a041ca65001e020c1078a5c8107005453383f714ce0054388819b14be003c108897902920f9c2aa8a210212170c52e8a5b02e60a6c1058ac3041a1ca424388f30ade0d7c4f182bb099a064404180cb045a175405880a502b2021a0cdca5714be190400782110d9505fe53381d30c6d028e53380c48093075452e400f8092028c52f8a670ef61ec400788ef0d01009e4108a6707421dec3d880270b8e26f44b78769118e1c740bf893313a2080417a400f801e1cea049ca670ef6298c512861f125a1e9445683e710820b9c47788f50c29009e3bd802f0ed22a0c01384d48093003c0518a67002a26d43c84039894606f2007ca5f001e028c53380c514c9003e0518a6714be003c42b85c8801f024c2f48d9b1b0e07e452f81df0072003c0cd80a31c322fac2d48a5b190e104442783a519fe110c372857b167e2a1c5bb8a5d05361904600819110d22994533877b1cb61334251842309de05cc0eb88ef1bda173c02483e713a6141c51283a314c6376400380fd078e261c0cf41df8072))) (q (ReplayFast.packedGroup 6 0x52409f8a63038e2992008c57901ba004400b82e8806f291401b40dd888a15e406e800d05d103760018005041e05cc2778561086a15e414087290452132402b807101ba11d429f83ae8223017408841678f6a1a320acc29914b5054e531890b0b3105463fe8454829b102428a414b88aa299a032c20b00c905263278a5e828f057c144804508ea04e2062ca65018905160a38145052d050e5658538827b08444e6413b82be227a02bc0d700ad04e62fb823d0aaa0844318412d89f610f2093c8bf14cd046e417822080ff296c37f874f1022073c03f411994b6275427e41138f92297a082c7c10209044648c8126817f299c51080bf161a1e1445d86e68007000c00240fd8042008c00e855101f9043e011801f03d609e2084ca63058e1d12082c5410655015e18e819900ad03e652f85e30dea087206dc0d10ee9031e063877281972d8c063c4651801021e0fa80ca8007000c52f4079820a044c07c404d94be000c52d89d5104229943bd8111056e013452e807901a2297c0018a5b07ee031c0a68561010e298c27c842b021e1ee2026ca570f9201342de870912ce17840e6832f12fe103c3c0817506b620340dc81bb11221004249827c818f01e40688a650ffa208452f800314b61f6c4ea8579018e01e40688561010d031e531831f021213e4512838716260c7420985530c1e1db2043c42b0af20c6c513407994ba299452f800314b601e4043882b0972071c32f876b0735021e0438a63079e17f40638a5f0cfe1ec456040c78c9e297a043ca6514c610942cd8a5f0006296c043807994be000c52d80790e82295a03cca6501b613b42b0807909a210ac08c8a5f0006296c2bc80d10626103447988a10e82064c53b83db08520f9407f8659025a1cd43128481018e095404a40db94be036c531895d103e22a449c800314b61f6c58584b90cbe046c1cd40db94be046428987b10c6901e652f800302321ebc31a821100f2296c0a68a63127202de2bc80b7137a036a03cc1190b62297c0018a5b0f5e18d4108814d00f2297c3d781390c6901e62bc807882731dec09c413380821b1c5af411994ca046427684350ac2297c0018a5b0f920a9c20680d108522c2407f4119903e297c0018a5b0fb6046453189390972071c32f839b0237298c3f986f3063d04662bc84350ac225a208ac2a1030d043e5318a2503c219cc44c410b8346299204cc453013102362298b5f0119042653184f9144a104c1c98b6b1036175c2ef831f067e08ac562838c80f320040bd807881f303e4538410388a61a44046c5cb10162764003ce6b0946001a02ac22500aa02a4046407994c622a449c842500f1036e2e287530ffe036a07fc7d70205038627181aa81b71714193407980f20ad206cc5e91bb22c741d640cb83da08b2063c2df02cd0306216819502a1022e1df808a8093366c5b68048817f15a458640ad90e2146a005c2fb0015025e0ae801f003614e404b40a9901606342f780ac8133202c04640498bd20122046c5cb13b2001a045c08b0946078a03fc41f14b501de11280770132172c6ec87030bde01fa003c78f078a001a03cc56106d100566cd85d2800f01e4046851e800b00540028579002a001421a8a5d0ac225a400280150af2001c002801514ba15842a44007800a2974107801514c610d42b0800714ae297c0da84650f6a296c15387f1147e2e2440680b51139005652e839b01520054003836514ad02661128b1b00aa063404c40b98bd22c6a056cdd9163502a652e839b0255028e3e7883e80ab37b402a40998b962764051407f901601fc4ec8099062d028e3c783c5011e023420540998f1e023417940978036007c0f74013801a004a049c77310860aaa048ce7f0231023e73f833c811b39fc278408b9cbe1c2a044cd9110fd01fe743835880f33a1c1ab407796ee0ed202ac6990769014e28183b480932ddc3744043882a378a01ec8d30c1100c62bc8152801325ac004402f86860f8a007c76f07c5001e0028a5d0ac2003c0038425041e1aca007c02f000a003c2bc8a5f053a23bc39d402f802a003c00285790255003e1cd8a5c800f297c5328a5d005e001400a80070af2170c1cd4007800a10942d5802f14c6297400780050ac20dfc00a820f04c60a6c47280310c3613844db87b502e600144bc85c309de02e400387830f0a23dc041803c800f170c27787b502e6059405f80070df207dc164403991ee2212018c335061202242e18b3c805f2974002820f000a16ac52e829b11ca298c30f87b1005e28cc30d8031000a29742b085ab005e00e4531861b0f62297414d877b12f213cc05f403982e60dfc0078309087608ca018c0430e0225341b5402f94ba0e6c002842514c616ac52e829b11ca187c3d8800f115a1dec512836b02c21bdc017850b0276260c40488dd0b6d00be5318a5d0b560a6c0028b89016a050c47287b1144a187c3bd836b0dee15a437e88ad084a18b40b9856100fe0dfc007802f000a003c19a816f08621c5c38c89a3060a23bc029402f939a14fc139808b070e0d8436580bf0cd6198c3f5863a804f298c2cb87b5023612f2002c055002a297c5328a67000a298c51088ad0ff200bc013803114ae26dc2e382b28063297c01787b514ce015400a800514c6288453288ad12f226dc2c98a5b09de2974243829b02e6299c3178633154e) (q (ReplayFast.packedGroup 6 0xf0407388f702fe14d40b08a57048207dc473403f81f6298c1e48a5b0006154452e8109007e26f4410817314be20e40c984ff087e020c0b287b50782039c47b817f0a6a058404b8a57048207dc475410994c610940a18a5c81fb298c1ba810881f703ec0c4882081f7052452e40458ede17a4372403f94ba00fc53184250a7a0ddc107813114b900fe01f800514c6029c14480fb14be057c0be83f102121d141678a5d057e15bc001824914b611d4022827b01a2178c52b4045808a297a047c0df0106023a07dca63000a08c452f817d1042297c365864702b100fe531803f000a1f1407d82b114bd03ee0538289057e2972047c93b024d00fe52f8a63000a05f41ba837907e2055401f878b01fa29742a8815f000a0a240538a5f150215bc1248475008b1ec402286aa807f298c52f800502fa0a2405383f102aa00fc07d812302ba295c047818f14b9048e52f80050512057c5318551024a001409188ff14ae000c52d849d14cd04965318551000a297c0928a570c8229740a28a80811f298c2a8800514ba2a04047415d94be1904365412594c615440af8005024a23ac21f8a5d1502000c52d883a82ab298c002827b06ea03443cf8a5714ba055444f8145800620b452d413599fe29aa093ca65106e2574093893f126103ae137823c81c303dc21180e0819303240758630824309ac59a40a598020e22048c13502420512047c0a514cd01de53381dd14bd01560cd808f0121002602a800900ed005e2768016826f04dc533410f8ac21d1c53340a981522992061c53b14cd01be1ff8a6680470e84533401f94c6008c00f8051003626b4277816908461244294848313a601bc21184ef02d21244241880d000605740878023003e006c2948a63135a08443b88a5d08d615945be81ed118a069414d81290bb21774059860f12ce0fac06887290ac614540618380834b007c00d8023084614a410884ef02d21244241880d13a6298c4d6823b14ae259c1db85dd12160a9c2bf406f80de1554318406f8a960b5403741a38c820aba082ccbf0209068646886a6833f20844de89a48337066c18b419d990e296c0018cbf05f5066e1b3800905e5064e1118a668147028c533408f8012023a0c8c26514cd062e3028a6683131634533412b8256299a0c3c1a114cd06163888a66830323f4533416582ca299a0bfc59114cd05f61718a6682f7170c53341758e5e299a0b8c44b14cd05be2888a6682db1b6c53341638d52299a0acc60714cd054e2608a6682630024098415186aa299a02fc05f14cd053e3f98a66829300241cd414380120ff209fc3f714cd047e37a8a6682332294533411591de299a089c79914cd00a60148a6682230fec53340f98b72299a075ca3714cd037e4c18a6681bb286453340cb93e6299a064ca1714cd03165008a66816f27ec533409f8f0a299a04ec97914cd020e4c28a6680ff1e0c533404d809a2992030ca5f1242032a027c55111d50026004804f140a1cea027c00914be1b2c477873a809b37b42f78b18802f20c42ff400980122972008ca5b069e0a6c14f4009800a0044189857914ca005c2018a63001205240e34009802e00442bc800505ca28ec00485230106132c002831315260fe44a980d114f2297c2018a6300a2296c2b0811514ca027c25b8061147a167403180eb006900260028011062615e400b840314c6297c0418355086a26f454983f912a60b94291840d0a1a034453c805114b629943548561022a027c02687c30f5602dc00487ab14c60d544a98a5b144225e42fc83fb02a606fc027896300fe1c7a004c0c514b6002452f890d1212258c1858163049e05d404e40c5818a27e44f785e30d621ab432240c58aa6210416980ab08de090c13587e8816f01343e180110af229940028313002e100c52f8a6300a2296c04182e50a462a4c4a9809f081a14340688110813b28f4130404d802215e453280050626005c2018a5f086a298c0288a5b01060b942918a9312a6027c27689bd1476103428680d10d5205f404e8a5f0022005c1898579000a100c531805114b6044c1d9804d0605027604e89bb10b9027654983f901a229e42068561022a10a40a1846d08de055c2ce80630a2a037c04e409f94be1ebc30880b68107297c0028313086a15e406284d103020b92026ca5f0cae11545028579041e10d42b08847027e298c4648a650311005e0088a57027e027c531401194be00440028a5b002e034413d8a570f92081c52d8a5f0bc227540a785e30f661c5450287850105005e008801714ae297c52d804d0f0603e2026c01114b6005c52b85e114be29944b387fd0f92013450488230231013652b8a5f12ce1ff4016ca090c5208aa00bc01714be00142bc80dd005a0f7c20483eb07060f7439487fd046e23da016c011000a297c52d88f3041e158421a8579009a09b413582710a7e211c07b81c114760e0c51e87e909c62754360848502ea05c4128824b09d61ca411484c9005a14641be80c907ee11ba026c13f14c629940088005009a296c107853f023e057c52f84350ac215e4423838314760194114823102a20a343fe80dd09f205640b68a6309f227bc4fe826102ea203c0d4884082db1a9c0d684c082b3296c52f890f121621cc0ac87950e410566485890f02b205d413040dd8022296c52f85b30ffa11543da8680802f) (ReplayFast.packedGroup 6 0x297400280b5085214e452b816f02be0a2420680d101fe06ac21e89d30aca094c12c880d045a11ac09c83d503fa07ec07280f5122214ac28a83330841049e0028a5d14ae0344311840d085202444c880ef01ca04a42fa80ff087a274c0a3406f824e0234037413794ca2974002818b026e1544531894b14ae134418980d10c4610a4206803102b2230a09bca5d000a295c0c580d10c46299452e80050626295c20680d108520d4c018c04b006204da0c5ca5d000a295c18c80d10c4610a40bfca5d123205fc1164189800a297452b80d10a2a24d40728a508277001409d8a5c830f00140258a5d07e20fbc5514185923a08b20c0ce190097012c52f417980c61e2a0bbc17902ee037c1c74085800a021423a836f0e3503ae002815f0512091c0758211159105fe2768423017205ac24885268283129400241338c0632fc67f806105f90486002879f168e084452540cd800a298c167848f0732033424140c1800a0a1c0f8814102410076010801d059a196a05cc0050ade15b404d80c10451022605c8089026606320beca5f0f6a1a7a0bdc12f01a6210c0da8c0080130234004402d811a00b204cc08d0131032604680c8803f023400f414f811a053a041c08d0105037e04680de80ab023402a413f811a04fa0a9c08d02a502fe04680be8273023409c4147811a051a0bac08d0e65022e046808a814702340514137811a04da03bc08d00ed05c6046819082df02340c5416d811a078a0b4c08d030d0596046818482c702340b2415d811a05fa0acc08d02e10556046816e82a302340b1414b811a0a3a0a4c08d07cd051604683d6818702340614143811a0542035c08d00d504d6046856680bf023402f4127811a278208fc08d023d049604687c48233023408c4115811a0452089c08d022500a6046802882230234088411d811a052a085c08d0d1d032e04680ca813f023404f4105811a26b204ec08d0139040e04689de81f70234318407f811a01fa067c08d03a1010e1bd80428153298c6eb86910189010e02180a88057366c6c385e910da00aa063c0cf0239017602e8474818b050c532408f909a042c1b8408d82922972027ca5700c624d2022ca5b190a024c45180c6806f00dc0a48a5c806f2994004c17b028a1cec2f4843f024e00240038539011e02dc01f89ad005a05440cf89bd13a2272c09280451b36040c43e8879045a19d411d8036808b00b40018cbf18e20ae4069804f19fe0112027c501190e00b46388c0116c600fc0038131000632fc07d85e91b0e37b42f78e5b00963864027836d04fe152c08287c10aa2375c046813516d9013e2808c87005a31c401f80070262000c65f80fb009617a46f685ef1cb638640628a5d19aa080c3f0813516da02341e08dd702c2013a004c8350dca00220a2ca5d02e605ec016814514ae1ed4280819f01ce20c40fb4145828a020c39d4145807e053c01f89ad15da185c313817480130024093c0070a72023c05b802d020608b411d81690906366c01f89ad02a2067c4de89d1139621f41708037921a242401b41258e7600fc0a789ad023e2184347814b02da189c0d086308207366c0968a5c801300fc01680070a02321c0988ded000632fc63880fb0bd2396c2518e6b009638640628145001103ee15c80d3025d031667f8b3e811f20c40cf402d805a20c40cf402d8e76001c04785390106037c21f802d02e62972016ca5d02b608b40798aa10362069c280892503b607645328a57054e01a401640b793a615f4242408f8e7620840cf81150036020c06f800500ea059408980c5016e05fc52e88770101012e092864f024d001e52e81490206295c01f83c914b6001c093808f0302162452e89d3016205cc137829b04bd001e081804b02b232fc6388c01020233fc091804b18e20ae40818c010202213c0ac8cbf02aa33fc00788e3167e0f246f68a651c32366c0bd8e5b094639ac1d8803f0092172c00389d910160e146eb85e90012361c39d814f01f629720acc0030a02296a0aaca5d0206295c0aa800506e60f2452d415581a20012081c103104221840b281588207052452e409983a2091c52e404b8096052452e404b94ca00fc4d6804b03a227841ce80df0941012e735803f14ca26b40aa8c011086295c6f683b1000a32fc05082890096034c6c3839f02fa1ccc72d84a314ba04bc15f80f119fe1b246eb8ac9167e023c4378e1901320344081858702460dcc3b9415582aa29940ae8005051205f43da83b282fb001405080210032084454f8a5c82bb00fc4d6800303a227841ca8a5b09561a3a004cb6d001105560a48a5c80970014025828907ea036a0a2ccff197e048a0a1c5ef157904c663882b901261d240988c0081e3057c14482db01e103ae05080ea826314cc1a5402d92ce21840164081803a295c14d80d106fa0202029c053149a14c2092c14914b9042e4e981c8801321b400440f9920e001206ec80d147d02a66fb810a805b00b452b402b844a02a2011ca5f024a07444ba800314b6297c3e5812503a20adc410800514de01bc01186650ce61e0453283e701ba00ac52f40dd81ba03e420b8957049a11e4219412582922972056cdd91bda014a02ac703169604fc02a8e5b0159018663880608247297466a891e821321245b140fb94b6000c2a8843f0a96020c4de882114be13fc0b981650f6a)))) (q (q (ReplayFast.packedGroup 6 0x48c64282fb025e2cfc0998b21011233541d5802f008202b44ec83511bda00546fb80610aa200fc5328e6b0946108c01982d10f6a01542e386d3007a1d3c34a40338006009c0c08023005a296c6f68cd5009d00b60118a5d14c633fc01681230066321c0498bff0ad601440118a5d007e33fc01681230066321c049848717fd00ce011801319fe00b40918a63027600c66388603052900b600880030046009c0098a5d0302001452f803f09de05cc7358cd5075633fc0168b3f005e376402080ad16da298c1f8805d0066396c09d84a30846172c066805713aa00c4118816300bd00c652e8a5f13aa00fc0188a63015e08d42b5821d00be295c08f811a80af015c01d81610781015e0088003004e008c0c08a5f002629746438a63027631c46f68cd51bb2361c01583d310da27646fb878f02da212c06c86d316c604241d88bff02820612027c0d900a900ce09f8a5f000a297401f84ef02e6298c1f88423019a26dc0198057090e295c02782110f6a0eca027c01314ba001423a8a630aa2029c14685c7010900ce002801314ba00fc10d8a630aa200c402780af0ade0d7c2b5809516fa295c019822c80bb00fc0cc805c80672974002803f09de05cc532805700ba04fc01982a702ca297c3da811880bb0014025804f007e298c0cb84c7098a229a016c12f005a0672028c05114b9013e0028a5f01a2295c02787c914b6001452e80d701aa014601f8031015d013e00280130c02298c0538031024100e60118c71020233fc091403794be058c1a440358046210c06988e319fe2cfa016c02302f5009e1018a5c804732fc009c003004500466cd80038006297c0088a5b0369000e52f8011034629740028003005a297c028803114c6004c1bc82810626086c3cf835f139e173425d8551014e26f448c84750069004e52f80110346012c52e8005005a009c52f805114c6000c10d80310f3e0c4c40184b3137a0fc45ce8407002615dc2a880f7006e05840b34037800a029c05d868a8027012c52e8005000600b410d8a5f00a200c4531855101ee029c1f88011062600e401b8a5d000a00b41898a5f00a2298c00180310026086c3cf835f139e17341bc84bb024a02744e38551014e004427a891902e611d402782110069013e0028a5d14be05541d98449065100de0258a5d000a000c016821b14be0144018879f0626298c1f883dd0026154407b80a702e6108c07184e508be11442308399006e250201cc74509ae2e74167844708b6118c312807100d20ca41988287076601e4108849f0b0a021a01bc069050e01e201ac28d010900c607e80048027001402584c500260a02016c03714bd009e52f8027005a2994018802794be009c5318050806326d404e81af14ba297c04e802714c6040c0a4807f013e041408784fb02e6147423e4027800604ea00bc09f066d004652e8a5700220a9c14d8a5b00720044153897514ba012c0028a57081a03441898031077601ec1bc8375004e004454c82a10852084406780a70aa200d423a824b059e013c00285730626295c20688df002e01cc25884bf08dd013e2f6842d02ae19842588466807325d401c809f02ee0d2201cc07f12e900d652e800514ae10340328243045203b446f403194ba001452b80110536296c01880350ce219cc336866f14c610a448c816f14ca29744de8183092a2b9c38e82cb045e1d5c11c846a806b29740028a5700220a9c214831912ea030c108809902fd00c600882a702f9009e532804b000a295c068840d0626009c00b80310bda1ed452e85c7138e09a4506403180220a9c5318105006a05a2013c04b14ba001452b80d1081a0c4c01880110536296c54c8429098a05441dd8a9314c603bc0888103018e2444013882502fd00d600286890cda1a7a00bca5d000a295c20680d100c6145407480348023001452e803914ae0344311840d0852005c0598011000a2974214804f02e2246452e404f845a297404b87b501cd004652d806709f6145407780e501da013c0028a5d0096296c20680d1002201443bf8a96809f013c21f873a809f297400180ff025a096454f401794ba005c48c80050ebe296c01c8170802f001452e801714ae03444c880ed01ca1d7c52d8039085201dc08a82af153d005e0028a5d00721d7c52d8a5701a2264407680e5081a013c311801714ba001452b80d1132204a4206804f0122188c21485390aa215342a38a630bea05bc35e89d3022e05ac11682dd01c206ac3c589bd046a2b244d1807f1505005e00b8a5d084e15bc03b823f137a0584086401780ee005c02e40698efa297202eca5d000a295c20680d108520174036822c802f297400b843c8073001452e8a5701a204dc01f816f03aa01bc01c8069000a297401c813714ca00fc52b816f00de0a240688623081a10a405980ab0aaa2b24087813d045a0b7400b847d01fe05e40c440ab94ba001452b80b302de01bc09d84290a72057c20680d101e202ac072851500c61e2c05a84dd095a03d205ac16908d901a64c880e501e22b2404f807f071d00e652e8005026e00fc52b816f00de04ec0688623085214e4206843f0106037c04e803914ba001409b843f007e299452b816f00de0344311840d0a9a151c09380f509ee139c4828515068900e607887c701560394169851511ae252c03480b50936190c065803881eb) (q (ReplayFast.packedGroup 5 0x4bc0088003003606046f68b3f005e010402480c50b9600b200bca5f0036005c32081630d72057401485e50455005e002802314be000c00d8011030233fc0038dd7003239ac600884301a60e946f684a3003e17bc72d80310036297452f8013000a295c479829b01a2108c07b810507ea00741be8021000a297452b801d06fa133c479829b01a213bc0b9842301ee274c05b84e9022e12340588027002d0086010880d01ba1b042ad802b08ea08b4050882516121ed403c8287055a07cc09c81b301b500c66c383d30bd2110c02686e51096114c2e58035015200b64ec878f02d900ae0028a5d14ae0344013c0c100b60534538402194ba001400d8a57053603440828081045a20945848911124d006600c802314be33fc02281228033001452e801b14be009c6008bff000e041414d8173003e00ac00c8021104a02c448881170f5a274c10886a70d6e1ab4160402b94be008c52e801b000a13bc21180271802259c0828173011e001c00f8cff069600ac6388295024500ae26880f9002d009e011801b19fe041401c8123000a004c52e877301f213440ad801701d6091c04180df042201d200bca5d09de108c46180f30459001e0038a5f002e002400b850114b5001e009800702762ffc01c40078026008c52e8a5f000e04ec67f8123007201140188c010436218401340078026297c00d8023027633fc0038501190e04c409140178026297c00b813b007605841e040178026008c00180110036005c52b8ded0bde33fc09d8c710572034c1d28c01006a0bbc36f804916da361c015886d006600b40098a5f027631c405280110302008c30189d90bd2361c72d85cb1bda33fc73584a300aa0bf40214033802e295c016816302a500b6002804b14ba108c068856b0aa20fc452d848704360a6c0b9835f04521ca40c38a970e9a12cc2ae80bd020e045a00bc033005a297c00d85db029e005c08e86af0d95009e52f8a5d0ad6121c1148001023a0e9a00bca5f002e009a016c033005a297c00d8143020a028c4de8821029e0c3408980c90b8e21aa019c03b02c2004c52f813b078100b63208a5e804f297c00d8143020a028c08589bd029e047408c814b01921eac46a85c7072d006e013801b0065009e0168a5b009e009c01e843f043900f65318551007e133c16880590065009e0088013004e008c0c08003009e396c6ec8cff005a296c01e80310246321417d812f167e04cc590808919aa0eac0178041015a27641a880611bda299418780d90d86022c410834d0fb60aa2027c02d027e296a01ec0130276298a019c003004e0044009802314be06046ec8cff005a296c531813b0062) (ReplayFast.packedGroup 4 0x59400584ef02e6001c21180f7026a262c2df811d01f6274c05b84e900fa097c246802b12c1003e136827104de11d41be8815010e00aa006ca5f003600045328165020a218408e81748017000400d8a65020a05d4000801b14be01fc4ea80be8013000409f8a5a800f2974001801b000229942478423020a001c03889d3013a0512003c001027e296a001c0010206006a000ca6514be0004004850114b5000600b8a5b0006000410e8083006d000e00b8a5b0042001400880030302008c00d8a5d000e375c00c8017001633fc64282fb11c62cfc72d800f0082014c2e5801515aa1e7c00f83d3003a00340ca8229004a08c41a9855502c6042c0878a5d15aa0654114802504620d4c116810b0aaa04f40a44021836a295a006c01314ba00141fa8289001a026c05c8046803f004400180230302006c0038dd70032005c67f8c8505f6238c59f8e5b001e010402985cb031a276400d81811cb639ac251878f02da013442540158022006c0c080031cb639ac251801f1642005404489d90f1e05b4026884a803f004c52d8c850265002e73581810036008c2518017190a002c17d8019000e375c67f85ef1cb6007c00d80030026297452f8a5b190a041400a87b50042001452e8013190a296c1088247026500863068133022a03aa00fc04d1096))) (q (ReplayFast.packedGroup 2 0x2c430811d00d603ec313865313a602dc149844908ae01a2005c00500362974001800114ca0414005800909de05cc00380f714ae0a6c4798011000a29740078a568023027409a400d800a2974005800909de05cc00380f7001a295c479800f0036000452f8003000a2974532800d14ae23cc004829b020a) (q (ReplayFast.packedGroup 1 0x4002801b14ca0414003800900060a240af84d10fa6056c116809d01d5000e52e801b0006297c000801314ca059400484ef02e6108c082800d0f86) (ReplayFast.packedGroup 0 0x18001011a04aa001ca5d0026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008400000a0000040240020000000000000a0084000000420000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008400000a0000040240020000000000000a0084000000420000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008400000a0000040240020000000000000a0084000000420000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 58, 86, 91, 101, 103, 157, 170, 173, 182, 205, 207, 230, 235, 250] 0x40008400000a0000040240020000000000000a0084000000420000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j3.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 85 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j6.mp hpred)
