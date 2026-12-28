import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ee2e45b897)) (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f63ac658ab)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xa213425845) (leaf 0x11620c05803)) (.fork (leaf 0x16629451883) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1822fc5789f)) (.fork (leaf 0x1c619c31823) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1b22844c889) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1dc33857) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1141b9)) (.fork (leaf 0xc217c2b84f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x2023c4778b1)) (.fork (leaf 0x16a2744a893) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1e61cc31833) (leaf 0x10960b414))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xea1cc1a833)) (.fork (leaf 0x15e2b4558a3) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1131c5)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x110a1f)) (.fork (leaf 0x17e2844f88f) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xb4561234)) (leaf 0x1622b448831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 91 [92, 75, 123] (by decide))⟩,⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(bitC h 27 1 3 (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xba16c2a84d) (leaf 0x121812))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x14224447889) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1e635469853)) (.fork (leaf 0xfe1bc3384f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xea1541a815)) (.fork (leaf 0x16e2a4538a3) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x13a26c4681d) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x2023846e8d1)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x1378be))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x1f63cc5d8b3)) (leaf 0x3b85f0b015e2a85308e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x10218428821) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ae27c4b893) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1ee35c63857)) (.fork (leaf 0xf21d432855) (leaf 0x10e615266))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1d62ec558a3) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1d633c6584b)) (.fork (leaf 0xf21a432849) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x4e01c)) (.fork (leaf 0x1822844f89d) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1111e9)) (.fork (leaf 0x15226444809) (leaf 0x12964b276))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xbd5732e4)) (leaf 0x1e62dc59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x16e29c4b837)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xc8589310))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1e234467851)) (.fork (leaf 0xe21bc3384f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xba1340e80d)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xda1a432845) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x17627c4d893) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1021e43a839) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x17e2bc4782f) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1762cc4d83b)) (.fork (leaf 0xfe17c2b84f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1f63d479873)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b235c63857)) (.fork (leaf 0xf21d439835) (leaf 0x1338b6))) (.fork (.fork (leaf 0xc214426849) (leaf 0xda19426845)) (.fork (leaf 0x1d62ec568ab) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1a232462889)) (.fork (leaf 0xe21a433829) (leaf 0xf15db256))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023fc60881)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1e23a472869)) (.fork (leaf 0x14622c41803) (leaf 0x125643484))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xb8569236)) (leaf 0x1e62ec5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1722dc54839)) (.fork (leaf 0xfa1742a84d) (leaf 0x122894))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1de3ac5786f)) (.fork (leaf 0x340580a012223846010) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1aa34c62895)) (.fork (leaf 0x1021c436869) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x7e0dc17827)) (.fork (leaf 0x1722a453889) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1aa324628c3)) (.fork (leaf 0xde19c31827) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xca15426845) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1e6394718a3)) (.fork (leaf 0x102a03) (leaf 0x11de34270))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x1f63cc758e3)) (leaf 0x1822c457891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xe619431823) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13225c4a889) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1c23646b859)) (.fork (leaf 0xf21dc39857) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x20238440861)) (.fork (leaf 0x1da2c45688d) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1be33c6584f)) (.fork (leaf 0x1d61bc35863) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x73066)) (.fork (leaf 0x14227c48821) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1de3ac718cb)) (.fork (leaf 0x19623c45883) (leaf 0x12d653278))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xc157b2f4)) (leaf 0x3d05e0b816a2c852094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 4 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xf617c2d853) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x19e27c4888f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e2344678c9)) (.fork (leaf 0xe21b43284d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x12222408809)) (.fork (leaf 0x15a2a4528a3) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1ca1d432863) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13e2744d88b) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1ee1dc33857) (leaf 0x114e22442))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1ba3544e895)) (.fork (leaf 0x1de2c45782f) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17e2ec5983b)) (.fork (leaf 0xbe16c2b81f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1aa2744c895) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1722dc1c837)) (.fork (leaf 0x15e2b45582b) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x19231c62889)) (.fork (leaf 0xd219c32849) (leaf 0x12b826))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x2022043e841) (leaf 0x13a844))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xb6565234)) (leaf 0x16e2d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1ba1742d84d) (leaf 0xce595242))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e23bc678af)) (.fork (leaf 0x16224446889) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b235469895)) (.fork (leaf 0x1de1bc3382f) (leaf 0x131832))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xee15c1b817)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a631c61883)) (.fork (leaf 0xde1a433847) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1181f7)) (.fork (leaf 0x1422744681d) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1e63ac728e3)) (.fork (leaf 0xf61ac2d83b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x1ea3cc6a8d3)) (leaf 0x1e22c4578ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1822f45a8ad)) (.fork (leaf 0xce19431843) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1e634c59873)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfa1d432835) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xb615429843) (leaf 0xea1cc2a853)) (.fork (leaf 0x15a2ac5288d) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1de344678c7)) (.fork (leaf 0x1d21a432829) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xb613425843) (leaf 0x6604c)) (.fork (leaf 0x1c22844f899) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1f63b4758cb)) (.fork (leaf 0x13623445883) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xbf57723a)) (leaf 0x1ea2f45c8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 4 3 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xca58d240))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ae35469893)) (.fork (leaf 0xde1ac3382f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xde13c1780f)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1288a0))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f23dc798b7)) (.fork (leaf 0x13a26c4a88d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1be35c6785f)) (.fork (leaf 0xfa1ec3983b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1da3ac568ab)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x10aa13) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x16e27c4c897) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1be35c69857)) (.fork (leaf 0xea1cc32835) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xee19c2b847)) (.fork (leaf 0x1762bc5588b) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1d234464889)) (.fork (leaf 0x1d21e434867) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xb214424809) (leaf 0x5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1d239464869)) (.fork (leaf 0x18628c41803) (leaf 0x13b846))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xba56d236)) (leaf 0x1762dc59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1722d454839)) (.fork (leaf 0xfa1742681d) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1101ef)) (.fork (leaf 0x1a626c49883) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x1e61ec3b873) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1722c454889) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ca35462845)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1da39471865)) (.fork (leaf 0x1021fc3d83f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xb255d2b8)) (leaf 0x1622b454831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1c61ac33863) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1422644a889) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1c23646a8c9)) (.fork (leaf 0xfe1dc39857) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x2023c440871)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1de33c6388f)) (.fork (leaf 0x1d61ec35863) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2402803004003004)) (.fork (leaf 0x14227448821) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1f63ac7186b)) (.fork (leaf 0x13a2444688b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xc357f23c)) (leaf 0x1ee2fc5c8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 5 4 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17e2dc59837)) (.fork (leaf 0xf617c2e85b) (leaf 0x11f88e))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1f63ac5586b)) (.fork (leaf 0x19e2444788b) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xda1ac3284d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x14620c11803)) (.fork (leaf 0x16629c51883) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xda19431825) (leaf 0x12789e))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1b23544c859)) (.fork (leaf 0xfe1dc2b837) (leaf 0x114621440))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1622bc5382f) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x17a2ec5983b)) (.fork (leaf 0xbe16c2b84f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x2023c4768b1)) (.fork (leaf 0x1aa2d44a893) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xc214427849) (leaf 0xf61cc1d833)) (.fork (leaf 0x15e2b45588b) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ae33c648c7)) (.fork (leaf 0xe21a433865) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13e26c4781f) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x2022043f841) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xb5563234)) (leaf 0x1762dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xfa1742d84d) (leaf 0xcd593242))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1a224447889) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e635c69893)) (.fork (leaf 0xde19c2782f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xbe15c0f817)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x19631461883)) (.fork (leaf 0xd219c31827) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1ba2744d81d) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x202384688a1)) (.fork (leaf 0xf61cc2d83b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x1be35c678c7)) (leaf 0x1822c4578ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xd619c32863) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1e638c698b3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf21d42a835) (leaf 0x134838))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xb215c2a853)) (.fork (leaf 0x1622b4558a5) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1a233c6584f)) (.fork (leaf 0x1d21e434865) (leaf 0x12d82a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x5702e)) (.fork (leaf 0x14227c4e821) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1922a444809) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x11d80a)) (leaf 0x1e62ec59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x120890))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1e23b4758e5)) (.fork (leaf 0x15e27c4780f) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ae354698c3)) (.fork (leaf 0xfe1bc35867) (leaf 0x130830))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xea1a432825) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1ea3545a875)) (.fork (leaf 0x17a2844e89b) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1021e42c839) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x17e2dc578a7)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1762ac4d83b)) (.fork (leaf 0x1be17c2b84f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1f63dc798e3)) (.fork (leaf 0x16e2644b893) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ee3646b857)) (.fork (leaf 0xfa1d439835) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xbe15c27847)) (.fork (leaf 0x1762bc558a3) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1d232462889)) (.fork (leaf 0xf21a433849) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023c460881)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1f23a4728a9)) (.fork (leaf 0x14624c41803) (leaf 0x126645274))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xb956b236)) (leaf 0x1e62d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1f22e45b839)) (.fork (leaf 0x1ba1742a84d) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1de33c5786f)) (.fork (leaf 0x13625c49883) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1aa34c4a855)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xee19c1b827)) (.fork (leaf 0x1622a452889) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ca354628c3)) (.fork (leaf 0xce18c23827) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1021f43a83d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xb155b2b4)) (leaf 0x1622bc48831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fa2f45689d)) (.fork (leaf 0xd619c31843) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1722644b889) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1f23646b859)) (.fork (leaf 0xf21dc33837) (leaf 0x11161b434))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xea1cc32863)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x19e32c4784f)) (.fork (leaf 0x1d61bc3584b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2102202402803004)) (.fork (leaf 0x1c22844f821) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1962ac45883) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x11e88c)) (leaf 0x1722dc598a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ee2fc5b837)) (.fork (leaf 0xf616c2984b) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x15e27c4788b) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1c234467891)) (.fork (leaf 0x1da1b43284d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x15222414809)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1ca19431845) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1762744d893) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3b83f0700dd1b43304e05c)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x115623444))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x1be35c4f897)) (.fork (leaf 0x15e29c4782f) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xbe16c2781f) (leaf 0x124818))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ee3d479873)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xe214427811) (leaf 0x20230440841)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b232463889)) (.fork (leaf 0x1d21a433865) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xa212423809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1e23a4728c9)) (.fork (leaf 0x20220438841) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x11b806)) (leaf 0x1762d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 110 [109, 112, 102, 126, 78, 46] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1822e45b839)) (.fork (leaf 0x1ba1742d81d) (leaf 0xcf597242))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1a228448889) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ba35469895)) (.fork (leaf 0x1021c437869) (leaf 0x105603262))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x14227c1081f)) (.fork (leaf 0x1131a7) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1a632c61883)) (.fork (leaf 0xee1a433847) (leaf 0x129822))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023e47b8d9)) (.fork (leaf 0x17a2744a81d) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1d6394718a3)) (.fork (leaf 0x1f61ec3583b) (leaf 0x138840))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x1da3ac728e3)) (leaf 0x1822c4578a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1822f45689d)) (.fork (leaf 0xe61ac32863) (leaf 0x12681c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x114197) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1b235c6a899)) (.fork (leaf 0x1ea1d432855) (leaf 0x110619430))) (.fork (.fork (leaf 0xb615429813) (leaf 0xee1cc2b853)) (.fork (leaf 0x1da2c4568a5) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1de3446788f)) (.fork (leaf 0x1d61b435863) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x6a054)) (.fork (leaf 0x1822844f891) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1f63b47586b)) (.fork (leaf 0x13623c45883) (leaf 0x12c651278))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xc05792f0)) (leaf 0x1ea2e45a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 4 5 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xc21742d84d) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x11018f) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e6354698c3)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xba1540e815)) (.fork (leaf 0x1ca2b452825) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x2023045f8b9)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x13a26c4a81d) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1fe37c6789f)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1822f45d89d)) (.fork (leaf 0x1021842c851) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ae34c4b857)) (.fork (leaf 0xea1cc2a835) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xba16c2684b)) (.fork (leaf 0x1d62bc5588b) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1d633c658c3)) (.fork (leaf 0x1d21a433829) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xd216424809) (leaf 0x7)) (.fork (leaf 0x14227c4e899) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x15224444809) (leaf 0x128649276))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xbc5712e0)) (leaf 0x1e62dc598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1722d44c839)) (.fork (leaf 0xc217c2d84f) (leaf 0x123816))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x114a27)) (.fork (leaf 0x13a2644a893) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ea3746a855)) (.fork (leaf 0xe618c29833) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x720dc1a833)) (.fork (leaf 0x1d22e454889) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x398370680ce18823026) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f63cc758bb)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ca31452865)) (.fork (leaf 0x1021fc3783f) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xb355f2bc)) (leaf 0x1822c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1822fc5b8af)) (.fork (leaf 0xe619c31823) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1b22644a889) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1c23646a859)) (.fork (leaf 0xee1cc33837) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x2023f44087d)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1d61ec3584b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1c22844e821) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1d638c6586b)) (.fork (leaf 0x15a2744888d) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xc3d802fe)) (leaf 0x1ee2e45b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 5 5 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ee2e45b837)) (.fork (leaf 0x102159) (leaf 0x11f80e))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1f63ac6586b)) (.fork (leaf 0x10f18d) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xe21b43584d) (leaf 0x12f82e))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x12620c09803)) (.fork (leaf 0x15629c51883) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xea1b432863) (leaf 0x12781e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1b22e44c889) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1f23646a859)) (.fork (leaf 0xfe1dc33837) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x17e2f45d83b)) (.fork (leaf 0xc217c2b81f) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x2023c4768d1)) (.fork (leaf 0x1aa2744a893) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1762bc568ab) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x19e324638c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023f4768dd)) (.fork (leaf 0x17e2844f81f) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x2022043f879) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xb4d62234)) (leaf 0x1e22c456831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 91 [92, 123, 27] (by decide))⟩,⟨(bitC h 43 0 0 (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1722dc5a899)) (.fork (leaf 0xba16c2a81d) (leaf 0x121892))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1da3945686d)) (.fork (leaf 0x16224447889) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1bc3382f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16e2bc548a7) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x18e31461883)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17a2744d81d) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x2023846c8d1)) (.fork (leaf 0xf61cc3585b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1ea3946a8c5)) (leaf 0x1622bc568a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17a2ec5689d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f63cc59873)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1ee35c4b857)) (.fork (leaf 0xf21d432835) (leaf 0x10e615428))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1a233c2884f)) (.fork (leaf 0x1d62ec5588b) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1a233c6588f)) (.fork (leaf 0xf21a432829) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x4f01e)) (.fork (leaf 0x1c22844f89d) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1f63bc768eb)) (.fork (leaf 0x19226444809) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xbdd742e6)) (leaf 0x1e62ec598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ee2dc53837)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x120810))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1a233c48851)) (.fork (leaf 0xe21bc3382f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x17e2dc5783f)) (.fork (leaf 0xda1a432825) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x17627c4d88b) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1c237c6789f)) (.fork (leaf 0x1021e434859) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1da394568a5)) (.fork (leaf 0x1de2bc4782f) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1f62ec5983b)) (.fork (leaf 0xbe15c2781f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x13e2644b893) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ee3646b897)) (.fork (leaf 0xfa1d439865) (leaf 0x10c611266))) (.fork (.fork (leaf 0xe214426849) (leaf 0xea1942a845)) (.fork (leaf 0x1d62b45588b) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1b232462889)) (.fork (leaf 0x1d21c434867) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023e460881)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1f23a4728c9)) (.fork (leaf 0x18622c41803) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xb8d6a236)) (leaf 0x1e62d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1722dc4c839)) (.fork (leaf 0xba1542681d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1fe3bc678af)) (.fork (leaf 0x16625449883) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1aa34c62855)) (.fork (leaf 0x1021c434831) (leaf 0x106605262))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xde19c17827)) (.fork (leaf 0x1d22a453889) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ca324628c3)) (.fork (leaf 0xee19c31847) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x2023e4748b9)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1021f43d875) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xb0d5a2b2)) (leaf 0x1e22c457891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xe61ac33863) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1422644b889) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1b235c64859)) (.fork (leaf 0xf21dc33857) (leaf 0x11161b268))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xd219c32863)) (.fork (leaf 0x1da2b45288d) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1de33c6584f)) (.fork (leaf 0x1d61ec3786b) (leaf 0x12e82c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x79072)) (.fork (leaf 0x1822844f821) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1de3ac7186b)) (.fork (leaf 0x19626c45883) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x11e80c)) (leaf 0x17e2e45b8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 91 [92, 89, 95] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ee2fc5b897)) (.fork (leaf 0xf617c2d84b) (leaf 0xc758723e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1a233c64851)) (.fork (leaf 0xfa1b43284d) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1322240c809)) (.fork (leaf 0x16a2a4528a3) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xca18c22825) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x17627c4e89b) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1ee1dc33837) (leaf 0x11562326a))) (.fork (.fork (leaf 0xb215422815) (leaf 0x17e2dc4f897)) (.fork (leaf 0x17e2bc5382f) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xfe17c2d84f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xc214427811) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1762b4558a3) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1a232463889)) (.fork (leaf 0xd219c32829) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023fc778bf)) (.fork (leaf 0x17e27c4b81f) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x2022043c871) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xb6d66234)) (leaf 0x1e62dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1822e45b899)) (.fork (leaf 0xfa1742d81d) (leaf 0xced96242))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x16228448889) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ba354698c5)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1318b2))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1422741081d)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1c631c61883)) (.fork (leaf 0xde1a433827) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023e47b8e9)) (.fork (leaf 0x17a2844e81d) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1d6394718c3)) (.fork (leaf 0x1f61ec3585b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x1ee3cc6b8d3)) (leaf 0x1622bc56831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1822f45a89d)) (.fork (leaf 0xce19431823) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x1f23646b8d5)) (.fork (leaf 0xea1942a835) (leaf 0x110619268))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xbe16c2b853)) (.fork (leaf 0x1622b45288d) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1a233c6384f)) (.fork (leaf 0x1d61bc3686b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x6704e)) (.fork (leaf 0x14227c4c821) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1f63b4758ab)) (.fork (leaf 0x19623445883) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xbfd782ee)) (leaf 0x1722d452835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 4 4 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1da3ac728ad)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ae35469853)) (.fork (leaf 0x1de1bc35867) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x118a2f)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17a2744d895) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfa1ec3585b) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1de3ac578ab)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1021842e851) (leaf 0x12581a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ae34c63857)) (.fork (leaf 0x1ea1d439865) (leaf 0x10d613424))) (.fork (.fork (leaf 0xe214426811) (leaf 0xa213c2684b)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1d236464889)) (.fork (leaf 0x1d21a433849) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd214424809) (leaf 0x85)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1d239454869)) (.fork (leaf 0x13224444809) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xbbd702de)) (leaf 0x1e62ec5b8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(conC h 11 (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1f22e45a899)) (.fork (leaf 0xc217c2d857) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1121ef)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ba35462855)) (.fork (leaf 0x1e61ec39863) (leaf 0x1328b4))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1622bc1882f)) (.fork (leaf 0x1d22c454889) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x388390660c818a30842044)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12a824))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1d239462865)) (.fork (leaf 0x1021fc3b86f) (leaf 0x139842))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xb2d5e2ba)) (leaf 0x1822c456891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1822fc5d89f)) (.fork (leaf 0xe619c31843) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1722644a889) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1c23646a899)) (.fork (leaf 0xee1cc33857) (leaf 0x1358ba))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x2023e440879)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1de33c4784f)) (.fork (leaf 0x1d61ac3182b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x640a813024043084)) (.fork (leaf 0x1822844e821) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1d638c658ab)) (.fork (leaf 0x15a2744688b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xc357f2fc)) (leaf 0x1722dc53897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 5 4 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x16e2cc53837)) (.fork (leaf 0xf61742d853) (leaf 0xc658523e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x15e27c4888f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1c2344678c9)) (.fork (leaf 0xfa1b43584d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x18620c21803)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1ca1b432863) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ea3cc72875)) (.fork (leaf 0x13e2744d893) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1c23746a89d)) (.fork (leaf 0xee19c2b837) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1de33c5788f)) (.fork (leaf 0x1622bc4782f) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xfe17c2d857) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x2023c4748b1)) (.fork (leaf 0x16a2744c895) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1722d41c835)) (.fork (leaf 0x1d62bc568ab) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ae33c638c3)) (.fork (leaf 0xf21a433865) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x17e27c4d81f) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x2022043e879) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xb5d64234)) (leaf 0x16e2d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1722dc5a839)) (.fork (leaf 0xba16c2681d) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e23bc758af)) (.fork (leaf 0x14224446889) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x1de1bc3384f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x13e25c0f817)) (.fork (leaf 0x16e2bc53827) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1a631461883)) (.fork (leaf 0xee1bc34867) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x112a23)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1f61ec3985b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x1de3ac678cb)) (leaf 0x1622bc56891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xe619c32863) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1e638c69873)) (.fork (leaf 0x16e27c4b817) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfa1d432855) (leaf 0x1348b8))) (.fork (.fork (leaf 0xae15429813) (leaf 0xba16c2a853)) (.fork (leaf 0x17a2c4568ab) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1be344678c7)) (.fork (leaf 0x1d21a432849) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x5b036)) (.fork (leaf 0x1822844f899) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1da3ac7186b)) (.fork (leaf 0x11e23445883) (leaf 0x13c848))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x11d88a)) (leaf 0x17a2e45a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1e23b4758ad)) (.fork (leaf 0x19e27c4780f) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xde1ac3384f) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1646c1580))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1ca19422825) (leaf 0x128820))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ba2844e89b) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1be35c6789f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1622bc568ab)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1be17c2b81f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f63dc79873)) (.fork (leaf 0x1ae2644b893) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1b235c4b857)) (.fork (leaf 0xea1cc32855) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xc214426811) (leaf 0xde19c27847)) (.fork (leaf 0x1d62bc558a3) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1b234464889)) (.fork (leaf 0xf21a433829) (leaf 0x12c828))) (.fork (.fork (leaf 0xd212422809) (leaf 0x20238460881)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1f23a472869)) (.fork (leaf 0x18624c41803) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xb9d6c236)) (leaf 0x1762dc598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1822e45a899)) (.fork (leaf 0xfa1742a81d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1a625c49883) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1e61dc3a873) (leaf 0x107607262))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1d22a452889) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ca354648c5)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xeadce252))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1e63ac71863)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11f637270))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xb1d5c2b6)) (leaf 0x1822c4568a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x17a2b44e83d)) (.fork (leaf 0xd619c31823) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1b22644b889) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1b235c4c859)) (.fork (leaf 0xf21dc2b837) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xee1cc33863)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1be33c6384f)) (.fork (leaf 0x1d61bc3582b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x610a212422843084)) (.fork (leaf 0x1422744c821) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1f63bc7586b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xc2d7e23c)) (leaf 0x17e2e45b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 5 3 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ee2dc53897)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x19e27c4788b) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1c234467851)) (.fork (leaf 0xe21bc35867) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x19222424809)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1ca19431825) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1762744d88b) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1141dd)) (.fork (leaf 0x1021e43a859) (leaf 0x13683c))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x14227c4e89b)) (.fork (leaf 0x1de2bc5382f) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1762cc5583b)) (.fork (leaf 0xfe17c2d81f) (leaf 0x124898))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1f63d4798b3)) (.fork (leaf 0x1aa2744a815) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x133836))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xba15426845)) (.fork (leaf 0x1762b45588b) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1d232463889)) (.fork (leaf 0xe21a433849) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023fc7c881)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1e23a4728a9)) (.fork (leaf 0x12622c41803) (leaf 0x125643274))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xb7d68236)) (leaf 0x1762d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 91 [83, 75, 123] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 128 [127, 124, 64] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xc21742a81d) (leaf 0x122814))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1de3ac678af)) (.fork (leaf 0x1a22c448889) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ba35469855)) (.fork (leaf 0x1021c437851) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xea1941a825)) (.fork (leaf 0x1622a453889) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xde19c31847) (leaf 0x1298a2))) (.fork (.fork (leaf 0xca15424845) (leaf 0x2023e47b8b9)) (.fork (leaf 0x17a2744681d) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1e6394718c3)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x1388c0))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x1ea3cc728e3)) (leaf 0x1e22c4578a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x17a2d45689d)) (.fork (leaf 0xe619431843) (leaf 0x12689c))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x117197) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1b235c6a859)) (.fork (leaf 0x1ea1d432835) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xf61cc2d853)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x19e32c6384f)) (.fork (leaf 0x1d61b43582b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x72064)) (.fork (leaf 0x1c22844f891) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1da3ac6586b)) (.fork (leaf 0x15623c45883) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xc0d7a2f2)) (leaf 0x1ea2d452835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 4 6 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1822e45b8b5)) (.fork (leaf 0xc21742d81d) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1da3ac5686d)) (.fork (leaf 0x12223c46889) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1e635469893)) (.fork (leaf 0xde1ac2782f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x13a2540e815)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x2023045f8a1)) (.fork (leaf 0x390360680ca18822024) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ba2744d88d) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1be33c4f85f)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13783e))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1021842c821) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f63cc698b3)) (.fork (leaf 0x16e27c4b893) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1ea1d439835) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xbe16c2784b)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1d633c6588b)) (.fork (leaf 0x1d21c434865) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x87)) (.fork (leaf 0x14227c4e891) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1101e9)) (.fork (leaf 0x19224444809) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xbcd722e2)) (leaf 0x16e2cc51833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [91, 81, 25] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3703e0600b91682a04c038)) (.fork (leaf 0xc217c2d81f) (leaf 0x123896))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x2023c4778e9)) (.fork (leaf 0x1aa2644a893) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ea35462895)) (.fork (leaf 0x1e61cc31853) (leaf 0x10960b264))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x7a0ec1a833)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x10f1c5)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1f63cc7587b)) (.fork (leaf 0x14227c4d88f) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1021fc2f83f) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x11a804)) (leaf 0x1e22c456891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1c61cc33863) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1722844c889) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1b235464859)) (.fork (leaf 0xee1cc2b837) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x2023fc4087f)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1d61ac2582b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x14e29451883) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1d638c5586b)) (.fork (leaf 0x15a2744680d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xc4581300)) (leaf 0x1722dc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 5 6 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x123e5068bb11415122e3d287a915fd122678884cd1e2512167ae856d1ebd08ae7b6822b1edd12063f287e303a51186492846088f32ae45664477953a2bfa23ac7e10fba074a22ec45d15c111b65b584108297052c0e944638e8e284a230c92303a5064e0c98ae488bf1e545cb879688bb1acc5c786b088b71ddc5cb877488b31db415b4455893e2d4c25043a7874e2bb2228c4bd16b212fa227caeb066a2d5c1984335866a2baa223c7db15e51106115859688730a04130443785ce0b840e8442f8936128c05584c903a9107e57281330a320a6a204c2030fa61c3c3834407826612da202caf30fa62a2453643fd84061c3c3a6870687f7069c13043f987c60f7c0ea43f7831a2b921f6ca89151a0e4a1e3c4670a9d0f1635b8ae0874b25a41d243b5884e10441d7c37d06fe07421d3c185128e0e964b681d687431aec570439f8136081a1c6c0eb01da07521c5cb470fe10e2648a891903a50e061088b3504190dee4818aea830b2bb44a18185128d0de61b6836903a10d8e17582b8869f0cec1a081d4869b3e3c7cf429d853a371a1a5c29d1b890d2614e8dc2868f0a746e04345853a36fa11cc23919c50c9e11c8ce0864b08e466f432184723372185c23919b509de13b8cd4861309dc669430784ee3342181c277199d0c0613b8ccc850f0a1c65c42fb850e32da17cc28719690bd61438cb285e30a1c65842dd801632a2148c29118ad0b6e1488c5485b30a4462942d78522314209ec13d186d0a2e1458c2685ab0a2c612428d851a3062121c28d182d08ee604823b04862fea169c23b17ed014e56e805285a32a2432687f0859f0284166c45301bd0b2e4908449081d0ae62108410856f2b943cf8b870f390ace1ba81d085470b1c196429f8f461c543be429d9b7600046de429b83122b9214cc0df0056038a14bc9b3136a074a14acae9062e016c18f42938efa2e043bd428f985e30c4046c64f011a2bb2143ccad040632ba13bccc9199604de09b8af084bf3394673823f82ae1d24572423999ae088c66c42359932325c6368b2b18dd002e62d800b04ce0a446498235188e315c633800b052204f46498235192a31ec63e8c6d18de318c62a8293188908d66428c3d164e30fa005c295052e0a4462c826718960a3c61d828b185a0a1c11c823f04be09dc11a800b1f3a3e6c5de400b80162f2a11ac23517b109de13b8be284bf097c5f8423f847e300211cc23918210a1e1438c1e852f316c63542958522099c09e8c7f190231b46378c5b18ce315c6248293986e30bc58f8c30847708ec5f281f517cd08ee11d8be8852331341028c4e84cf04f41478c38827b0a441498267048608ec6058c0d180a2fe45fd8bf517d204f45f34293851a306a148c28b18510a3e147828d050e3072147c28b18550a36609800318290a2e61081f718450a1e11c8267181d08e611f823917fd08fe12f823f17dd097e13b825f17c109de13b82871f363e645dd428780162f2213bc23517ad099e11c824317f908e611f823917d908fe12f823f17bd097e12f82671f323e5c5dc426780162f1a12fc23517a9090e11c823b17d508e611f823917b908fe11f82431f2e3e545db424380162f1211fc23517a508ee11c8bdb047608fc7c98f91176508fe0058bc0847708d45e74239847208ec7ca8f93176908ee0058bc284732f4411acadd1799002e56c8bbe801300245bf800a846300245be800a845700245bd800a845300245bc800a844f00245b8800a800f00245a6800a800b00145878006844700145868006840b0014585800680070014584800680030004583800284070004582800283ef0004581800283eb0004580800283af2b7c56d8afa83ab2b7456c8af883a72b6c56f8af683a32b6456e8af4839f2abc00541cd9346002a0e5c9a10015072646b8006831f2354003418591a6001a0c1c8d1000d05fe466800682f7232c00341779192001a0b8c8ad000505be44f800a82db1cbc003416b8e0a000a0b1c683000d0586340800682bf19ec00341598cf2001a0a8c675000d052e31c8002829318bc00341478c56001a0a2c621000d050e30f8006828317cc001413f8bd6000a09ec5e7000504ee00385e5000904e600385e3000904d600385e10009046e00385dd0009045e00385db0009045600185d90001044e00185d70001044600185d50001043e00185d30001043600185d10001041e00185cf000103d600485c3001503762de800881b714bc00440d588be0022069c45b0011031616d800481870b6400240c185aa001205fc2d3000902f6167800481730b3400240b7852e002205ac295001102ce14980088163052c00240af82920012056c147000902ae0a280048153050c00240a7827a0012051c13b0009024e09c800481170454000407581720012038c0b7000901be05a800480db02cc002406b81620012034c0af0009019e055800480cb02a40024063814e0012030c06b0009017e034800480bb019c002405b80ca001202cc0630009015e030800480a3017c002402d80ba0012015c05b000900a602c8004804f00ac0004025804e0002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x2d641eb418983ee02741b381b103110f661ec8b2507a51abe57086b517120e82356c259166e0972273c4e701c902ee10280ba8d571e64572454b8a962bca2a1c54315e515362a68af2896f12dc57846a98f362b92353c79d15c90e4e1c98aec8d4b00044574229845229222dbc8fd15d508c611885b68d471acc57046a18d622b8234fc6b515c11a1610286848d3b2514576469580020a82334c0a515be19a2344c94715d91a0e47f8aea8d032404575467f840604621c8c39115d90e561ca8aec872f0e5c576439b87362bb21ccc39915d919f6111873e8cf707dc03940c7818e2b82064c0c915c103360668ae0862f0c5c574467983ea00ba18ac31515d10b7e00282de897312e4578467789822bc225fc4bf15e112f625e8af0829b088c0a64535845214d20c5c18b15c919d61018706865f0cbc575431f863e2ba218ec31d15d10c6618c8ae88ce708c45624337866e2baa196c32d15d519c65378af28cdb29cc579466b94d62bca333ca7515e519665388af28b8329b457945458a8a2bca17cc1f70c750b6600485c0806f00dc574428d85f20b646508c99192e196416c8ca1046a325c64c8ca30dca32146448c7318b60a3232ccae101e50b6616c86590cce0b6462d828d18ea317416b85e1051e0b5412185eb05a62fcc5898bf48ccf0b646378c7318b60a3232ccc6d18e6316c1464655834e09ec13146538512011406f46519a2a1eac68b464f86c20fe41ce464792f6260457f45eb8bd6301a242c4851ec518e62428f6085b30b64647428f851e30ca2f0c5e1188117e617582ef05c617e4503463781420a2410346359e7a3cfc2938af0840307f459782008a2314842888afc868738bc1a18e308c6735944138d668c6339fc4b78e808c5f0a640ea40bf95d20c5c05f83188c5b00140ea462b9b4209fc6cf46299ae635d46b28d671ab22d246a8462792fa2bfa18dc31b15d1189618f8b110635188e1588aec8c43161c04c82068c3f083c10384bf00ce15e230eca1b0bb1186e57683f90c332bb41b084210735185e2d2826283230644572461586c21052304ca89151a2bb4158849a8c0b10545ae840e8c072bac171844d0b651806517804f140d17e65178aea8bef0ac42b5849a8beb25ac4b38afe819f0ab4264849e81972b840678b11019517ce05085f18b0e081a2f7ca71122e2bb22f6c215041d16ae3a6875303a513462688af286670ccc57544bb8ec21d8c0e942dd89762bc2143c5250b5509de0fa85f684cf1d743ab81d28473038459280e6827b0f841ee8afc801717b42f7823904ee0a2c66382870016316c09e8c6305ba08d463b400b85ba08d41338c7b1922002c65545ef84be33c22f6ccf31a010bee12f8cee85170bec2f682d919220a2c1338c7c8bdb329c16c8c8d190a329464c8b2d192d0b661458c7918b60a3611d8c5e851708ec09e8c6484770b642f685ef05160a342f5823a8bdf0a3c61a45ed8bc2310a2f5cc03009a30122f4cdad000e36ba2f3cde7000a37a22f2cae91bea0bbc6fb45e39d76115c75c455b9e66143479a4485890a3d7c2ad8f5c890b121457942db9efe08c47c042919f0e00247c44267827a31a414885e104ce311a09ec2db0bc60a3c09e45e38bc23112147cc2f051e2b840448c308593376c57882c91bb1178661e80a5187d063664b8c990df21bdc0eb418980fe01ca051cae50312028c0c645df83ae08140ea45dd8bfa1dfa2edc00105d20a9c15045d9941e2e9c504451d95c210a4210851d0789137e78884df1e25175e4d485d5943628322e9c6890bf617da2e8c91f0c8618ea2e7c137014a204410345cd8d0e1a240e9435d86ba2ba22e5c8e10821172632481f7123e194c254414995ca1e640b6814903ad171e57685c7175225222e3c94115d905b6572853b02da1e622e2c35f06aa07522e1cae5111e1c9429d45bf841e081c04c81d5044a087c57e45bb8b0e16ec2dec553013207522ddc12b0aa916e673f8e8107ca260c57645b595e629ac5d48a7285670dc415945498a922bca2d9caeb069e0754020844e8b5b0f3c05e83d48b570b1c25b459f935626b40e9459b884e2ba22cccaeb08a6011c1964597889a104a2cacae9063e0a54251849b018a02ac0ea45938b52104a2c8c6b915c1163e0dd815b0b5209ec12b45858262081a2c0c1ab00e5013e46e88df03a50136027804d15c915e626484cb03a915c65768947174625222b2c25904c62d2c42c455f92862bb22aac217041d154e103820d014e154610c81d48a8f287c15883168a830e941e8853f92fe26140eb453d83f62c6c0ff450d8a1a2ba229dc79515c914de1638aea8a672bc415f84c90a63130459984ba809f013c30c8aea8a5f1bec37e8afe890b3d747af848515162bb2296c79d17061e6a295c56b072514763248aec86630cc4575451b9a3634ba283cd65043a359a018c03115d1140e4a58aec88ef2a6423b44ff8ac607fa0c9cae503262ccc1fb44fd8e221c1a27dcf4704523d2227cc27b01cd0f9673f83e51d0113a614480e689cf2c8c07044e594de2e8453a44dd88262d9c20744db9ca6399a26ccec7044e3b22269cf6909a5135e14080e089ab0dcc207422b84563dca269c22b1ee1125e24b8aec89a315345a0854284b7096c59f8256899f1d4455e8a0e89531a1c31d44a58aba152224bc39716a60e62249ca2f1415)) (q (ReplayFast.packedGroup 6 0x1ee668a87b91a2d204643782d0901f2bb404183e3092d200e73f83f51d011fee3d887788fef162c2be87d68feb2bc416e8b57097d1fce05080de8fdf16242bd87d68fdb34ec6a1453f8c220a5a0b1ce7f0a7e3a020afc16302be1a22004ca2b00111fae16284b68fd314a457247e784ea0a143d047df837606f40e84681835e06c40e8437b95d61a045d2837a8b17162c57847a1898e1e823ecc13315e11f5e32c8bb10ce11f0e33a81d28a6b068429a47bf83ae0e9446289648f7b0a0406f47bb9cee3a323dbcdc9056a372a3dac28102aa095a3d9c9eb13c61aaa3d8ca17143a2bfa3d7c5ab14111eb679e85291e7d1e862628afc8f2f1e5c578428385062bf23cfc41516be10423cec7410e8a074a3cdcd431ab11e6632282f88f2f131428984be8c83190417c47958aba15123c7cae10c9a21bc351478d90c61e023c5c587026618da3c4c27b01bd1e1e488890f15fd1e161058b3104191e0e42f87818e8621623bdc15b02ba0aca3acc217024e1ce23aac7590eaa074a3bac8b311861a920bdc27904c505262db868102f605223b8c46b08d2074223fc9b715e611fc578455586ea15523b5c75b145e281a18cc31916a20c723b4c2190132082a3b3cae10c921b741e2476590be1d5e3a888588adb15b42ab86588e9315fc2c6866a8e7f065c0ce83f88e7b09a40d382628e772a142e0408d811a2b8239cc20f1652084239bc7511436284a23ec2c50d2904b6096867e88f711f423d81d08e6b021c1c947338892106a298c53115e1155604f807b0aa91cc63a8861c8e5f2bcc54189a90b811cb634882f88e570bf417f81d08db326bc4d881d28daf231c35242b5856a2ba236ace8d1d1e0f947398e551cbd0d1e76d8eaf068d1b4e7428e988da3396c73a46cf9cb639ba337ce351c9518ae7048e1e8bd3382471245e58bd217922f3cd6b1afd177e6b58d8486bf0d7c6aa45b19a7e35522adcd3f1ab50c2e1858d2e868b33dc687425f84be3422181ccf71a110b56164862b1c6d0b2616485e71c410b2616482d506060d146e842c98592382a16ac4fb05aa1b646cb44fb89521b5c6c044a9886e1b546b6443786be1b4c6ab435f86be1b446a0435f86161b3c698430b86020c2c68e430184be0c04685425f85e2097c67c402f801e00340fa8047086e00ba039c1f700fa06f4039435586be242c48983550bbd100e492864103ee1f5433084a8869b226c33743278b62100a11dc23b064d0a3e11d8c89051e156c64f42f184760bc41a68c8a890b13ec24246e389f61b8a2f5c5eb0dc51ca67878f228e4f3c3479147219e1e3c8238fcf0d1e411c767718ef88e333b8c77b470d9d4a0d2a385ce7d1d251c2673d8e928e0f39f474847059cf63a42381ce531cd11c067158e408dff38b472046f59c5a390a379c3251c290a766c5829c8de3363414e46ef9ac635da376cd611aed1bae6b18d788dd334dc6a5400b8016349a193cc8905e108ee193823b18c10c9e62e8c7485233ddc14843099eea0a4217dcf771ef50b4e7ba8f7a85170a2c688400b8516002c689428d85a633ea145c6e905f60c9c184828d05163312374c2d319fd1b9e1698cfc85233de4148422b9ed608aa242cf5b09091b8e7ac84848c733d5c31c46df9eaa18e227dcf3109f517ae79784fa8bc73cac2f545e19e4e17821a5ceb706950d2675a834889b33acc26c85e31d81136626c8ece8c5738742f3c2c91c0d0c966eb83248643375419043079ba60c1a2f2cdcf06050b261a285e50bce37341648ddc8bcf179c6f545e58bca37e214ecd9d05390bd66cd82f485af366416b45e99b2a0b521a2c6d9068a17a46c9862b1b4517a62f48db08db335f436bcd690dab354c369cd3d0da334b4367cd190617341c180c25f19e90bc664e828e84bf156c12f830b060232fc64d82f084bf097c674455b990e0d3662e8c7084872fd412142db97e6090a148c34d05220b6c7c2429185223e321a6c34d0ab60b6c7c1455b85223e2a27dc4fb1e8a156c79d44fb89f63d3a2f5c5eb1e86156c79c45eb89f63d322f0c5e11e82156c79b45e189f63d2a1a5c34b0bc63b121a5c4d91da50d261a485e31d850d2626c8ed0868f0d1c2f18ebe868f13647664325864a0d1c1648de4868f179c6f943258bca3802190c321064a0b246f143258bce37c2190c5e51bfd0c1e183832105923782190c5e71bdd0c1e2f28dfc86070c0c18382c91bbd0c1e2f38dec860717946fd429d853a0c0c3158daa860717a46dc42f586960bd43158da885eb17a46db42d786920b5c3158da685af17a46da42d5868e0b543158da485ab17a46d942d385a60c941468cc3060d0b4e12f8cec851f0a3c190830305ea3302147c25f19d5090e16b85e1051e0b5412182d30bd517fe2ff803715c118fe75584291d51174e2d5804f03a6183c2e945ef8ab215bc2b585ee8b0307dc04d85808c4f39fc74085b90c4d18ee0fb863f0c751b161bb84490c091afe0fb807b00e51aee21086148d731764507852715d51476213851c8bbb1e9c2ee46b783ee026c0394609950a18222e8c1f70ba11a1e0fb86870ba11ad654f8aa10b0a2bc229bc1f50ba513065788a31145e14dc26044fd840613f2359c1f7013e01ca2aac1f70b0111e6093855485430004153846905410466101814f025e0462004c00908f11ac60fb84a887f709a41fd43d787aa) (q (ReplayFast.packedGroup 6 0xda4154473595da15ac39a458b953e162c460490195e228bc57582c70a4e12da41fc44505c6105a41ec5050a1a1d442ec472d8f9e191439640c181822ba23e6c60d12011ace48585c51226088a218c1bd06ea1aca004c9950011060e0c18aed039220fc41e423b886208ea2edc46906e20b142ed474b8f9a1c3c3a5867486330c6457443458dce0d123ebc7d715e5038e04a80e2929b22d44a649798a16142457e4977951219624baca9f0cb1036e06d8afc92e71f442e0497191061f6c3c643499d420d22202caf3136a10124b5c6130a75012602486788f8f09ac1328afc8e27074c13387250f8e1c4a4aec95d15e5259e4d48a830ccd257648b8a8912af1f2c42149518bfe0c5a4a7c91715e5252e2fd88408e271c4c33a46b18c861ac24a4c7d715e5251e3d386a8928b09ec1c04673952219ca416c1bf105911c620481d288df11bc23881d09287038c58a80e48bc3178438c49418aa2082a49ece051c1924ee1ac835d15f9039e0718b1701cd018e031806703f924d657080810195236674484d991b23a7426c41a59a2a069468b44d78096135a499c3bf1cd524be036807503f901a6034806f03f924b600f801704f6154a2c8cae1078a2e042c848298f4e20a2495c88510b124a664c8c9701f1249e547867286bb38bc1ae8e3086b338c4717835915d11b4e7178b631c610d1e36983468a972bcc2a28b6d0a95147e57281550a3d24862108aec81e703cc37b8ae092372bc4265812b0fe91f263e486630c811e6613d80e285df0e243cc410b85de2ba2082c7a1020a042c2bc491181860752487cd591add1eb65708c6f0f59243603883d68aa3085c2a8455d86d615742a746a795ca1e8c39186a69213289c51685f4920f00cc18b490584f6086c2bb80a104191d163088745120717ec13b49018e8a14da2c2c5870b0923fe04e867a91fb235c779451f8a3e0a6a1cbcb4f072d23ee09887f491f319240eb42af855e0752046c0a107a90226044808c91ef00d40664625823e07e2060c0c101861892476cae905621652105c20f1646082a475c27f1106028410348e985120a6a472c0e100ca037a0b8c8e5053216b40ea414b828205c40a548e79c3238ec702862a91cb03ac04b80e28193031c03480c891c7114c470c0a1079d236e57482ab063d226e09b82dc81df03bc0788afc824b049433f48418e36286c3bb481991121e0a3d6c2f1108d1c362ac882c8de72bb4043889b0ad62d941c942238446075a31fcaed1512210231acaed107e1a7212fc6351a062b8440c8c6f04be2b94328851a8bc318fc38643478f5a18fc1a342db85b6178226cc63f09b11b9e31a86e68bcb1edc2f243078f6e0c1a190c7b706410b263db86f2851b18d4146428b8c6a0a2a121c6350f6e090c164435f8c6a090c1af44378c6a090c21b42d5848618d43db82d51c9513ee31a824309f512a61218635095235fa180c63504860c02178c63504860bc211ac635048608d2374c00b0dd117ae16d85ea890b0b6c24246e385b61b8a2f1c2db0bc51c763d6871c8e331eb438c43498c7e0d221a5c63f1d4e0d2a46cc7ad1dbd235e3d68ee091ab1a3434781d291a71a34347829691a304c433f48cf84f60fea466c1d105660b141e748cb90c222ca464c14f02a60742462c1d50af20ab424e48c195e204cc10748bf82b605740e848bd8a0e35ca455c5dd0bfa1e9c45548bb888a103a45cc04703a122ce444875b10b122c648e891f03a522be1f480c103a922b63bf88ab97261de224bcaed06c20fe424b48a99c5e0d5471848a795c2109c452c033018d228e574803306310fc613f888f04190fa61f483f115f9228657082690195227e35c8af0913b0ba417681d091372bb4043856b0721226657987db153e19aa30ac4230c291ab613486ac912f2af43b546e599321b9464b48958b0e04cc10448938b520d8a446c6d903a622d44e5488784f60972185c2430c6a0c0428d830b0ca23412440c33d067e2bf243fc34f057a0cda066cae101922c6c066487195ca09e4099819083831f440e0827904c121ae7018e0c90d308ac36f84d310b9219e2d785a50b69215e1758839884e11b62368412801718d4679885700151eb676a847f1dad18d665d812319790b6e31a8aeb15e23cfc3d688388487090c2ff82da8c7f18fc5744865886a2b8242ecf7d0521215e146828a90ab145c280485395e20b1c28b84b6807b00f40188678850f0a1c57845298a521464505484f82aa055c504484d8a52146450843d9857e0f7c1ec4847993203cc64b484395e62a7c3eb484195da0ad4326855e907f2e24281483d8392060c34e403b806200ec33c483b8a32140232fc65f0d6120e65178ae4906f0554418c28104b51b8628685ab091d0e8657086e110d60e82154c2a9106120d65758a2f0c2616da419cae500922b94292813302a60a6a418c2c30d2910d6418843515d120c64c58aec88bf117c572482f8af21142057c4b7097e0afc05781d4856f2b943d18723056d20b62be854e9057026c039400995360022414c7a303ad209e78e8f1f09123bec782482585da0ba43ef482391621a920d1cd150346345a40fcaf10252132c228481d8ca23414181423b8a1608ea2b3c7a10ac21102147c2b1062908ee2b38230846b08ec11a828e90370bb4174868090330b6c01b8242902f38e440ace0d1c45) (ReplayFast.packedGroup 6 0x104a36bc8b50dad29b640181d507df39fc1f78e808cbf190c32f4a6b81860f42534c969132516362c6857d0ccd05ae572875b15d6184c44489970a7605240b5804e947b2ba44c78a3c8f2b2bcc1b587948fe711243f94a67840a075a532c12b0299298e4fe8a030b810d8e1b08362906b1abc2ff8835078922ee1bb88ba82bf06140af81d694c310840c24039814a1a1a018c0310071242e73f83eb1d0105160a286a08dbf242c0eb40db8dbe134a069c3170636034c06d4a418ade2a0c24d49af8892164a029c04d00a521762c38af08d6b1ad442e425f98b6290412f430b9482316c185466f935e19ba381c9af0e05136e4d784da86bf316c520835e886f316c520843689f7316c52084fa8953316c52084a8846b316c11a451b9482146a374ca410dd1002e520800b1a6e3532115c6b50455134e35a84d294bb26bc7274a5b948234d252cca411a65295e4d78e5094ab15bc2ac85c094a70c7c14a80c50aa1294657485150af2263c14a4a13957a1f8c3f2804f0976284a01cc0390cf121a6226840e906b10d418b44d5932e20d216ac44909a9090e52089af18b6090c337873f05a91b8e35a86e310d1293e09888ea949b001c57e4a4b94361d445044a4995ca184c51786aa8bbf177c16b4a47826e14ea0fcc11f03f1017644287c50ec900ae015805d03252446038805f1221291609987388e7f38643698e1a8d6b2bc47b285891ecd18a66af86288333113413d8789008e07443ef86b4827b1cfc0cc813c8eab1d5444488589487042c20784488a9706cc2a54a419a5206d469548bd9aa2357445e47ad884e1042372caf306e615fc251caf30dca150a24fc4a3165e127a178cc5b14521eb463682f09453109c5144a3f91fa3c2251ec5ff062d241e2198906947700cc2a34a3984f6097251bc5e70bc901ce04f836700e50d1e3678346946b0ac424c4a33931e105a379c4330de528c622684129453113420b430198b6321442383008c6f15fc31b492186ee245c4908416842315441084a2398b60bc43d649d181422742422c8771c4d20060e8809f079d1b965ba8548845f0d3c117888083f704840fd42f185e208d43728c848cd311144ef447b8c86074a1a6c27f1092096a0e7c26f108a096208cc47b023105460a88801039e19a4552834d1551287e02b805f0635286602880290635281609582128de72bb415886f2819f0ab40678b2f0945263e20e898e84470fbc4bf822291c3161c47042af855e0fe450281d4942b0b1c2c388e2941b0f8c04b83d6940b15e416f4a019c5e171471849f5814227d24ffc2d71ade360a359ce2f0d6638c24fbc0ad03a927d61e78b6507a116162c2866a93e70fe41ec83d5012e0752072c05f01c91ede1c9806d07350b5e3db82d68bcb1edc2f242f58f6e0bd2378c7b70de10a763db829c84871edc12142d58f6e0b522c2cb9d0ccd06ee2c281ba8447088c0ea44438eb6222435540fb888603ec07449eb84f2095a4f4c0450cf1278e050879893c315ec2c4866c93bf10841b0841a8ce32bcc54489170ce12776345886110b1276e08a811115ca184c4ce49d98242132c250485d9cbe39e438585e10e3e17ac115885d09a61b7c2f18f1d1e1223f41a48e8d0daa275e3188e6a8fdb35cc31486330fd926e64018163000615e22a7c5590af60dcc0d9854e83f315ac0fc49478a1a26e423f849a8c172b9430589468f8334543e08d1692272b94309888902d91a6e71789131c611a6634d86991159275630587a70d55264e4c98aec93a71f4440c496f81020342106c96f05bd029e13d820d014e081a0ffc21703fd02ae05584a2932723e41d3496995da25a44c949d184f6081a4e7c10d02221d0438887250f8501be037820c936326c427e49cd812a24b24e4c21b042a2bf24e3c09501cd18ee32b863a938b085c095820a913f145c44f49c395d60cdc58b833290431f4c3ea81d28cfb1c5441087a30cf92706575852500960cb249acae101d624d24dfc52709d6283a4dec3770cd5107e572827902aa107a4ddc0a108920f3a3dbcd9104de363a145c7b7051626dc686428b8516348a4dbcd151a2e341459d8d02935f391c1bb8e448a4f149c57847c38db21f0a4d6c6910d26074a4d3c13105b924be0ea8551010a018e034892f00c602ea4d2ca111732281a4d1c4490531268657882870a4a0b1c5b984b8933f2ba421082b1052910661b08445083110a6344842915d110661718418933b2b94133853a82f7069c0bd4757957a2214345875693371a2c42c4999945e118a4cac7a30e2e1df24c9c8b70c69262e087898a9323013c3a2498f884a2bf24c6c26904b1106621084188343048424c4199833206841fc498b8b5614da3d7caed07322c841cd46ef9506235a2a5caf30ab2152a375ca1b0f5d1a7e37786eb1aca359c6ae8d511691056634f81590d45260613481b304c5235e57985c1173e199a38ec6910d260a5a38cc11f023118be15984490b5a18ba30fc61f15e10d2e1a5871c860f0d2c38c42d785ae0c1a3dbc28b1a491c7646b871c864b235c77a432186421edc1928e16911b0c847094877864238423f4c5ff0efd149e2938aeb146a1fa2137c26f10ee2b82389ca83111902be0578af08b3f167c38942ef82220bba4bdc1151366013c15a86a491971a2c46546e18a0a1b82460c5a904d205540bd42a985e6)))) (q (q (ReplayFast.packedGroup 6 0x1c52483c90715d1135626a8aea8a9f119c2a7444388862b92083c107131525ee1f1858706c2111404c82c707b50bbe08382ee9183044c4bd4873834e2302339c8730ce5073e0da81ce8bcb14344df42a988d20aa2228c45115e10d7e1af85e48d6f01ec35b4581808203f4070408f80fe160203bc08f00ed249e4c48926895312a42f24aa585c6109c5148b6f14612a8e27184e103a919ce4c486729543220c54cc7c510b1019e1038067041d177e6b785de94ff0dac53c48c39186154215cc36b0571185e0df827b0c2d11be23785448d0b196c34245e78a36156a2cbc2e30b2d0d7e1af85070bcd297655a8a7f0ccd29361268253040d242e4858a4d0c4d18de71d8a5c8a3b0e344a141c58b4a14720e1c57b0892028431b81c3038a194c4664a9586e616943bb4a9395e60a5c5384a918af21fd2547c47f08ce29c2546caf313da235a545c36114f3108420b49db95ca223c4ed4639993203f464b44d3890a0b6c115863905f6134c14846f7992e03fc37b4a7195e62af423d4a638b5e16942e08a8915e5280e50185e494c3112420b4a5388920232528c28901bd128e57981bf0b4a128a520c0a10512037a51ece191c45284e1928f088a3b1114171851c94071fa42f346df9c0a2ba45758e1b068612aa34dce2f1c621a6c36f48e794ba1b4c473454f8b4a153a4fece23125927e602282b293b71c944ed43cf88920f3a2a5caf308ce152a4f7ce7f1d020fae1f583f315f9152e2a58af28213042408249ed936611d432f829693ab361c17a49d38b5e206e22482b30c090fd640d846c84470fd411149b19a3e29624c8ca0b175a281a23ec89d08f920061598800931b0cec46d46ef95e626a437749738132084a4a3c10b094d24b671c8a5c91d72bcc54487d50b8120e6171883891870d444e448b38606146a327c0870c9d0f3e04e83ce84132cf4104483b8892181241ac51b1a89208e4a38a0a902f16b42a847fb911225aa3f4c51b0b611ed673f8e811006088a3bbc4490c091dd631c84d284472614111476986c2105a3b3ce3914ba397a3a2ce7311b10b5e6c182d68e7b146c6a28d5880ef01dc33d47378142029a371c5e30dc51bde0808afc8d47028432946958ad22bf2160c2c10d2919be40b8a5c89f713ec2f24661813a037a32ac27f110623ac59e80a1041115964ea8ae48a8726b40e9860f04ed00be019802e8a3b0dcc213841a89ef028406f44f384d21952278c1d309d7198439644c78686380a255c62b0cdd129e5748427062d11ee5798a8912e5118e20984dd085102ee05d8af3036602ec57984f109e60dcc2a1857b15e10fa60da827b04ad02ee27884eb09ea13dc2798af10a1e14541f48ae9059629dc05d87db14f2127c26387c70ca902ee1f48af10a2e2bac28c8ae50e8e02ec46984f309ea2ba453b868d0a2a143c27884eb09ee2af42938851034e195413587c7139215d410581370956127c39b89b1009d107614b85b487d313dc279825b04f50d3655e89d2817713d405d84f314e213d405d84f316d629ba12cca7116d629ba0b0c7590b79037604a81d481a7122c3fd40bb8176218c13784f709e609640d340c584f6095a05dc1a70a3a230c41d874709e213ac27a84f709e60d340628745017626a44fc829715e2127c2b286430a1e1454263826504d228f435140bb95e2230c41d87470a4e13cc27b84eb09e214741a684f5059603141f489910f6a096c13f82b704b209ac4c68449017627b426e8a8102c2127c3f38a7715d102ee27b84f30a3a264412d80dd04d6099427a82cb0e8e13c4275852708c602ec50d8a1d15322a7424f8a550fce131c24d8227083a034a0b0c7451506058457481d70eea29844e7847a883b048c24587e887d31124050827b04b62af4459873707d20a6424f857915e1031628e84f509e60b2c224874709e213ac27b89fd140627bc2b289af081e0b54574826b083a0dc41ba8a630e5e290424f8123023e04843bb81d10bfe0c6c33c80c5143207541f4899104b61f9c57843e9812e1d24496434d8a3a230c41d84f109d6208c3a2834d135226cc578849f08ea161c25589d0869b13d427984eb09ee0d343b386490892028413d87990e7a1bdc41a434d89e613dc28e88c3069a13d4165883b10461d143a383e9173e1f6c57884750f6a09644c682b7017627b4540876887d31474461882309ea13cc27b84f109d6149c13d825b157a1cdc24f84a715e102ee13582650a2a143c28e84f509e60b2c27884eb0a4e118c50d849f0a9e131c3338a3d14a22904357809701f20fa40ec81eb0175208e27b84f30a4e27f44f788dd1426208a461c4f109d613d427b84f315d6215457847678ece09a432a482384f6096a3b4c1d71186208a253c4ab098e129c28a850f14a61da41388a5094c31a8c530895090772b9427584f109ea13dc279883b15e12a1e2e981d28eaf1f6c3ab45d383ea174a529c73904362ba439c8215131e294a4c8cabd12e119d6392867491231d1c50d89948eff10844764715820e264235ec7a30e2a1dfa28ecaf303662bcc27884f306e6150c2bd8af082c319242b8816115d21af428e895090fb21f444887b095031e9c2fe877894f313d42798abd05aa1cba53bc43f083a104a05cc0b914d529d64d18a738b5a154a40bce1b15d62ba47028343102d29c621a84108c23184413b4a6f886a) (q (ReplayFast.packedGroup 6 0xcac19480de8daf221c59c88ce8a93237436b454595e615142a448018b0e20020cac28900960652270c21b09c2110257ac03b03a12bbe57988b108f52b9e00f801715a7069c2dd48f394461e1241dc2c707a11c364ec8b51158d17be159883a862f10a415a83168abb15642f78af28a870134309827b01bd12ee1458cf3051911f6159847c88e706b4386420b88e61572061c4bb0a8501260618ae88023004402440b195e204ac10580b10fe91b8e47986e28cef1f4433b42bb85762baa36cc68b0db112162428af28eeb22143ba4135827204d2272caf30cda2eac2e042e189ca2bca0e4c2e10391249e13f8ad290eb21d449346b783561ada275c91909d504660078118872f02141cb4ae38036005c0d14a35804200740d143d18b0e0f422eac7470ba90f7e13f8885040d0aae57682ab07be1eba304c56f151218245768b731469101e2938af10b0e101a56ac52703152b4601f80ed01d12b06144865692a32bc42c38532902f205c10943378e8e123a196c33700a20cb232bc0a1134518f631e86568e53271456587290c0504160828aec891b2b445794487891a121c4a849f78a4e283a46dcac115e5232e0c888a713ed1cd6137886304b919de55e88ca8b47113456a44bd95e219dc59a84bc8013222c004455d8b4615f42ae427791be09da061caed0556236c06187ae87272bb41588734854b020c084c579093d041615283928207041408481030af1210643788409593113402588e480fb2bb4211807d072526ee3ef82569167113420b48a7832200b414d470b8af214c2161c2c315e50cbe575852500960cbc4e04607914e0742251c8630e8622aa161c975175e2262150cf510c0d072616182a082ff2bcc1b984a2825b05fc0e48682817b39e438585e10e3e17ac11580db0bc63c7478488fd06920f9474640a7834e053c08f812c811b11241b9827b137602340508299017a029c0ea47859a062b94679865111651af643786bc8b672bc456481d4885f0754156842e89b33a2c26c435b81421e12093c217024d0d5e4e285b286a7085c10c835706a60d6c0ea4adf83aa0d3c15e89c295bb04cc144821295b701342db4ad9813a19ea2fac7b70b290f5643c888b0be90cbe5ad832e80cb01c403283d480932324024439795da0e5c1ca47ed9a8622f46af87ec83371eac0cd8ae4873b0ac41ce4ad78566238256ac1d1008e2392532c579130707542a88a648a87013c2a143eb858a2382003c97d07d6260c00343f387e639fa528c4490566103a254cd510951140e04d8a5082eb0ad428140e182ea0382432c04503a1195e32b82f8885b10b44324ab380fe19ea0d1cd151a2e194457281a315652b4e05286cb01bd2b463ed866a959f2bc43b88530959b16742d08afc910f09a40d388868c0f3bf43038af09597005c00c801b0c052b262bc82bd0ced2b1e09084cb0939126e5798a83093517c609985f080c72a9c03146d991121e3224dc6d90b8102ae055849a9533221454c466795e6170433381b50b152b1644287db13352b0e04e8206958312042e042c186e20b0215dc33b0575288626d8704924f2884493422f86760d041174abf857a0cec19c4283857a12e2139c273050508be119822e85770aec19b4995826a2a044ca81d680c7154403181d49337218c4cd497595e61f6c4ba4abb83ea0a5a55bc1550b521402559c19b03a90e7e144839e8087010c1984ab18dbe39824bbcaf30fa225da4b3c96715e513c610f88808713010c19c4237871213c2119c23704660752093c12704252abe679881c828f17f4357814711592ab60dc86be80c702040314197832e0532555c133040d243e09081d485af350c48782d6903b0d144d8881d1229271e07589c695532bc409484cb0fe92a9e10b81210a7906760cb819d03a9169e2d38abd15e52a8e07580e294e70a24050844902e10bd66b782f481fb326464b80fd14e511f623e81d0940f11fc5034a7392522a8c37b422d845a053252ec2810cc1208e511882281c305cc070430195c231bc180490b9c7a1c0a319ca370c66230a411c34513610bce4118a0685830bcc16043f39d020fcc4854a1180f629724fec427107d1d765758e1b068627f203bc07703a10a46508848f0eba0a5a115c22b052102361b9808c8abb06b42ae46f78dee3262046c4490119297647f872a94b722347134007800e2bfa184cc990a5e325a046c57f01190b4e16983088f2b0a24050844914e512163ca8b77090926ae44e82b88a8b2ddc2a246d793561b5a52cc8130a75295e11a8302939f38f44c544a588421042242c36b09490b6e7788f051e3e178c24282d305b60c22371cae511ba013c47a86e2933b042c23645ed84e217b23bac7c513b90b6e3ba82db1e3212224c9ce791d19134e78c84d2918734ec21b8a370a0d0d5e4e48357118508be117822d1101215e00f8729812a154a09ac135022e264a371c7251339181e1928f0909123c7439486e2838f181c3554119838e004c08c475790c61d5a38cc1150fba273a378c5a910ad06be23581af0e310c863788320853b0a7419042c98de20b2217dc29d059108ae11582fa85a708ac169470394ae1c0a4dfca571cc9262e52b8e6285170a2c52d42f59b120bd248acd2114b116262c48af08c9f108c327466985c619a238aca5d15e50fa63e883e88daf245436b410d821a) (ReplayFast.packedGroup 6 0x41e30781068607155422482b3084e227420b4301963633cc14641c5957a217c3e287810ea2234c3468b250c0100465758cf3051a0a2c0058011154a2bac0088a3119e62bac00881c515e62cec40e828d0516249c1648d490c52351445e830315e62af444187d115d60b8c5148785136626d43c1865111aa26b4180851a86072bac6798011038a2bcc146828b14fe249c6a482c91a0600445758cf3038a109c1468629167e095458d86511a8a146c18182351446321433d8c6e967f0b8c2364a31946209545958af0954b34ec6a3869f05921fb440e8235144632146378aa515e61d5c584cd510a0e2c2259dc2351446321433b8c6e94ff207411a8a23190a19dc63749c7829e05ea173c13313410046679828d05162bac0088d7b05f6249c40e82f115d60b8c58d814f05cd1bb66a8800b0a0e1bb2493c00b1a921a7a3ecc46111311e1655e89bd0fb216244d0467b95e619dc178c27b07f50b9e15982f080230044679828c80230034173878505f600445728d7b059212ec213867b16361d0c11a8a231a921fb445e8c8518de34ec3ba85af0b2d21963a185a515e62a4c14b8b2511611e1625d800b05ce003434f8d490f0a004458d478599e60a3233dc6e70516002c0068cf3103a352434f82c90c5200443c28d4485c315bc2ac82e089cf139c0ea44a995e2153a21bc437095113d629384f5091d140e1b6808e828b113428140b995d20ab405c831a8287050c0a2463385c629fa311cae906ee245c31185f4895318cc254462d95d20ac448345038096140a0c6c9290c7218b40c6461582162c1457444e990ca249a0dec4490c29024601f84e880f301e4048836d037a19ea16cc58305b1080600f801704d2154404081a70401239e13d89c6878f0dcc1e3431386260c4424f475d8eba239c496416582ce059406f4077856601da273c05100be139a598c09700ca250a597c0a108a6039c038883a8c6f26cc2ec462b925a18dc39f862a965b148416c439395da10cc1c94b2b95ca012c29288e88cbf1764504810b054514ae3f0865e80ff2bb403f852a88af115c20b48a595c2021c219826911492ca6578812b09960b72593ca9f08ea19aa359c565172a182a079cc99192e24a407986b2964b1c942044b2383ce084a590c10b082d25f673f897d1d01147e572804b0a3d131e579891712ed0a4e50d829280eb386c57586f50e02131c43b406b80ea01ac1cc42a395d611141514b1f9366174e14b89b50ba51b6e30986da9587162454f8ac29463109c1718a30963b11241b8840e906f16a441b496f81d625ba58dcae51a0619445894b198fda275229cc5890a7219aa4f5c1a7043a083a479c8c913d51fee3fd8ae48a2b143c28a8afc908f005c00f892e872f0d841fc839703a916c647985b081cb039419c425f990a2b84423825e8dff2bc415e84c9097915162a28af08deb1bd437f873f1c4d2c5e51183028db7265c36d4b1581d6025c07448e995ca04cc474472b8e56103a589cd0d1361201e44e84270821201640288070a752a9e2b58aa6824b11ac092478191061e02147c7510bb22ba4286828e815f229c05781909623119c416427184e209f457e4b0f8b520b2a586c44913c5202635588090d512c2e067855092db2bcc55e848c85cb0b944b64b099aba35ca33ec7230cf91f06517896a8f731f043dc42bb888a0aea57bcd3b0a0e13ea155c2ab02c129f61b0837306ee2bb45798abd0ddd1a1655e8af280872bac1a78525008621fa199c34f057a0cca324c6490d091e4e02685270f260a6a533caf715e5297e19d8341125d07fe09081fe9497232c39c4a438ea2266a4e5ca7d152e25224b5c96b15c925b62828854824b047409249318a1a1414507431d80b20c721ffc56f0aae13921c8caed0ac20ffc1c8490185621862468c50501761402342c6dd12da1a123f5c1330c3d1f0e08f88d08f3b1fac57846f38f3a19d2375c5871199101e3798aec878f15ec1e342c5945e2bc457282c5080d116e091845a89fb027c2f8413f94ce247448f89a9027e1bac2d7837715d21dda0a5c2790be104fe48e891f14ce16ac50d89a906ee042c0a58a5f104217640a0813f15d62ba42228b088297052c2d7837715d21dda0a5c10b123a247c53385ab143626a41bb85d915d6111420b8901085a247448f85ab13521c6c27e87c3029604fc57484270f1d24065338a1b123a247c2d589a90bb204dc4988a1b135217645758a0f0a4e2bc42c382c7120212e45b9493195ca2bac578858713411d2e5338a1b13521c6c54287d110be2af45258731099e2bac293874b026e290c1c5893113962bc42c38b0c948704dc222810b0fa20ddc521881310ce103a521c10b06ee2c2c39c824d14852c3616384cd09712c2e12988ba8e97299c55e89a90e622bac2228a4b02161f4448e891f0b560ddc38d874b0f86052c09f8ae91613105c213842d0f1d299e2d483770eee2ba232ec65d12da2592008c03300211ee63dc8a67034524ae3ed892a960f1d443a3823f13d62b92136c747047e1d44572827904c108c6136823095ef26a457b4b0588922a2a581c8cb0252075224bcaed0846125a580c27b09ed2bee09b89d095f30d942e0449b95e6247424d42ff85fe00c24d1c09d13452bde54284e4956f0bac55b48cf85d61eb243fc87f03a908261048206865709a434082608653))) (q (ReplayFast.packedGroup 6 0x27c05985130af62bb41b08421056204f41cd8561078a2bf4176843b082d15ee326868715120e2c58f870f0ba5153602683ba878b1dc40e88131023e19fa0acc5ff02b10eee22480a10f1100ae0158aed15d20d843bb42c58af6119c2a6402b809a1e44574827f058a221401542c5809a2bc4574873304fe215c5c886c10d920b14036402b8892198457885db0eee1ef446482390d8a23941dd83b700562a3c38542c5809a215c3268861157a1a1c162810b04b211b421383c490af112405087888e6714642328505156d12963e182ce88a70d8425242c595e2161c09982e715d62c7c4d2879302a609442f8809f11921dc416243b185d6108439943a987520ec406f432f95d60b1c229832e88f3162423c85bc8123005c42b401b803600641c6809089db11fc276850d0bb126de282850d0ea228221cec56b0739253648e8a83129926c61448aaa930315e44c049a18b6a12a2273c8e509cd25066a8850714050b5e28382d6924f356443fc50713fd21c669d891880df025403744f7889213da429c75d15d10fe63188e6b1ce50f6e1fc836107b5039e026887e80df01bc0734125824a14cc0ea451d8892147240ec54f15e11cfe58b87e9146e386457584ab01e6090a39dc9870d1110b621684210abd09ce139825a8147149405146b58e762bca34dc26116720972319c5250096113455f40dd81ba08422bfc69b15d20d0c575457794022ba2277c90b05821c0a270cae903aa0d3c25e449195e2132c24844bd884e249a248c12b0971107e15882ed120d0d9e163858708a627d2196c1d10ee2047c2fb40bd9c0a38345748e9515d6386c337844d1c461f2472f86331ea202f20fdc21703f502f677e80bd0d690b3e4e7881d05831cfc711417f808e0b3a0aac09f06ce2aca072c57709c101b6579857f02fd010657882c70a2e0bdc23284bd00da15e40208445065a16a42c38853026e0b9c5728747145e0e4c3fd827f01ca13bc24882c102aa26ea072caf10a2e119417b85a90a020bdc222877b0b52103a020c45300820284072415582ba00f2036c09915e2161c20f8445058e01b41ed837502aa2ba220fcaf108622ba40aac5a908ca176c45f82e4805b2b940aa8871005a107a259c2bd096a12cc4a0498d8432262e2bc8b0a8d2b158c34a498188ca127a4bcc8d70b8206d43c5493581421e2c59e8894922b245457843e787ce25e248ac1330b0e26821a2c345136224544db8b1684af0a0412b417b919209a40bd46b59caa2bb477e86b49257155444e4927806a0c62271c49909c61f1a48cc5e713fe141a051cae500960a04051488d888a0b8c54542bb95d60b8c15d44bd95e2145c25e487f809614ea28fcae50502147a323c647105121de3c288bc90bb2c5c3f442cd80960b321fbc13d03220fdc094803f07f1216e1bc882a89ff2bf44e484fe908f12845a8849c904735442838d5905e90b9e1738af0846b08d44d88915136e295a12fc25f16351ba667986511045036637480d883c7156c3c2869f117a078a3f5c7eb15e1207671f898a8f9338fc4df47039c7e1c0a3e2ce3d137d1bd644686f48f87223471447c190ee1bd225dc4bb1a8d1e5625d8d48801712ec005428b8516351a3c2c28b1a91156e145800a86170c2c2ad4783861635121a2ca2306891b9e51186e6846b08d41a2465f8d72197a3c0c87f15d51d2e5818ae48e832c9c5794147828e2b82376c74310f2216c42c46b78e822c92359c0a112891a463598ae48cf7007442341a983521f0a31dc98d15d113862b184e08937044c24d447388ce11ca1adc58906b505462c4815089eb042c27a461f923218ea2c2c58515e5185e1ba88fe8a57247c29545d39162298a2c9cabd0e3a24aa28dce0500210ed62248a4085472bac17182a2875f24943e440d98d3e0362178c37713f90a761bb8a7115d9078e4ea829c81b32c6414e40cb86d20db457883790ee21f7c098861e814f0bac2c940118976002c17880111a76032c37880a681971bb417d82c91af62c246a480cb157a2abc11a8a23190a31bc06c84070b4a1f4452186cb0db22b940d38a890d0e2c7c538886709ca078a06ccaaf046a32145118c6f0fa21b64572826902f6271c06c8153038a15543e88a430d961a1c36c8ae51192227400082cb0ba611ea178cd470d3e0bec1648d7b0fda0bc2083c8df020d0bc617880cb16121d5c642823519e620721c9c7c115c90c0e019815306030bb44f442f198de288c557425f846a1b9a065c0cb163633cc14641e386ee1624224879501420a2456841c595da0de41c940d9884e3214140898102a6053c1d783b5082a227406c8aac814f0bc417d8d7b059200440f187511a76217c55e80a715ca0c045178aa1038a35243148d4504be276c38e86910c01078e54a8af281972bcc13485a50c2e271c0a983af0d6e22741da40a78cf62af413d81a71a7609a4065875703c62af469d87c512ba0c0c576839308fe234c1bb80a70f922aec1bc41e38142146c0228af10aaa11240d786ea819724d4050840715e221740998127042607a40f181e7019603b41c68781157a1d2c3774781918a15e4156847f107a1262398cabd13521cc233dc54f15e1146e2248b00860734ec54f895d137a0e4a178cd3b124e0bc418187c5157a2abc11a8a23190a31bc4428a4286072bcc54a42f185e20c040a9814f0605) (q (ReplayFast.packedGroup 6 0x94622282e313bd091636a81bf1ced070e73587090e0a39dc1f28e55094906fe3e282c10f91064664c86f9192d004e0098af30b4a004c57981bf0dc9061e05084490ca504763ad84928213109c53040af8ab209142174059990a188201cc449082900a66828b168027004c036402386e60ddc397401b8b4a15ea009cae9002600e4578858702661f4455e875104f202bc3ab89dd0bb6061c5738013007202bc33b8aeb15e22af43a88757023a006c28685290c29006e55e87510e621d5c33b8af1023a149c21082b10036008c23f8b1f03ee042424f810b0af2016414d4023934a185200dcaf102662af413c84210cee1d5c39882b10322064c293801b08fe127c014857880371d441b0827915e217644d2810b092a151c4cf8a8b004615e41d583c10035061e12888c9013e0f7a08ec27915e2161c099882d1496229c465882504a615e444a857f13bd00a60148051062902be5758ae108660d84057880f02330e2c08c40af957a1d440398af10bb623241b08433056209e442f85870266070c08e850d107a1424276850b0e3a164c4a8834d015e148c29484f50b962a2c18e8253087616fa08ec1c3157a1d441588073023a2bc42ed88c9086609e42c381330fa2251c0c382b108d609dc3b841878536061c057429b95e2176c46482b10b0e14a42a38315104a2274030812484ef227448341c3957a1d441588073023a2bc42ed88c906c210cc13c885f0b0e04cc0e1850d107a1424276850b0e3a164c4a8834d0322064c291852909ea172c545831904a610ec02885be83872af408e87d1128e061c08e8af10bb6232413c81330322064c2938af10bb623242c38947094e0c544d28825113a014423f8124830f206438e876a823b2bc42ed88c90b0e00cc01a877108fa1f7c092402b95e2054c46487710f39006e578858707a6027c567401395d200ac5758af100721cc4224836100262af43a883bb0b0e00fc14d8a0d0af2061c1ec84210c2a1aec20b811d03ee0f144d2852704aa028414485870266232c4128adc802700e457587310842112457880a106c2161c5068751157a2b8400d83b514e615e40228417023a004c42d4187830e207c23f86150ed500e6578858702662bac3e88aed04ee070c3ab8279020e00e4458870f13d6204213bcaed15d6104413b838b15d109de570841101420ddc2248af107d60ed4022858714e6085c3ef8adc8073041c3e8875715e200e4083827706e611ca13bca930d62029436441c395e200ac0e1891f078a2ba4144875100562af42ec82771269070e5788ae90776011401585db0386183c1cc41c38ea204cc0158abd0bb211ec13b81c2878b1d44469860687331f7c3c5438b8ea2217c48f8af10bb60e2c2c982970d9207d404f87df11920f121c5cae1084e2bc42ed8abd0fa2247413c84a906ee161c09989a107161d4442f8a9910260ff44d6438b892a027c04c88c90716149c517882d0732292c2358253100d0e6625b80af0782166c3b5438b95c2109c2ed8abd134a0e6446f8247071512562c381330be22934412846c88232bb4208811915d1104657080a115da2bc4547895115d2176c28e83b501420a2402285870fbe049a08ccabd15c21f4408c8af10bb61d4442f85930d92029404f872d11920a5c0fa87df078904662138af1151e161c099847b14c60dcc58883990a4e12fc24a811908211b2613c8587026608222cdc59b16411afe3ad8aa086df0dbc57c462181e613ea307c75111a6181c55e87d10eca153c2e8891f101625da303c9b5052e013c48142778ea21f4455e860710221c3c3b9854f15de1a3c13b4607957a1f444d0875110c21fe43fe885907fa2a543478aee8aff0f0425c42a586e60ddc46b42a39c1e388c3ae42458ab22762015c57f048a2af43e8802b14850a6e1b0844913e500e654487d1157a09342d2825315262a3401c85f0848b2ba455e804d0ea22bc4570885f0afe109c2ed82a30c26183c099858704f20a6c123824504821e4c0c9839908fe0a5c2c9853303ee188452280ad03aa018425e82ed07890a6e55e87510afe2bc402682a30c1e2b843e8885f053626d438e829710b21b241528406873326744d242a591621cb214dc5db15c20a6c464825106ea027c35f429b957a01343a88791054620f413c81330c1e184c2ed8ae1084e0a6c3c981930a462694085846d0b4a16741c58aed06c20ac409e80730c5a267c1cc877105490e2e12982790b0e04cc42f87d1157a2a244d08aef04061c3c1fe8813149a291404f860707150a8e5758525054520b657882bf099212e23c8ca1b1352197a2bfc04d077504760858af1113a11ac08e881f08aa1434294421d9ace08746b2413b8042007c2bb4117822e046c2bf4139827204ec2bf4789802e00642bb47339c0a1292385caf30fa21c2a303c0890c0d104649584108af7119c2bd470b957a299a1cdcd5107351b0657482e3068212f2343c0f3125919fe17685ee863b018418e462b906a208a2d9c849005515ee1b585571059158649687c88a9b0a5c3ec4295955216ca084c2950211129670684a4859f381442282cf10fe383211bc60f046d0e6e41a892685cf20d42f340b38bd218aa015c02b15d601b6578858705cd00ae036854d0c1e1e44364802b009a2ba457888850b0e04cc2ed827f10c2094c2d082550b3a293452281930536) (ReplayFast.packedGroup 6 0x33cc58b89190e662bac3a38f2501b20c5426d80491c320ae44a082a31cbe06da15ccae5145e1f843ee88050a7e180200dcaf11cae386469d8c6d0aae350c57286511af6340c6798b1712322ba4576804903720ac4210807f057225041518e5f1d2a1b9c14587ed13aa1ccc79280d9062a136c773848900363bf42ad42b995ca1d1c5758a2f0fc21f74027848f0a1a2bc421085db08da0bb419641b98b522ba41b18aec836f3b9c5788efd09120c1a024c049064a2bb4574804915e60ae40dc81b713550c962d28af285732bcc57682b1057210841b582ed00fe1052024caf11cae2bac57085930092114c2d380c90a0e340c6368ae50ca234ec6a886d915d238647028cf3162e1fa42ab8d430bce177c7068e2300b2397c373828b0fda208c0ba82c9062a136c74a8e570e6612242d38f251dce169477e830681932b943a38a2f110625c434688d30c02133c064872508b101265788c6d0dce34ec14585570fda35ec4ea84530b2605d45728e05059219445748d431a0633cc58b89190912395c18a84db0b5e3c947738e950b4a0c9474a8e570e6612243288f251dce386469d859b0e8e2bac5178aed0092143430a8a0a8b3725041518e5f1dfa0c1a192cefd064901265768421056215ac54f859b08fe2dcc2fc89bd0932267c3db80488b372bb4158842100fe17dc08f889d16090126024890e8b2716a4229457f88921aea229caeb0afe2ba45788aed0562108403f8ae50e8e28bc229810b05da0ba4247850d0659114e2298aec80ff2bb41b6807e8aff2ba41b18aec8af73a5414745678e0e23642f081bc860f0c1c576455b87ca0d322abc6e716350c9672b8aed062a0c92157c2af03a914a65798a9f0a51151e3ca88bc864b1ccc26d83248a53245c32c451d85022b22192ce6b07ca0c9228ccaf3153e11842c242879dfa2bc47738489050d112e2f488531cbd0b6622585a105b1065e440829b032d126e52d83de883f107c574402d805a126c13c83fa89e316ac2ec44eb836a1f2c2f844d39e4a08da268ccf3162e295c63784b719090b16383892d0bc20b1225ec5a90b5e2692097caf106ee0acc3f7812e896f14ac58f42c58e3e397c0aa899305890abe15f82ae89372ba40a98b3715e2176c464849a894f38340e18245051d126e04f84310b0e04cc3ef8b22864b1c14192449792ae2bca162c22b06920b12101c1550405125606d822a89271f34637447388062c7a16dc72705b511be51f8f1d0bc61c1c46c85e11dde073478284d288673c942f144158aae11ba208c3b70a610fae49e81be87bf24f427743258bc20c921e9c57511010f0e5798a97098d0dee23f846711310c1e1f282ef8e0e264c18382ee85cb05541724203840608aa1a6c70713260a3a120ce73022e1d9a11bc727048106f677781cd037a209c0aa8236858b28fc16243258f760bba169c0db05a50c5670287c0861706a473985e102f60bbe38f834902aa28fc172c22b058b3c74101428f8bc20d24143c71f147e09060aa8f1d046f0b4c101c5e301b50736192872083970c9478541c591fa1c820dec8fd1e1506ae73c8e8e835339dc384417b9cee3a3a0bac55b0d3d002e005869e82ab3d442f540db9ea2036a07ac0f50acd024e265884701261fd2092c7cf05dd04664808aec82230b1457940a381462b92087c4bd15d1032e17186328193044408a86f2818711941724083950a182203ec68f069901860d58154806f00dc185405d88d606a2028c10f093500de1a28782805b01b45758af1024a20745798abd0fa2004c42f875100a20f4c26389171512101423d8a8f09d6162454b8a9b009e1c744d98a930eaa2c7c42c8237018607d443d803715d2017408c851900590176574842704f21d445758af102662af40308ae9084e1d445758af1157a0ac403e85270a520dec3708a1d00b901f613c87eb0196209412987ac80c30184293852906f61b8450e87b10f0e072c0e681750629018657884bf0fd615e412080c880bb1e1c18a405195d22bc4576807d00ba108c092881d15e62af413c8aeb0266004c1588035010619dc0838403052e20f4147894700c2014456a89a481072bc40de407d88ca14641438ae880bb207457987d1157a2bac578801300fa2ba45768125103a2bac578813302f6004c02e81c5003a020c24b41c595da2bc42bc83610b0e0b741e183cb149a181203ecaed0ea213b457482b1083e01f20decaed114a071203ecaed08fe1dc41ff836d00f904960928af105810496009881d12ba04941b08aec824b2b0440e8af1002625745768ae9060620ac3b882b10846203c2c381bd08fa0954129812480bb25745768ae90562108c5798a9f157a1f4442f875100ba164c34989bd11320ffc41e87d900fa080c44e86230c5a1dc21ecc46506ff146414341c5835e071214acaf10a4a0a521bec4db0e0d05ee009870b0b4a05ec009870b06e61e7c2138ae882f705ec009870b15e2119a0bdcaeb00261c2c2d288730e622bc4009870b0afa13441bf837d02f50f4e5798a9f098d0eee23487710fbe2b0a1dac2e314f10bbe34682ee8717321410e873e80270e2c0098af108c90bf617e8b1c8757008c576438b80262bc428c828715d10d363a7890280b324b402c875c859b027416642878a0a2ada097c12f050d0b061448934853713c41a74277858e2002122ce6b0489))))) (q (q (q (ReplayFast.packedGroup 6 0x24c400d85f91112321413f8af11e4a3b9c0ba8321062a35446ac85071a0633cc3288b170fd2177c1ef8e0d1c4601641f582f3035a15f42338091138a02bc2bb8639133e13ec72a84ab1cbe06f2179caeb1a7631b42ab8d430dce0a2c3f688231c322b9405c80991c0a21142838d511ab2340c6798b170ca21fa42ef88891c1a388c02c83eb02ea0c8418a83df0eb62af42ec8a1d142e28bc00d887911162bc474a84891e4a3b9c1798627068d0a860d3858704ea1cdc2de400595c2026446989b515ca2bac00d8cf3021a0a5c458864305f2153c5758d3b18da155c6a186e705161fb44118e1915ca381442285071aa235643288d03162e1fa42ef809911123834711805907d62af40d380a5128a085c0ba8321062a0f7c00d827f1dce1d6c51784490b0e09d42a185cf0aa61aa400282bf10520f6c30f8e551d2a397c15041bd8b4a06f21a3ce551dfa0b6e72f82ee85ab04dc2a1853a82b31414232898d070102e65748aeb0036026405c8ae5145e1d6c0d385a902b20a8e572844901421ddc2a183bd15f614ea0acc09915ca2224282827b034e09d457886b308ca2b9c4c540b995c216a417582cb0a0a09ec0d38abd15ca1d6c51789050892028412c8543135e29dc3bb84250ef6098c13280b908fe140428a8af0817302e429d81370be62bc205ccae5014211242a188891096212413a80a115c2218c13d81a715ca1d6c517874913a2154c09b800501721aa40ac8828814f2b9451787470d21026604c82a3094e16bc05389a915ca2bac517801b15061c642ea804f0216247c3f08aeb15ca28bc22482d51292072e57280a10a86204c406845e81332b9404c8ae1034e0a8c2d780a70f4e17f43a3827b0e6a22b204cc4371caa2b9469d8c6d0aae350c6a88d591af6141c4ff8ae115d6006c0538ae91a0633cc58b84a706ca397c3288941145e26a42ea810b1c0a1d1c373828b0fda27540d382a31d2a16bc7928a8301b20c5426d827b05961cd4448816315e20b6c04c825914d102663998993034e38645758e6b0d66161c739821711b2026425581ca85b73954399816313262a0c69d8c6d15c20e2c36888d90396096453441cb869239ac1a38ef10396070c1a582da894f2ba4151827b0b1e11044e944a19352013c50d89988547029c5758ae509422ba415144a1945e11be4d48324888316a40ae825a854716a40d3858f018a05742f742a189123c947358efd061509c61ae813b0f1209c2119c27b034e161c22489e304ea028415980650b5a1544109812b0c5d029e05382330b5e2b945758a2f1e4a3b9c63686e71a760a2c2ab8d7b01b21fb44ea8315086e395426d801b1c32350c6818ae119e619443a38b171c0a246439982a31d2a169457884890882397c15084a10a56276c25342a398da35ec05384371caa006c1198e9515e212242d28d031a762b943288aeb15d233cc2ab8d43162e24646428e191c0a383471182a31cbe1b9c14587ed13aa1ccc3a385af145e3c9477380d9062a136c23786911dfa09d43da82ee88df141c2448d031a76155c6a18b171232321470c8e0d1c460a8c72f86e705161fb44ea87331dce036418a84db1aa21cfc3688efd08dd129e58f860089432c5c69d8941034e12ac09d878904f616ea150c6d103560d2425086310e0e236415044a19cd6070c36785e109b20b9677782e485431784150446f83560d2418589d708dd09c613885ba84672b940538f2518da1b9c69d828b0aae35ec06c87ed13aa0c5421b8e5509b6006c70c8d431a0633cc3288b171c0a2464422873315e208cc2208efd07e2153a119caf11c32029c5728e051a7631b42ab8d430ca235ec6818cf3162e24647068e23086e3954373828b0fda2754399884515d23a547928ee701b20c5426d801b190a0a8c72f8232888338647028e0d1c462ba4572874715d628bc1b2892d111e38bc718813b0f12292435383550f56007409084cb13050fc62448e951dce397c22c8631069908ce77e823308b106f624486d103560d242a781bd0c62159a0dece6b03861b3c2f084d903790bfe2bc81dd03b2211a142c7230d5109d613d8656846718c438389930bc20d242a78286814f2bc400d8ae115d211242d484650a0a0bac53b8777014e1dec212825b11a214043f38275050a0ab428785150ae6158c4ec84a1023e17bc17f8233115e1102151ce1905462baa04ccae50c2604ec3c488a90aee15440b6809907e1121623a884288a727b429589db0c0110de24284530b5e2bac5728a2f0e8e0bcc57442a3854624b4079843685e70ac42b581890c2a2c1418382f2890b2ba4210803888b33a542448ee70a9e129a229cae90b520d8a20ac2970e810dae345888906d50ec61b085a907610dae32d86dd0db50d9670c8d3b054619444a0401b80362bcc0d98aed0b4a121457842e5839607360e682e4864b286c3a38a0e80372b94574832515d628bc00d8a1b0e8e26a450785af0baa042c576842108d90b6e16d8af0864b16a4574836315d90b6e77e82da80730d8401c404989122bc200dc01b15e601245768365064a16945794325836a2bb42b58544860f047c44e401b95da2ba4024801b15d62b9457081b905d610842d4846c83731d0c3f187e517422144300810d052d006e00d85a5037216bc5748e951cae31b43738d3b0516155c3f68d7b13aa350c57286511a06) (q (ReplayFast.packedGroup 6 0x31b43738d3b04060a2c2ab87ed059227543e08e1b108a242c31880990b4a32146a18d031dce295c48c866f0f8a397c77e82ee834316742d0844d15d20b8c158842105520ed431d831f070e0db40d0822f065a07f4007823d0b45082e572834d0e8e194474a800515d20d0c7028c6d0dce34ec101828b0aae1fb41648d7b13aa1f0470d884512162bc404c85af089a0b8c490838b0c6216942448f25190a350c6818ee715c224c46798efd144e28b452b820b12322a7c46b866f0e2a29ec3e2830905de230c55841a1959615e40d0860287172ba45768005089a0b8c545420b9a76246433787c512821b7c10543679172113a121c77f15d101a6576856b0b4e094c2d0844d15d20b8c57682b108421d1c498831f067e0cf41218aed010a0e440344243869e048427181fe84070a2c0ba40fd9dce1b9c14585570fda05d416489d50f82350c6ac89ff1c1a1f0c27789cf0e0e17846428d0319e602e451b85e9125a397c17782031e22137c07e8242869b16a404c42039dce264c368834911b228fc7778727104e080a1a3c9170a561052151ca9f05450bde23589a685cb0af416f41fb8ad62b1c1c781fa80ff108403f42e1889a1372153c1fb069d03160d38503117e0312071c0e30b02075204ccae9000a026407b8af082b309ec28281a7003e0564153898081f31ca45658589166a0b8438680dc81ef030c17b84450ef6103a071c0f901c501a613d80e301ee1f1c03442a781360a9c45f428f889a0b1c56b41bf86ee245c50a40998132152c57841118bca1e0204cc1a7013215641e38af08133001457482e515c22b940888099153e31b43738d3b0516155c3f680051e4a2bc448b82a31af618c43a38651091205d470282c915d20b8c74a81a70a0e3b9c6a18d0304f6113443484dd19e6395458b85e705ea1f0426d8efd018a09744ff82651c1a12943e1870707e20a3c33787bb145e1a4449981bf111e19944b589970d4e1efc3ff8648837f165c21282e314ee21a413d81bf06520b643d042e588322bb2151cabd12e2234c4b641bf858e161c050837502fe17bc19487710116130a088cc6d1a76354428385571a86356408885df0173340c05c8ae4835b23142ff845a822304440d68559078e2bc2088cae9022206fc57642518e0e23642f082e4837f10640024111800a34ec63685571a861b9c14587ed1046381470687c315d20d0c0888d7b15ca19446818251128217a449681bf000a2ba415184191ca90a8e0028ae90686381470681111af62b943288d3b1a0609444a085e9125a397c6368d3b000a3c942ab8d430dce0a2c3f688231c0a05d419086f51c1a1f0c1f58af11d2a122404c86311dce3bf41a6425198da33cc58b411182222bb45748419000904460028ae90222094472a41119a7631b42ab8d430dce0a2c3f688231c0a38343e1800501322bc40ba83210dea069c57483eb022219bc0df8f251dfa0fc2088cae50e8e28bc08882a2850f069c2c382750d661cdc4e889cd0f0212c44c6401f84f6069c00e801f139a2cd406e41118b0e09fc4448a4f068d026604c8af30ab20dcc0888af081330e2c6bd8d3b18da155c6a18d0315ca194420e8c6d000a02641c58af10a9e1b9c69d828b0aae35ec06c87ed13aa01d474a8e1b1cd63b9c52d83eb06ce395439981a90bc20a1c3378e5e850f3c9473981ab06920a1a20ec91919e62c5a1f5c90b09de0d0c435438b95c20e2c3ab850715e2001404c8e1b1a7631b42ab8d430dce0a2c3f681751aa2208c6ac85b1064201d42ef8a5b15d20d0c4858e1b14b63c94702866f1dfa11621efc52b08390e2e002836584ea09ec0bf8af10b0e08cc597846b02622a4204cc09915e615641b9811115e10266002809915da106457440c9957a1f6c064416d957a06e436c409995e2161c0d3854f091200142228e9515ca28bc3698e6b1e4a3b9c69d8c6d0aae350c373828b0fda340c5708367142a09ec0508e5506ea150c41d83651dfa026457281a7145e1d6c444875700b102666bd80c501b227543af8cf30ca22c5c48c8e050dea383425284db0f8606a404c828f125a1eec2f48e81128225fc4c2888f0d2205b40eb43658b0e0b1c2228657165e05fc19485790dd61dc409884c2868f05fc2f741bd938a06f210ec9d50e6627fc10e4005800a2bcc2ac834715e60dcc0888af0868f169457942f984fe222422480a114e90bce17a850685ab0d342d382ee8417398417741bd939a15da05cccf30ca2217204cce6b048a06a4147400595d602640028ae50eb628bc2b28aeb013200145788ae50eb628bc57285870caa04dc305401b8bb60742002cae515c2001404c8abd0036234c4b8401b81320014575801b15e22b943ed8883157a1d6c5178ae5089202842a7854314b216d2046c1a70bd9001604c8abd15ca2bac00d8005017202644248ae501322bac0028ae10036023457840b981721f943f184a081732b9455e875b135228bc4d08589034e0162046ca83157a26a44d0858911162224574875b0bf2218c3988875034e2c3c42589cd11221cbc105808d14d225a454b898703ae122c30f82930e221282002cae915e2001404c8ae50eb62bac51781a7015f161c02ccae50892028416a89d0800b02644248af10172001469d8c6d0aae350c373828b0fda208c70c8ae515d602e404c8e05108a3a5455e875b145e) (ReplayFast.packedGroup 6 0x7b601e8ae901fe054c0a789d282f300f45748af108922bb40c481af113a01a203fcaed056201fa00ac1b1002a00340d782810892268c330861700ee15e40f5843902f211420f5c1eb03da211a10cc097121a250a108c4491661065e14480a1030e049c31740dd82662bac17185250096113419889c11596032c25987290422037425685750b060254090870d0ad2065a105cae915e200f419741fd898a142429a41a1834209ca0fdc5af0af50726575833303a9066e010819b130506e62c381a704f204cc10c8972835b2b7c575416d88421da201bcd3b19e600dc0b641a184d608ea0b6c9ff0a0d04464968853027604e43dc88c2820339cc3c48766810b2bb42b5808507c60d841ca405780ae0c6207fc5af106102e622683b481330a04166403d813200f42d28af2807b02645708ae5000a00f405c8af115d216bc2d48f250b4a12241a18e0518da1b9c69d82030516155c3f682c91a86340c7738cf30ca205b40838747162e179c6bd82f312321f0470687c309de044474a81011cd6223472a84a501fe25042f4892d1cbe3bf4185411195da223457440ff95ca28bc30985c3116203fa080cae50e8e05b46bd81070ca23c941a18d3b122e03fc4a085e9125a02f207fcae5145e114a07ec4450bb609da05ec6311dfa03e205ccaf11d2a02642d48f250b4a16bc0028ae905c6381463686e71a76080c14585570fda0b241a18e1b0e02350c07e8823034e211448580ff000a2ba41a18e0518da1b9c69d82030516155c3f682c91c361c046a180fd104621144858d511ab2141c5788489017a02642d48f250b4a16bc77386311dfa03e433780b90bbd03fe222888d1caa273c2c38e6b1c36381469d85571a861b9c14587ed104621146a88d590a0e12245748ee70172177c706866f048a397c1a48e7304a2200c1f7835681fb2b9404c85a90ca22bc42448e951e4a16942d7800515d2381463686e71a76080c14585570fda0b241a18e1b0e0200f46a18d031dce2b843ab8d7b13aa211448580fd000a2ba41a18e0518da1b9c69d82030516155c3f682c91c361c04570803d013216a43ab8d7b13aa21144858ae50ca22bc424480bd1e4a16942d78d431a063b9c3188efd01f219bc48c8cf3162d03f6735888d1caa273c77e830b1cbe19bc48c8cf3162d03e674a83430f8a0bbc72f888d1ca903d62ff8318817b0014574888d15d9023e6a885070172177a034caed06c2108420b403d807a00141b2403d800a2b841a680bd011e113457280990372218c0648af1049a094c01e806908fe234c08682970ba20294194838105321bfc2a8406995c22b94047834d000a026457880bd10c61d6c0dc80c9089a2ba41718921007a3a5431885a70b4a3bf47028c6d0dce34ec101828b0aae1fb41648d4310461f046a88d590a0e194400484891e4a32141a18d031dce17642e0883d143a285c53d820b061239542d884db0bbe383425282d51cbe24b42f48cf315ed00f612a805d04a6091c57482e3145e2bb403482b10ad6108433d82a90a0611fc56381d10b2a011c01e86790a1a06b2047caf115d22b940028099069a02f41c58acb089a0b8c31889171c0a31b43738d3b04060a2c2ab87ed05920d0c70d87010b4e12247928d431dce2b84126824704a609542d282a31aa2208c00f850700ba3564422857912163a5407a847f1dfa03e4158856b03f6297c047892f07060b9207cce55139e0b5472f80fd0cdd03d65748acb003e11341718ae50eb603e407a828681fb16c42ef40f9959615e407c80210222033a047c1c90ad6023c0fd8a5f06cd03d62f2848303fe1e0205ec34d1dfa02642d2859d0b4200142268ae905c638146368d3b1af616bc792834315ca194407a86311d2a03fc72a80fd15ca0d3405e8a2f0e8e00142268ae905c624840fe89b5190a2bc46bd80990b5e169423f80f5153e0404247850d1c0a31b43738d3b04060a2c2ab87ed059227543e08f251dfa194431880ff1caa136c74a84890686350c6818ee719e6134448c8e0d094a0bbc72f892d0bd2230c4948639057215740d040fd9aa2141c07e41a18e1a10ba080cae50e8e28bc34888f111ea23bc027865d0cc61efc3d1828481ff2a2c57440f5800a113457482e315162bb205ec00515d20d0c7028c6d0dce34ec101828b0aae1fb41648d7b13aa1f0470d884512162bc41a681fd1dfa11fc04c85a50b3a168422685af09123c946428d431a062b947738651017a18c474a81a11d2a001457483431c0a31b43738d3b04060a2c2ab87ed059227543e08e1b108a242c2448c851a86340c773850919e6295c48c866f0f8a0bbc72f8e611caa1b7c1da88c30706326464b86f7020203fc10d857501e9068611e844d15d20b8c2b582a9048617dc1da81a1023e0db412485a2847b39544e782ef1cbe19bc48c8cf3162d02f62448ee71a762bb472b8cf314ae246405e41fd95ca0d340fe8a2f15e235ec04c85af000a113457482e312420e2c31885a50b3a16847028c6d1e4a0d0c3288747134a24c474a88dd11be1d041058e550a0e34ec6a88efd01f9082e0d3844d15d20b8c158856b08420ed44cf831f070e007c15341fd800a2ba4578844d05c6082c143820b1d2a2bc4574834d1af602642d78005089a0b8c490838b0b4a12247928a9f11ae16d42b781b5034239546798ae50ca2001457483431c0a))) (q (ReplayFast.packedGroup 6 0x1d4c4a5404581fe053c4e9815301fd00ee5728af115e62ba401d81b50f9601dc2c3813304f2081c04f85db1192077c0e0403b95e6027401d81b315ca2a24006caf115d2176c22489b508fe0a041978ae1058212dc0be800d03ea0bb40228153060201a445887bd11ca15e43f7853106260edc20b409d95e200ec0d98ae515c22bcc5448ae9065e25e44f081b906ee07d40838af1089208642ed8281035e05f434081d116e62b6404e83cf03ce07cc0f7862f096a09840b2814c83672bcc4d4813f0d6900ee5748aed15e22b9430a8421056200ec5768ae505022bcc4d48a1b036600e4426884f0b3a16841fb41b990de2bcc54485b50b822784458870f07fa0b4409b87fd04f227aa0dbc3f715c906ce542836f0f5d01261228e5f0e8a01220d0cabd0d7d065e5798abd10c2216426e840f11a60a720c4c7f312b22b6a0bcc2a902f1061e73583e50f7505e65a188330fbd049e57981270cd504f63b884c082232bcc55e877508061d843b1854c8093044402441298142161c56e4127975e196208bc8c9165504461a4834b142608dc2d781cc81f7113457882c70b0e09d40508b2907b5037e17e877b117e07bc47f40db9dfa3b9c0db863105dd02665728af10a4a229c4658579050502164e782c480ef09e452240618f9a074a01ec3e5132500a60038af30366001c57985a5000e2bcc2ac83730a89001e5788ae1007a001c0148757058100a6570803d04162ba40038af100ee00a42348b7308ce11fc0838061013206c41ba81330b0e09e40428431013e16842ce85f10426037c10a821b06a607940ed81e104da13b424c82ad0aa21124470803f095e03ec0fe8acc8133018401e8ae915e22b84105800700ee041c014846916e6119c23f88c900d204cc2c38279034e021413085a10b3a026406f80310b7a1ce410482ad057e0d4c1d982de813309940d385870142112456e821b0aa207640ee82ad057e12641f383d080c300f4578802908d216bc042402995e200f457485db02222b8401e820b15d2001c57880770bb6153c04c83d9020e31b43738d3b040638146bd82fb1d2a3c94773828b0a562c7c06f81330b0e06e413c81a7010a25443cb8cf30b4216740d183451a861fb44ea87c1022e0dd42188061013e395410984db042a086c4e481db01b6263c21d826d1232105c2fc8028822f06bc2ed80850b4204cc2c3879712a2069c13c81b9113a232403482610af2075413282dd0e1a049c1e08563076e28ca088c1330b0e06e413c81a70e72082404f88c900d20bfc13040db9c1a3bf47358489094a036c18587891cbe24b47118e190a4a111416382e306820e2206dce0d1dfa39ac24481c3094a1784185871f1cbe055411580db0bc63c7451f83490f761ed45368117103e24b42928a3c81bf265c48b8347153e199454688c711ba1a9449b8964813316bc578803d15d2176c042c1330b0e09e40d388f304ba10c404f81db042501de5768ae9084201fc570803d000e2bc42ed836100761d5c2c381a704f20aac034c1af1192227457a403b95da0ac42b5861907c20f7404285db00fe06bc464889d03a200ec2bc861b0252048424c85090a1606842d08acd027a08b201bcaed08420ac42b5807f0bea0c1c2fb403184f2069c3ac4015826e0822003c01515d200f401b8069000e11fc57881af08ce00c417680990fb616d454f823280632bc401e82c1000e2bc42348b7308ce00f40d78ae9006e082c00a847f107a01a414087db0b6a162454f8449031205e406f82530d020114180803100ee1ef206fc03d035e11fc14084670b6a16240c4819681332bc401e82c080ef06bc362877708da044452a83a3076e0c3424c82df121d001e570820b002a01a401b803d15d22bc41bf81af0502153c2ed82c10fb6061c2da8589153e0624003810b05da22744d2809d0a4e207c3174007850206bc2a782c10fb6176c0c385b50b122a7c0c4883d013206bc1bf854f058205e43ed87510bb216d450e8a170b122a7c54e82b50bb606bc58284490502044412985a10b3a001c02283010076239406f83110af2104420b400788920acc0e88077082e185c04e843501120f5c31785c702521e5c0034099893e02642bc4189889208444fc88e4830f11243a8886311a621640c381f709d217420c3c449052e0f140fa804d14ba07420bcc15304aa206a088c5ef08da0c441804069807a2ba403f844915e206bc44e8068813300fc50f8238806f2af400acaf1007a0a045748449030e005423f817d05da054c022803b11ca1ef42bc83cd079614c200ac03d15e20b0457485db1d2a3bf424488371e4a08ec2d28ae102f207b410582811af632147028ee718da245c3188a9f034e1c544bc88670ade29ec3ee87e1009e12f42938a2f144a28ac6828309006e00540f586e71a76080c6bd82fb051633cc1a287ed13aa1f0470687c309de02640c48e191caa388c252811105b507ae3b888c903ea011418084390e8208e42ff826f118e1a942978939127e1a8200ac449035e090c00a889c830f00f40c3803d035e08ca0bec5db089206bc140868100ee07440f5866102fa00520f5c2610c2e268c2bc81ea8487176c0d78281002a1c3446481d10602011401d88e503aa15e421782ad057e14cc18783a905bd04466798c850d0e044211ec3790842106a11dc03d15d220c40a9814f1035) (q (ReplayFast.packedGroup 6 0x24941338601126219d4091808280a3132c171844d0a3a0d3c26b80570af1012657987cb153e161427289bd124624941f685ab03e617642868082804b2ba45798025135201243a38a1b0bb22bac4468aec8093012457881a70f162b92024c1a715ca009450d827b15e626a4576800d15e22ba40248aeb0bb208fc3a9874d04da2c1c230826b0b42235c3a0856f118e2374460884d036e1862024cae515e62a7c4d482e3089a248446b81270ade1f8419782e3089a248457280cb00960a0450d89a915da10842ec8049047e231c051819311820c741cb4049943613c201dc27b0b522bb421080c5034e0da412e81ef03e2041201bcaf3153e1f2c093402595d20ec4576402386ee224a00fcaf115ca04cc13c858715e62b84006840315da2ba423985db00260ffc0da87d309d62914033804f013e26944648527114e20b43a5401395ca09e45768119075a0ecc0dd817d02d90036570803b15e6008c003800d0cee00dc5788ae908920094570803b15e6008c00380bb001a19dc2248af115d2218400987d10eb62af401b80c90b0e028413a80510a8629c45478977078a234c2e888591116054440881a7003e048c39b86b303d22312012caeb058e0b8c0128af30fa21d6c55e897111061a343478865032d009613d817f0371003663686e700761ba43c2817515e6008c0038ae110de02ec3a3865119e600dc544864d15e212247738f251cd63bf45748d7b001a2bac70d834305c6111401285af156a2ae420c8e55065e2b2c3628d0304b2118c58b8185106a03fc31489d51c0a0c8403a884509b6273c0d481fb0f7625f42dc87b502862a042fe87b30f6205bc3504025801a2bac2228ae905c62bc41638025001a2ba45788acb15d62bcc01b8023000e2a24024858704f606fc0bf8b2f11ae03f42bc847f11f500960dc8587014209ec023883b089e03a448881a70e6d003601d8af30046001c570874715e200dc3268a2f089200340128af315d216bc362803b145e00dc011800715121f2c4a480a10a862034409804508bd003601d8af3145e008c0038ae10e8e2bc401b864d001a009613d80a1037611245748ae10582069c05786b303ce077c30b8a3904c21bac44e859d0b42009401383530fe60c6436186c7086a1642028c0a10b0e11241bb891f123a16b413d80a10b0e0a841048107163e04dc238400d889200ec05d8a2f15e6008c0038ae115e22ba42ed803715121f2c02889b5096e028413d854304ea2c34006858706ee22c42d6806503ea07543ef812b102d00364a4880d1026003422f40518e8e2bcc54488d70d6e247c3004049888a2ba4171803715c22bcc2958023000e1f2c01d8a890c9a1d1c024847f136626d414b85cd03ea17ec30687cd0f1e0e844f88435130e262420b8377025e196440487a908ed01265708af30a562a2446b82a50d6e247420b81d30b9a10d42fd878e80472bcc05d89a9006e00ec5788ae10e8e286c0248abd0046197c5758047058e06e457987db00a20162024c0bb143600ec3a38af3135200dc5418af115c20124050813f00922bc4050827b037600ec2c380bb14361d1c2248af313522ba4171883b051e011c074865f01aa01c42d78413165a10940b2413f95d6052c51785d90c9a04fc437871b0baa16bc448894b1156042c46e861504b2057c41082d082cb0b1c0d386b3120a085414d85110671012605d803b0e8e112401b8af315062bc45748ae102ca2bac16382e3111a01242d786c50b0e028413d81a70e6a224445585410c6a118c45b88f880932ba401b80bb00760594575888d1caa31b437386e90f0a19446798af1065e340c58b88350c5205d46bd89d5064201d426d82e3058e386c50d874715e626a477e8ae1064a21d435c86ef144e28b44e188bb027e0cfc2ce85a110e20fcc7028a5b038601220b2cae114361d1c2248af313522a0c5748a2f0bb205942ea85af156a2ae40228643123e1f84085861504b2118c4a4818501fe0a4c404871b11ea001207fc7a50f52191a02cc7db11061e3438c88d480472bcc54189a9157a225c46f88dd11b6237c48f8abd11ba12040118a2f0b0e1d6c57480ff0eee094c0e082f900b1070646e88df1106167c371800483731124050827b03762b5a024caf313521d1c50d85d915d63c947358ae91d2a223472a8e050cde3834024417d84f2209427e889c82cb28bc3a38719009e175a05dc165006e2bc45798ae915c216a417582cb04b205f40dc80a104f6052c0dd863f01761414232850102ba17ba0dccae905d616a457982cb03722ba41758ae10b52096457982cb0c7e11242d48ae90c0a1dec2328ae115d20bac46841b9805200143778abd106d05f65788ae90b5203da0b2cae90b520d8a01bcae915da00dc2d78421007100de01b8af300760594575817d145e26a4192403795da00ec0b28aeb02fa1d1c5748a2f06c218545038a0b0a1a00da0becaed07622ba20b2caed111a2ba20a5c005034e052a0a6c5a90cd100ee572803b15e62bc407fcae9065e004c01482c114fa1ddc2d48730807700ec5728af105822ba4197802915e620dc4d480451436176411f874d0ea603fc01d8ae50502096c2d0859d15d22bcc0228029135211245788aed06c2185442681b707ae028207fc8b10ddd027670c849a80772b945788ae9007616bc2ed81a704ae1ddc1ba88c880ef) (ReplayFast.packedGroup 6 0x24243bd85d68093004c0068af3000216bc48b8a83153e25240da803715c22ba417182e112d2165c21a813510521d1c149871703ae051c39a827a80871cd4455403795ca0004574804480272ba44468aec8003000401b800500262bcc014800d122e2bc437782c0806f2ba4171801315e600040148a83001a245c57886ef1352069c2c6844d138a09ec048803704f611340d38ae905c62b842d480710b1e1a6c2208747047a29bc13789691436265201bc03715ca2cac02181570c3900de1718a1b0e8e176444f8acb035900965798a890f9614a2000caf1006e12247738af300262a2400689170c6235ec77e8ae918da1b9c570895d1aa233cc1a2887703c627540128aeb1c320c540008ae51a06194458b88350736356404e8a5b0092100c47587d5190a252474a8a9b152e38147068e2300b22bcc0068013004a2bac0008ae50092245c54487d5129228bc22480a10c2a25844af805080b3395416780610e8e2b84437864d15d20bac28289e70ce62a0414f8059074d0186792808501b603cc0354059874a261c03a848b0bfe1de2028c5430b6d01260128aeb00022b945178747002600344ae827b15e6245c2028af1006e2ba4570804f00820124579800d002609ec54485a900a2163c2d48ae903ea17ba028c29709ca06d41f480df0d3501263008a0705220a5c28681f50cae176c3ef898d0d65010657584d5118e0162000c013001a25740128aeb15c22bcc48b840515e22a2457483d90002019201dc1a7037900060998af3080611cc0838077009e13942c689a503a606d44d8852700020e7c06b88c911d100966bd8013001a257463686e719e60d1443b89d503c63544579891715e200dc2448ee715122b843188efd15d238143e080251caa136c0248c85007619440368d03162e0e6c70687c300a223ac3ea847f12921fdc54d8a97123601841af80b301f201047924051801a004c3188d7b18da1b9c4ae8cf3068a078c43b89d515e200dc70287c1004a395426d803b0ca201b46818b17073638343e18ae909123b9c77e80791d2a35ec009800d12ba31b43738cf3068a21dc4ea803715e6245c2028af11c0a009472a8049007619440368d03162e0e6c70687c30e8e32140f187c109b62ba41a18d5109123b9c5448ae10c9a18c477e804f00a23c943008085052e17a42fd861106be1af464c81910d2e0e9a03cc66f01f2010479240618e8e21bc64c8c97031a1bf437d87b1053d01465788ae90b5203da024cd7b18da1b9c009800d12ba33cc1a281e310ee27545798af1006e38143e080251caa136c2268ae905c62b84437891709123b9c326803b0ca201b46818b17073638343e180510b5214140618a6f08ba18fc2ff831b0682056201dc06d15c900966bd8c6d0dce004c006895d19e60d140f1887713aa2bc401b8e050f82113457484891dce18c477e80251e4a00ec5728d030ca22c5c1cd8e0d0f8613bc030800d002600dc7738af109122bcc4ae8ae9089a009401d8ae50ca231b467983451af6340c58b839b0dce21dc4ea8e051c1a1f0c0f187c109de014464287471e4a0aa4210827b05c62b844378d51122e1014544807903ee23ac3ea847f12921fdc1da80bd0332246c1c280b3012a0d7c02488ec80f328bc3a38ae905621084171804f0522281c28683b50c760c7c1c283230156139a030c66f01f101467928af3122e10145748ae100ee19bc05e403b95e20aa457482b108422bcc006801304f60b8c544891702661494065805115e22ba4009800d12ba113401b802505522bcc13d8917080a2b841da836d007601dc0304051828a14744648195063a0754056866708fe014203bc747080611cc3004075862e1a7201bc01315c2003401b8aeb15e6245c39780750a92208201bc013001a2bcc48b872f0faa2ba41718ae10c9a0034579891710de069c38d887515122bc4202872f12ce286c54d8a9700ea208438988b5099a10b401b87470bba22443be83a50916261c4a6403795e62bc401b89a90b1a2b9413c81330a4a199c033809902ae12fc243884080eb21bc03b407195ca04cc28f401395da2ba4009888d15d501860d380dc80b3100c030404b95d60b8c579844d12422bc41548acb04f62b94595883300e200ec09985250096053c11e8585013601e416c818b089e03a42ce847f052a02dc1e9403b822e2b92012c46505c616a4282885502ba0162009c01315e200945768ae90076027c286807505d20bb403f832c813f1d1c5178aed0c2a282a03acae9160a2bb201dcaf3000e00ec574406b86be112a028caf102661494028845080930634286829e80272b94024802515e22ba45798007001a2b84009847300cb1124351806a80272b940248af1001a01940248af1001a004c574407195ca04cc13d8af302f22cac1548ac3119101ae2ed839880cb2bb41ff81b50f150126576836115e60094003800d153e01242c28ae108e62bb457487cb0ada11fc24b82b108420fb43db8ae515d22bc40128af3000e2bb41588ac10af207cc24e404995e600344928049136a013c23f8ae915da0ddc05c8025000e2b94578813304f60ac42108ae108e62c1432b895b104a0624094852700d620ba024caed15d210845798025000e0ac40068ae515e20f64024405985c616a4061815b0479015e5798a9f0b0a008c5178af30f962a7c2c284e51246)))) (q (q (ReplayFast.packedGroup 6 0x26601c85af005a2b945748aeb0b5228bc3a384271416042c1b0816d075a021c1ce409595d2101a013ca21139e009a049caf1058e01cc2c3891b012628ec3b840579442015a01cc03910722ba2049c91b092211fc4fb40919dfa2bc47738489012100e601c8ae9152900e60168ae515d628bc5798ae9084e024c3e5844900721b145768a891292072a049cae9084e2bc423682ed014209ec0dd881a812328fc269407995e61f4455e88190e3a29c2013c5e10f76009a022c079023601f2013c3490109007e244879515ca1944544801f13aa21144e780270bc2010c1a487bb02f639cc3b3881507361f2c3f78044810b2bc477e84890085020e572888f1026117a038cae50f4e071a022cae50e8e39fc7408071130a25fc260889b1052011203fc0a715ca1d1c2dc816310fa0ada03ece6b1caa2bb43dd817b02021ed203cce55094a205403bce5515da1eec0bd824102c501d652b806a80e3133433e89b880df097c6818ae519e6194452b873c80db264c1fc81aa80971c043e0813b02721ee4315400b8976002a00cc121003a00642bc804a80d70b9c43f4067835e006a030c7bb00c1019613d817e80af178402b40618bc20d24021405986b20d7409d87890b7d01162968ae48047008c4eb8028808728fc0e28043008a125202bc7bb0e3e0d240218a3f008a0b4a028ca2f1225000e0018a6c8097006400e819a8093148413e82d8808b3c7421940439e4a0552014c7030351009e26d81a880471c0c383401f906a18a2009c3df15e500362428af28013024c578400180022bc42a7400786420c52002c9d501b20c52000caf300022af45798007005200145768a83001a000448b897500122b941608af080132bcc0038029000a2bb4541800d0002245c4ba8ae112d22bc457489a90eb61cbc2fc858d036a1f8c3f289c50946218c50d8891003e075c5758acb040a113444f8780800b001c002802900022bcc004873115d500264468ae8800b004c003800500122bc4160401f809e2662009c14d15d1002600380290002003457480230585001e570800d0002001c00f800915e616bc57684c715361624012891708f60f0c3e888d304a609340138ae110c21f44469875b10b221e433b847f15da2a24326891715d20b8c48d806f069e004c50e8a170f620f5439d401395da004c3398435130e03d4069402795d6043414b89630c810026574800d00021c2c158800715e61f44570801f0cee010c2d78af100922bac004804b08fe234c4d989b504f61bb4086846103a6094c2ce85a1004e19040528381008a14343d8849f044e1e8405a82210f3213e42bc840b143101160248007008a007c57580010b5e185408e404b803e01140248aeb00022bcc30a88968093007c570804900022bcc33b847f01f501260068af300021f440038ae1003e1d6c57482e30cee113449080430b5e13942c287d10b5e0b8c22689210a7210845788253049a16742d0806f009611341718af1107a17945658781025602c410783bb043e089402380488097020c31d899f03aa04ac054820e8093220422740458b52001a021c00d15e62a7c00f80070b5e2b8400088610fa22bc457481a111a6015c4de80b915d5007e5728af3000e16bc57080010fa200345788751009200045788ae515e6001c2d78ae10fa20034574804302160b8c575804511a626d423987650b6601f400f806480932bb448b895d098e29c42c488d3026609e43b285b304aa094c526858b00ce029404c81250c0e2baa022c0070086042c57985af00022ba4578800d0842103415887d109ca0fb44db81f30105010e5828ae8800f0004579800d157a001c0218aed122e131c1e18a7115c221843e8875b157a234c42c887915362bc4576891715121fdc547864d0cee01245768af115d2165c022842906760af426482ad041901265758a2f021a0a5c320863d12a618d4344898713121ec457f848b053e2a040eb8183031e08a2022c27b15d22b842cb844d123610d4071859080872ba42bf402793962bca003caf1001a00045798abd15d22b9400380270afe2ba2013caed004a019200fcaf3075e0a5c28c400795e6000455e8ae110c21f44006868b0806290c361800700022b8457987d1157a2b94006811115e22ba41ec804b08e61394544801e800f2bb448b86af0bf62a4a000cae90002001c01380450009009e028804915e2001c57980010b5e00345748ae112ba09ec02187d307d200dc05087f30376009c2f7404380a200344ae827b00022bcc5d88a8915c2193448b8af10b5e2ba433880a1008606ec33f405195d22bb421080010b5e00e2024caf115e62b9402481b50f961e2a024c00115e616bc5728bb1001a01444ae80490ce101460008ae90b5e2bb4210803880930a040d3825d03be0d6a021c44912aa118a020c5c50d0500de2018aeb009e0102009caed0c9a0a7c54083a6800f00045798af1006e001c00985af034e09ec12e81df0d6500de57980010b5e00345748ae105c6165c43482e104f610d41bb8aed150625a409a80370e8e20a4149871714d2069c0214037922a2b92009c00d15e6004c01b895d000d00de01b8013001a2bcc5418a9f122e25243f087dd00022ad457482e30b5e2b842cb886905c210d40248917150625a409a88290e8e0a4c34c87170ae2157c0eb88b51156074c43681cf0282) (q (ReplayFast.packedGroup 6 0x1554030889d08d62bc2030cae9055a109c060831f08da0d440728acc80ab2bac0d18279034e345c68a819f034a28d45718af1057a04cc0e487810972059c21e8575159a098a023c017000208044a881a2808b1f6c00486588083153c578403b885608c2014c2e7005100de5798009091900be3f68004802f000c000400f846a2b94681865100e9002601d8aeb00ca00240008a2915d100262c48a9f15e200ec57582c70082005c5cf8037005e003c03082a5008a15bc5748771001100be01d8aeb000200bc2d7883915d100be01d8aeb153e0dc42c48af1058e01040e8803706c22bb400b82a50ade2a24574812100762bac000802f15e2019416385990a421114023833500aa00ec5758839000100de54f837115e200ec032858915d60b1c0208445002e0004037803b15d601840078a9f06c22bb4578803b0b122bac1638041002e0004152856f15061dc408f8ae90d822314040803680df0744023833500de000401d8aeb0b5e20e4574406f854a15bc574834f010200da032c03b15d60b8c5744061800216bc41c8ae880ab1674127822f0a7900964e7802480830dd41e7401795e200ec57582c708fe162459480010006010400b81d50401005e00b80550002010401d84e115d5015601d8aeb05c62ba2020caf100762bac2c4805515ca010457480610a2e0aea030c47f15e226a426480cf0982143419b404182160154572847f15e200ec57582c700021624574833b088a0aec213844f0a4e01344fd84c9055a176c45187f5113614ec13f888306560104045847c80ab11fc2c4853280a73a543998024809f069c136403b807600045788ae900820c0c033401d804200740ce822c803f3b9c4228e6b003d012e21383f4808b0d841d54041836201ec1ba8ad880772b945178449039500e64698970806f11242ed8427000609a44b7809700662334340862480530bd4283401f902a158401485e1003e0212016c56b05621c34327401f8692061c00f40259442018200fc8151cd6011200ac377107d000e5748095004a000c01c85a515e600543e580370d82111457882c7005a2b943a3858710262034020801515d2025401280030072169457987cb006e203440985af0b5200b4572874703661b0401d8e551dce2bc416383431cd6340c679828d0ca22c4c544851b1c0a3bf41c98e1b0e023a544fe8377054a01e423f8d7b003e2c5c6378a8d0c1a14dc4f880828083239c58088e300ca15e40738375027900de01c85a515e62a2417887d6802b009457880030072161c16380410371000e012809515e2000c224802d15ca00e42d785a90b4a2bcc5758a2f08de2a2457484270b4216742c38b0d04ea09ec0508aa31602040c07880150f96029c0e585b50fae11fc4d989b506ee247c4588b2114a605c408485ad03ea1b84111812b104a014c109805501520894193845508010056224827b15460284586858715d2109c03981bb0c5e0e3417688a3057e29aa001c02d15ca2bac5178747012a2ba457880390b0e00dc050809315e22ba404a8025005a2b9401c85af0b5216945798aeb145e11bc01b807304f602840dd804b1d2a340c679828d0ca22c4c2a385871dce1d1c28d8e0513aa1f04027800307362c5c6378089136a0054204404f9c0a00e42d28af315d2146c0168d0319e60a34572865116262bc404a80370a8e27543e080250b5e16a45758a2f08de09ec05081bb0096112474a85870c263b9c3a38a89084e18dc2ec8a0b136a042c46f804f082e22c441086450566228c037800307362c5c637886f0d622a042e4829f0d9a075c1aa812d0d0605dc34e40939af61fec09b8a4c81132b942d785a90b4a2bcc3a38aeb020e02243098a2f1162174c4f28b1f0d62172436586cd029102263e987d5052e1802039c0a104f6161c0958208800738644228e551cd6205439980230bc202141a487bb000601f2037c12b0411012e039889d160900de575802d15ca184c01c85af0b5216945798a2f08de1d1c54484270b4216743e5888f13b6020c22f86ab0b6a1f5c3ff847f13660ddc48f804f163e123c370876f0eda1fc4044864b04d2228406381490206115c182849e804b2ba45788095006e00e42d785a5004a161c171842704f602840dd8041056622ca020c27b088a2ba41718427005e011c451824f162a0cec39b84e080770b8c2138af112f6024c1a782ae806f00b46818cf3051a2b943288b13012a00e42d785a5004a151c6a88af3122e18c43a38ae90a36381457885a915d63864517846f1dce026472a85870076026472a802d15ca00e42d785a90b4a2bcc5758a2f08de3b9c70c8095122e10146818cf3051a194458980250a8e18c4574851b1c0a2bc401b807918de35ec58b89d50736012c42288150e66008c13d8e950bc202141a489930ece04ec3c48ad28077321458684490142295c03780eb0a8618ac02588451d2a010404d837d0bc202141a48993007635ec4bb809d14e100ee70c839b102a00ec3b3409d92be25844f285b68137273c10e85771af6094c39b4041805a2b9404a80390b5e16940128aeb089202842a1827b15e206ec2c38a2f15e6245c5448ae9084e16a431b85d9141611fc08588df14c220841dc82b30cb22ca4451895f12c2010204cc0390b5e16940168af315ca2ba42d48aeb145e11bc57880990a1a107c03985db0659) (ReplayFast.packedGroup 6 0x36000800d0b5e221a006c0010092006c681809f001a09a40238d7b009e0184679800f051a3214589806b01462c5c0098c6e80472b9413c83fb02a6053c5748056801b003400fc003000209a40d3808703f215542118ae900b6227400f810e801b003400086f115d10036000800d0b5e221a006c0010036019c5728af115da069c134804f15d20184213803b00e60bb4451846d0b420d4c006825f0aae321463780130d65003600d8049007a00040018e9500e607d40338ae515d228bc03d803b15e2122404a8e05102a3b9c134804f00c23bf472a8aed034e024c6bd802f0fda275452d8733004600742f0813b0f1215dc021806302420d242b78563000a016400680788027017400940738002012401e8e950036019c5728ae915e228bc03d85db0912025470288151dce161c77e85551caa069c0498d7b03a21dc46798131051a2c6c01787ed13aa296c3998023003a178409d87890aee010c2a88b29069209ec02c83cb0425019e000855504f20fec0a98ae900ce2bc2024c0031a7500f600a8e1880372bac00ac00115e2161c163800304d2069c04a804915d21b0421382e3107200ec00a85790b5e01cc00d88a3069e0cfc19e81210256246c0ff84ff08fe15bc01e808c80e70bdc578406f95e2161c57282dd0982291a00dc0010aaa006a032c1a704f20582021cee700e616bc03a401d813e158405387670bc20074021403582b6057401a40438692010a01dc0010ad2142c01d4061822a044c03e86008083295c58b80411909015e000842700ca0ba4000868100de074201ac0010b52112417e82b314a21cac3408a1080272a1c08380350025009e57884891dfa22a40b189cf004e16bc02b405980c2046c03b404180b231ba00bc041002d0096020802480ff0104342407d808201f203dc041013100160208004808b010402240098082002201cc0410071009e020802680af010402b407580820212039c0410121010e020804280270104009400d80820032036c0410135017e020808a80bb01040414037808200da02cc041010100fe02087d6807b010446b4035808201d2019c041088d00c60208072805b01044a7402380460292010cd3b1aa2141c04e401d80da00f45764017813e253c000842715e21a14054808b005a005c160844700120dec2ae870d108e047c00e800100f60dd404b401d803a227405581d4802f00042aa8035005a005c000803515e2176c04f894f0ea2109c34280a908d613b41bd8771113a015401988a3019a017c01881d4802f022c578813308a2008400b4035805a2bc4000842700fe069c2c3855504f217c41e483bf07962b3c1768416805b2bc42ed8001015215e42aa80688043000401a8af10bb6109c02c8068803b03b401f82810471005e00b8d3b19e60a341458af10152000429285130a462ccc70c8ae91c0a00440448c6f068a1fb400e8ae9088e02b4004809f15e20484386856f000a252200ecd510a0e1e6c17a87c1108a00b40578001084e2bc459985230a2602a401081210e1a007410b8a650d2a05a40b9805d0aaa10ec44a889d077e105a057c95103a900b67738af10d0a3a5473580ad005a0484386801d1caa158c2b4893b13de009a056c0a903aa2542055c533077a2982044c00115e21d4457484270156143404481af06060192055caf10ea22ba459985230a261a1405480cf03aa04844ec801d0ac615a434a80ab0102069c13c875881572bc4291851301520004077843f01c2260a054c0010129009653685770049029e2b0802280ef39ac0c38076814b395c57683e506f9028e6a882d6813b1e6c04e409f8002101c574409d8bbe011c3f4408f99e60a3458d8ae50ca2340c58b82e7011d01e61ac827080a32b943ad805080b30164570402d805a0002009c009002500e603c80388137002423c404b80962b8204cc46f15e500ee2ce803a812f06c447f409580060802049c0031a7612ea014cd3b0051003e679800e8007000c0004005800a2bca022c04515e500260048af2807300e4579408b8e622bca044c4f515e5020e2958af281032b14579407f8eae2bca03ec9b315e501e65d88af280eb1f7457940738fca2bca032c2b314c1016e2b582b1154e193a02cc26900f6031a029c003040215e2025c0ed11ed007e02d805f01a10016002891f003e0a5c57881f500022ba40338554803f12a403285af000a007c5d4891d00e600040fa855515d2019c578401f800a069c3c58af0800b01942d7804b122e0004254891f123a0ddc572826700ea2ba4702807f15ca00044fe8aeb145e16bc0fa88df13220a445038af10a1a17dc2ed8e5503a207d457885db0d0212247738efd000227f457588df1c32000c69d8d03097616742d085af1d2a39ac023858700ba04c4679824b04aa0a346bd8b130fda2754002807d00a6007c03c805880ff0a5c2fc810880fb340c1468b1315ca01ac0078b170926321203cc97d00fd01ce004807280eb00042aa407388ea19b2037c07b0c2d019657486c480c3061c03e404b86ee00042d488cf15d1011e5748001008e16bc025806100822bca030c001008e16bc55e86ad0ca22b92023c0470ca22b9202acae9084e074444e8033017d011e000801704d2011c0308aeb15d20b8c5788b730a4a080402a4061808e000400b82691a2e34540cf81a5009e080427681a315d2))) (q (ReplayFast.packedGroup 4 0x9a40d38065000a09e4031806d006615bc01f40098002001c5748af10bb61554034400795ca194401180010092003401e8e9500122bc42c384891dfa002c25d807f1cd63b9c0d38095000e003400d8af115ca1d6c51780510c26222422180710032003c0098ae8801f000401e809f1d2a006c0048e6b1dce2ba4702801f002221143e08e55004d001e6428275014209ec12f87ed000e003c702801f108a395401282171409003e00085a9001d00260048ae8801f00d42794009801a000c04f800115e202540d38269005a109c00b8ae50e86007403f8015001200cc01b888306f6157401c827b03fe012c02981d5001e0afc037401d801a005c023807f004600743788000803b0124679828d0516005c58d87ed007605d4003803d1c0a205400e801f1ca9007604f803d1d2a0004001800d14b62bc42448efd034e09a40168ee7003a04ec3c480630ade158c0228078802b000c0248ae519e60a3458d8d030042023c52b8c6f002a3212011c00d0a0e000c024875100fe33cc146828b16361fb468182f500521e6c0118d50802b006c0068015145e1d4403f888913360dac018816a802f003400d800110e6005a011c00d19e60102009c6f10001003e00d804d0c2613da006c0010dae000401180010aaa2bc42c3800d04f204cc1fd81810055) (q (ReplayFast.packedGroup 1 0xe0098ae88003000c006801b00022ba40038af10bb6161c3a8807f0aaa14cc23584ed00a9000e04f8001000600340038af10152161c00481d50242) (ReplayFast.packedGroup 0 0x60004006805f0035))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x840040010000000200000000000000000200880000008a0100084000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x840040010000000200000000000000000200880000008a0100084000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x840040010000000200000000000000000200880000008a0100084000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 31, 44, 53, 55, 59, 87, 91, 101, 173, 204, 218, 230, 235] 0x840040010000000200000000000000000200880000008a0100084000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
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
