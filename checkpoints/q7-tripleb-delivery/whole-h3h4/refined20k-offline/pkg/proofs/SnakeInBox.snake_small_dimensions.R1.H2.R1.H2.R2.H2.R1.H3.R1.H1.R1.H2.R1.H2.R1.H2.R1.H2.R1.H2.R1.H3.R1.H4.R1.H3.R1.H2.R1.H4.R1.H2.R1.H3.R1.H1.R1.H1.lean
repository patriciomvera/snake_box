import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x16a2744c895) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xc9d8c240)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x15222414809)) (.fork (leaf 0x15e2b45588b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0xfedf63ea)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1be2844f88f) (leaf 0x146685286))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0xe3dc024e)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1021fc2f83f) (leaf 0x114621440)) (leaf 0x1fa3746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1762744d893) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xd7da8248)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x20238440861)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x109e0c416)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xce19431843) (leaf 0xf0dda256)) (leaf 0x19e32c4784f))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0xb9d6c236)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0x19a2b44680d) (leaf 0x122e3e272)) (leaf 0x1da3a4728a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 7 3 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(prev h 22 4 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(inc h 14 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 63 [64, 47, 31] (by decide)),(prev h 28 5 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 25 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 18 4 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 70 [86, 102, 6] (by decide)),(inc h 32 6 (by decide))⟩,(up h 114 [116, 118, 82] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x13225c4a889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xd1d9c244)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1622bc1882f)) (.fork (leaf 0x1da2f4588ad) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x131832)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ee3cc5b877)) (.fork (leaf 0x14227c4e821) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xe9dcc252)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xb1d5c2b6)) (leaf 0x1ee2e45b897)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x11ae2e26e)) (leaf 0x2023846e8d9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1e634c59873)) (.fork (leaf 0x1ba2744d895) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x12681c)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ba3544e895)) (.fork (leaf 0x1822c456891) (leaf 0x154878))) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x1348b8)) (leaf 0x1f637c6d85b)))) (.fork (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x5d03a)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xea1b432845) (leaf 0xf8dea25a)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0xb613c2580b) (leaf 0xc2d7e23c)) (leaf 0x1f62ec5583b)) (.fork (.fork (leaf 0x1a228448889) (leaf 0x128e4a276)) (leaf 0x1de3a4738a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 9 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 123 [121, 91, 59] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 16 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 0 4 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(inc h 30 4 (by decide))⟩,(up h 112 [110, 108, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 20 6 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 5 3 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨⟨(up h 72 [68, 80, 104] (by decide)),(inc h 34 4 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d239c72869)) (.fork (leaf 0x16e27c4c897) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xcdd94242)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0xba16c0e81b)) (.fork (leaf 0x3543a85d0ae1562884502a) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x1025fd260)) (leaf 0x3a43c86d0d61a834c61052)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xe6dc6250)) (leaf 0x1ba334658c5))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x17a2e45a835) (leaf 0x2bf))) (.fork (.fork (leaf 0x18624c41803) (leaf 0x11762726c)) (leaf 0x1fe37c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0xdbdb024a)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e22c4578ad) (leaf 0x152874))) (.fork (.fork (leaf 0xf21d432835) (leaf 0x10ce12422)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x2023e470881)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xf4de2258)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x11d88a)) (leaf 0x17e2ec5983b)) (.fork (.fork (leaf 0x19e27c4780f) (leaf 0x125e44486)) (leaf 0x1ea39462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 85 [87, 81, 93, 69, 117, 21] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 23 4 (by decide))⟩,(low h 105 [106, 107, 109, 97, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 15 5 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 29 4 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(inc h 12 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(prev h 26 4 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 19 5 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨⟨(up h 71 [79, 103, 7] (by decide)),(prev h 33 5 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1b22844c889) (leaf 0x140850))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd4da2342)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xbe16c2784b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1021c436831) (leaf 0x106e0640a)) (leaf 0x1b235c4b857)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1c22844e891) (leaf 0x1468dc))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xed5d33a4)) (leaf 0x1be3446784f))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0xb5d64234)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x19a2444688b) (leaf 0x11ee36270)) (leaf 0x1e6394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xe0dba24c)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x185703604))) (.fork (.fork (leaf 0x1021e42c839) (leaf 0x111e1c268)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1722a452889) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xce18c23827) (leaf 0xfbdf03de)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0xc214427849) (leaf 0xc658523e)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x1a626c49883) (leaf 0x13c8c8)) (leaf 0x1ce38c63867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 10 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 56 [54, 64, 24] (by decide)),(prev h 24 6 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(prev h 17 4 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 1 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 70 [69, 72, 102] (by decide)),(inc h 31 5 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 13 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 60 [64, 44, 28] (by decide)),(inc h 27 7 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(prev h 21 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 6 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1aa2744a815) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xe615429813) (leaf 0xcbd9031e)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x13a2540e815)) (.fork (leaf 0x1762b45582b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x1005f93f0)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1288a0)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1de39c678c7)) (.fork (leaf 0x1e62dc59833) (leaf 0x2b7))) (.fork (.fork (leaf 0x12622c41803) (leaf 0x115623444)) (leaf 0x1c237c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1f63d4798b3)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xd9dac248)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xee1cc33863)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x10ae0e41a)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xd619431823) (leaf 0x12c828)) (leaf 0x1de33c4784f))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0xbcd722e2)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0x15e27c4788b) (leaf 0x124e42274)) (leaf 0x1d239462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 7 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 22 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(prev h 28 7 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 11 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(prev h 25 7 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(up h 71 [69, 79, 87] (by decide)),(inc h 33 3 (by decide))⟩,(up h 114 [116, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1da3345686d)) (.fork (leaf 0x1422644a889) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x123816)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xee1cc1b833)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x105e04406)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1c22844f891) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x12a824)) (leaf 0x1be344678c7))) (.fork (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x11a804)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x15626c45883) (leaf 0x138840)) (leaf 0x1e639c728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ba2844e895) (leaf 0x14267d284))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xdfdb824c)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1e22c456831) (leaf 0x15587a))) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x110e1a268)) (leaf 0x1f636c6585b)))) (.fork (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x2102202402803004)) (.fork (leaf 0x1622a453889) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xfadee25c)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xc4581300)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x16625449883) (leaf 0x129e4c496)) (leaf 0x1d239c63867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(prev h 24 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 95] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 13 5 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(inc h 27 5 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 21 3 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 39 [35, 55, 103] (by decide)),(prev h 5 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 73 [74, 65, 89] (by decide)),(prev h 34 6 (by decide))⟩,(up h 115 [116, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1ae27c4b893) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x122814)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x7e0dc17827)) (.fork (leaf 0x17a2b45588d) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x1035ff260)) (leaf 0x1aa34c62855)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x14227c4e899) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xe7dc838e)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ea3cc728e3)) (leaf 0x16a2944a835)) (.fork (.fork (leaf 0x15224444809) (leaf 0x118e2a26c)) (leaf 0x1fe37c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1f63cc71873)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xdcdb224a)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1622bc48831) (leaf 0x153876))) (.fork (.fork (leaf 0xea1942a835) (leaf 0x10de14426)) (leaf 0x1ba36c6985b)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x7)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x149862))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x12d8aa)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xc0d7a2f2)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0x1a224447889) (leaf 0x126e4648a)) (leaf 0x3b0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 23 6 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 15 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(inc h 29 7 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 12 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(prev h 26 6 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(up h 72 [71, 68, 104] (by decide)),(prev h 33 7 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1de39c5786f)) (.fork (leaf 0x13e2744d88b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xd5da4346)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xba16c2a853)) (.fork (leaf 0x15e29c4782f) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x108e0a264)) (leaf 0x1ae34c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1c62ac51883) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xeedd63aa)) (leaf 0x1be33c658c7))) (.fork (.fork (.fork (leaf 0xc611c21803) (leaf 0xb7d68236)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x1398c2)) (leaf 0x1e639c718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x14227c4d897) (leaf 0x145683286))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xe2dbe24e)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1e62d4598a3) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1021f43683d) (leaf 0x11361f26a)) (leaf 0x1ba36c6685d)))) (.fork (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x14620c11803)) (.fork (leaf 0x1d22e454889) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x12f82e)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0xe615c2a853) (leaf 0xc7d8830e)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x1aa2644a893) (leaf 0x12d653278)) (leaf 0x1ce31c53867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(prev h 10 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 25 3 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 17 7 (by decide))⟩,(up h 103 [101, 99, 111] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 14 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 62 [64, 54, 30] (by decide)),(inc h 28 3 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 74 [73, 76, 106] (by decide)),(inc h 35 6 (by decide))⟩,(up h 115 [99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xcad8e240)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x7a0d40e815)) (.fork (leaf 0x1762b4558a3) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xff5f73ec)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1f23d4728d5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x144858))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xe45c124e)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1da394668c5)) (.fork (leaf 0x1e62dc598a3) (leaf 0x2b3))) (.fork (.fork (leaf 0x3002043f07c0f01c030040) (leaf 0x114e22442)) (leaf 0x1c237c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ee3d479873)) (.fork (leaf 0x1762744d88b) (leaf 0x141852))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xd8daa248)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xea1cc32863)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x151872))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10a60d418)) (leaf 0x1c23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x110a1f)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xf1ddc256)) (leaf 0x1de37c6784f))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0xbbd702de)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0x19e27c4888f) (leaf 0x13a844)) (leaf 0x1ea3a4728a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 7 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 22 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 14 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 64 [63, 62, 60, 56, 48, 32] (by decide)),(prev h 28 6 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 11 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 25 6 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 18 6 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 114 [116, 122, 82] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1da3946686d)) (.fork (leaf 0x1722644b889) (leaf 0x13766727e))) (.fork (.fork (leaf 0xba15422815) (leaf 0xd259d338)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xea1cc1a833)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x105603262)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1c22844f899) (leaf 0x14c691520))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xeadce252)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xb2d5e2ba)) (leaf 0x17e2dc598a7)) (.fork (.fork (leaf 0x13623445883) (leaf 0x11be3026e)) (leaf 0x202384688a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1422744a88d) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xdf5b724c)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1be35c4f897)) (.fork (leaf 0x1e22c456891) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x110619268)) (leaf 0x1f636c6985b)))) (.fork (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x7506a)) (.fork (leaf 0x1ce2dc53827) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x12e82c)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0xd616c25843) (leaf 0xc357f2fc)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x340580a012223846010) (leaf 0x12964b494)) (leaf 0x1ee3a4738c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(prev h 9 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(inc h 24 3 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 16 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 0 6 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(inc h 30 6 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 13 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(inc h 27 4 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 5 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 34 5 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13466127c))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xced96242)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1422741081d)) (.fork (leaf 0x1622b4558a5) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x102dfe260)) (leaf 0x1ba3646a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1f23dc738b7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14968b514))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xe75c738c)) (leaf 0x1da3346588d))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1f63cc6d8d3)) (leaf 0x1722d44a835)) (.fork (.fork (leaf 0x10ea1b) (leaf 0x117e2826c)) (leaf 0x1fe37c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ee3cc69873)) (.fork (leaf 0x17627c4d81b) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xdc5b124a)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1e22c4578a9) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x10d613424)) (leaf 0x1101d9)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xf5de4258)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0xbfd782ee)) (leaf 0x17e2ec5583b)) (.fork (.fork (leaf 0x14224447889) (leaf 0x126645488)) (leaf 0x3d0760e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 23 5 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 15 6 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩,⟨⟨(conC h 6 (by decide)),(inc h 29 5 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(inc h 12 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(prev h 26 5 (by decide))⟩,(bitC h 43 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 19 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(prev h 33 6 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1de39c678af)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd55a3344)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1a233c2884f)) (.fork (leaf 0x17e2bc5582f) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x10760740c)) (leaf 0x1be35c69857)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x2023e4748b9)) (.fork (leaf 0x15629c51883) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xeddd43a6)) (leaf 0x1de3446784f))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xb6d66234)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x11fe38270)) (leaf 0x1e639471863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f23d4798b5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x12781e)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1762d459893) (leaf 0x1568fc))) (.fork (.fork (leaf 0x102a03) (leaf 0x13583a)) (leaf 0x1fa3746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x11620c05803)) (.fork (leaf 0x1722c454889) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xfc5f13e0)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0xb615c2a853) (leaf 0xc758723e)) (leaf 0x1822f45d89d)) (.fork (.fork (leaf 0x13a2644a893) (leaf 0x12c651278)) (leaf 0x1de39c53867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 10 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(prev h 24 7 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(prev h 17 5 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(inc h 31 7 (by decide))⟩,(up h 113 [114, 121, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(conC h 0 (by decide)),(pinD h 28 0 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(prev h 21 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨⟨(up h 74 [73, 76, 78] (by decide)),(inc h 35 4 (by decide))⟩,(up h 115 [119, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d239c728c9)) (.fork (leaf 0x10e195) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x121892)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xee15c1b817)) (.fork (leaf 0x1762bc5588b) (leaf 0x14c868))) (.fork (.fork (leaf 0xe21b435865) (leaf 0x1308b0)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x148689510))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xe65c5250)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1a233c668cb)) (.fork (leaf 0x1e62ec59893) (leaf 0x2bb))) (.fork (.fork (leaf 0x18622c41803) (leaf 0x1368bc)) (leaf 0x1be36c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1b627c4d893) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x12589a)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x2023e440879)) (.fork (leaf 0x1822c4578ad) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0x10c611266)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1488e0))) (.fork (.fork (leaf 0xe619431823) (leaf 0xf3de0258)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x18e15c23843) (leaf 0xbdd742e6)) (leaf 0x1f62f45d8ab)) (.fork (.fork (leaf 0x19e2bc4788b) (leaf 0x125643484)) (leaf 0x1ea3b472865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 15 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(inc h 26 3 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 19 3 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 99] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩,⟨⟨(up h 71 [69, 87, 103] (by decide)),(prev h 33 4 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1e23bc738af)) (.fork (leaf 0x1b22644a889) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd45a1246)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x20230440841)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x106605408)) (leaf 0x1b235c69857)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1c22844e899) (leaf 0x14d693524))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xecdd2254)) (leaf 0x1a233c6384f))) (.fork (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0xb4d62234)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x1962ac45883) (leaf 0x11de34270)) (leaf 0x1ce394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xe05b924c)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1da394568a5)) (.fork (leaf 0x16e2d4598a3) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x11161b268)) (leaf 0x3e86f0dc1b63486509a)))) (.fork (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x2402803004003004)) (.fork (leaf 0x1d22a453889) (leaf 0x14a864))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xfb5ef3dc)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x11f80e)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x1a625c49883) (leaf 0x12a64d498)) (leaf 0x1de39c71867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 10 3 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(prev h 24 5 (by decide))⟩,(up h 107 [108, 105, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 17 3 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 95] (by decide)),(inc h 1 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 69 [65, 85, 101] (by decide)),(inc h 31 3 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 13 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(inc h 27 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 21 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 39 [47, 55, 103] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 73 [75, 65, 105] (by decide)),(prev h 34 7 (by decide))⟩,(up h 115 [113, 119, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d239454869)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13f84e))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xd0d9a244)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x7e0ec1782b)) (.fork (leaf 0x17a2c4568a5) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x103e00260)) (leaf 0x1aa3144a855)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1822844f89d) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1298a2)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xb0d5a2b2)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x15226444809) (leaf 0x1378be)) (leaf 0x1be33c4f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1f63cc59873)) (.fork (leaf 0x13a26c4a88d) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xdd5b324a)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x1de33c5788f)) (.fork (leaf 0x1e22c4568a9) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x10e615428)) (leaf 0x1ba36c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x5602c)) (.fork (leaf 0x16e2bc538a3) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xf7de825a)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0x11e80c)) (leaf 0x1f62ec5983b)) (.fork (.fork (leaf 0x1a224446889) (leaf 0x13b8c6)) (leaf 0x3d0760e81ca38862064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 9 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 23 7 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 0 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 12 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(prev h 26 7 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 20 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x2023c4778b1)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x124818)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xbe16c2b853)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10960b414)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1fe3ec798db)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14785e))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x12b8a6)) (leaf 0x1be33c6584f))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb8d6a236)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x121e3c272)) (leaf 0x1da39471865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1be2844f897) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xe35bf24e)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1762dc598a3) (leaf 0x1578fe))) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x113e2043e)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x12222408809)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14b866))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xfe5f525e)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x120810)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0x1aa2744a893) (leaf 0x13d84a)) (leaf 0x3d8770e81ce31853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 25 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(inc h 32 4 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 14 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 28 4 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1aa2744c895) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xb615429813) (leaf 0xca58d240)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x19222424809)) (.fork (leaf 0x15e2b45582b) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xff5f725e)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1be2fc5089f) (leaf 0x146685508))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xe3dc037e)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ba354668c5)) (.fork (leaf 0x1762dc59833) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x114e2226a)) (leaf 0x1ba3344e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1b62744d893) (leaf 0x13be704de))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xd85a9248)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xda1ac32863)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10a60d264)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xce19431823) (leaf 0xf15db256)) (leaf 0x1be33c6384f))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0xba56d236)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0x15e27c4888f) (leaf 0x12363f272)) (leaf 0x1ea3a4728c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 7 4 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 14 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 28 6 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 11 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 25 6 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 18 5 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 71 [72, 79, 87] (by decide)),(inc h 32 7 (by decide))⟩,(up h 114 [116, 122, 98] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1da394668ad)) (.fork (leaf 0x1422644b889) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xd1d9c336)) (leaf 0x17e2dc5783f))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1da2f4568a5) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1de1bc3582f) (leaf 0x1318b2)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1822844f899) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xea5cd252)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xb255d2b8)) (leaf 0x1722dc4b837)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x11b62f26e)) (leaf 0x2023846c8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x17a2744d81d) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xdedb624c)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1822c456831) (leaf 0x1548f8))) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x10fe18268)) (leaf 0x1b634c6585b)))) (.fork (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x6a054)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x15a6ad558))) (.fork (.fork (leaf 0xea1b432825) (leaf 0xf95eb25a)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0xd613c2580b) (leaf 0xc357f23c)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0x1a22c448889) (leaf 0x12964b276)) (leaf 0x1de3a473867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 9 5 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 23, 119] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 16 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 0 5 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 30 5 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 13 3 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(inc h 27 3 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 48 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(inc h 20 7 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 5 4 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(up h 72 [68, 88, 104] (by decide)),(inc h 34 5 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1ae27c4c897) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xce595242)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x13a26c0e81b)) (.fork (leaf 0x10d1ab) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x10216d) (leaf 0x1025fd3f8)) (leaf 0x10f1d3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1f23dc798b7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xe75c7250)) (leaf 0x1da374668cb))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x1722d452895) (leaf 0x63e))) (.fork (.fork (leaf 0x18628c41803) (leaf 0x11762744c)) (leaf 0x1be36c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f63dc79873)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xdbdb035e)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1622bc56831) (leaf 0x1528f4))) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x10d613266)) (leaf 0x3b03e0700d91ac3504c058)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x2023e460881)) (.fork (leaf 0x16e2a4538a3) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xf55e3258)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x109147) (leaf 0xbf57723a)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0x12223c46889) (leaf 0x126645274)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(bitC h 20 1 0 (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(bitC h 53 0 0 (by decide)),(prev h 23 4 (by decide))⟩,(bitC h 40 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 15 6 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(finish h)⟩⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(prev h 29 4 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(prev h 12 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 26 5 (by decide))⟩,(low h 108 [107, 106, 112, 124, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 19 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(bitC h 34 0 4 (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(up h 72 [71, 70, 68] (by decide)),(inc h 33 6 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1b22e44c889) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd55a3246)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xde1ac2784b)) (.fork (leaf 0x1622bc5382f) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0x107607262)) (leaf 0x1be35c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x2023e47a8b9)) (.fork (leaf 0x14e29451883) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x1be17c2d857) (leaf 0xeddd4254)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0xb6565234)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x11f637270)) (leaf 0x1e6394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1f23d4798d5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x144681286))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xe0dba372)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1de39c578a7)) (.fork (leaf 0x1762d4598a3) (leaf 0x15687c))) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x111e1c436)) (leaf 0x1ba36c6a89d)))) (.fork (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1d22a452889) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xfc5f125c)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0xc214427811) (leaf 0xc6d8623e)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0x3485909a12c25049812) (leaf 0x12be50278)) (leaf 0x1ee3bc73867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 10 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(inc h 24 7 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 111] (by decide)),(inc h 17 5 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 1 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(inc h 31 6 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 13 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 27 7 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 21 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 35 3 (by decide))⟩,(up h 115 [119, 123, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x13e84c))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x121812)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xea1541a815)) (.fork (leaf 0x1762bc558a3) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x130830)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x148689288))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xe5dc4250)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1e62ec598a3) (leaf 0x2b9))) (.fork (.fork (leaf 0x14622c41803) (leaf 0x13683c)) (leaf 0x1c237c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1f63d479873)) (.fork (leaf 0x17627c4d893) (leaf 0x13de74282))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x12581a)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x2023c440871)) (.fork (leaf 0x1622bc568a9) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xea1cc32835) (leaf 0x133836)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x148860))) (.fork (.fork (leaf 0xe619431843) (leaf 0x12c8a8)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0xbd5732e4)) (leaf 0x1f22e45b839)) (.fork (.fork (leaf 0x19e27c4788b) (leaf 0x125643274)) (leaf 0x1ea3b4728a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 15 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨⟨(up h 71 [69, 79, 103] (by decide)),(inc h 33 4 (by decide))⟩,(up h 114 [118, 122, 82] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1722644a889) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x123896)) (leaf 0x17e2bc4f83f))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1722dc1c837)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x108a0f) (leaf 0x106605262)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1822844e899) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x12a8a4)) (leaf 0x1a233c6388f))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xb4561234)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x19626c45883) (leaf 0x1388c0)) (leaf 0x1ce394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xdfdb836e)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1ee1dc39857) (leaf 0x110e1a432)) (leaf 0x1f636c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x610a212422843084)) (.fork (leaf 0x1722a453889) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xfb5ef25c)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xc4d82302)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x1a625449883) (leaf 0x12a64d276)) (leaf 0x1ee3bc738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 24 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 1 2 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 13 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 13] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 59 [57, 43, 123] (by decide)),(prev h 27 5 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 21 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 39 [35, 7, 103] (by decide)),(prev h 5 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 73 [74, 65, 105] (by decide)),(inc h 34 7 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10aa13) (leaf 0x1d239464869)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x122894)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0xde19c17827)) (.fork (leaf 0x1da2f4568ab) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x1035ff3fc)) (leaf 0x1ea3746c8d5)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x14227c4e891) (leaf 0x1458da))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x129822)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ee3cc738e3)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0x19224444809) (leaf 0x13783e)) (leaf 0x1fe37c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1f63cc69873)) (.fork (leaf 0x1422744d895) (leaf 0x142854))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xdcdb2362)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1822c4568a9) (leaf 0x1538f6))) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x10e615266)) (leaf 0x1f63746d85b)))) (.fork (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x87)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xf75e725a)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0xc157b2f4)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0x14224446889) (leaf 0x13b846)) (leaf 0x3d0760e81ca38852064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 4 (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(prev h 23 6 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(prev h 12 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 26 7 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 20 3 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1de33c5786f)) (.fork (leaf 0x17627c4e89b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xd65a5348)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xea1cc2a853)) (.fork (leaf 0x1de2bc4782f) (leaf 0x150870))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10960b264)) (leaf 0x1be35c63857)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x12b826)) (leaf 0x19e32c6388f))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0xb8569236)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x12163b272)) (leaf 0x1e639c71863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x14227c4b88f) (leaf 0x145683504))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xe2dbe37a)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1e62d459893) (leaf 0x15787e))) (.fork (.fork (leaf 0x1021f42e83d) (leaf 0x113e2026a)) (leaf 0x1c23746689d)))) (.fork (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x18620c21803)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x12f8ae)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0xae15429813) (leaf 0xc8589310)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0x16a2744a893) (leaf 0x12de54278)) (leaf 0x3d8770e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(prev h 10 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 25 4 (by decide))⟩,(up h 107 [111, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(inc h 32 3 (by decide))⟩,(up h 113 [115, 121, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(prev h 14 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 62 [64, 46, 30] (by decide)),(inc h 28 4 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(up h 74 [73, 78, 90] (by decide)),(inc h 35 7 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1aa2d44e895) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe615429843) (leaf 0xcb58f240)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xba1540e815)) (.fork (leaf 0x1762b45588b) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xffdf83ee)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1be27c4d897) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x128820)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1e62dc59893) (leaf 0x2b5))) (.fork (.fork (leaf 0x102181) (leaf 0x11562326a)) (leaf 0x1c237c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1b62744d88b) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xd95ab248)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xde1ac33863)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1518f2))) (.fork (.fork (leaf 0xf21d439865) (leaf 0x10ae0e264)) (leaf 0x1c23646b899)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x2023f47a8dd)) (.fork (leaf 0x16a2b4548a5) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xd619431843) (leaf 0xf25dd256)) (leaf 0x1be33c4784f))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0xbc5712e0)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0x19e2bc4888f) (leaf 0x13a8c4)) (leaf 0x1d2394628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 7 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 22 6 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(bitC h 63 0 0 (by decide)),(inc h 28 7 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 11 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 25 7 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 18 7 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 114 [116, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1b22644b889) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xea1742a815) (leaf 0xd2d9e33a)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14e86c))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x105e04262)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1822844f891) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xeb5cf252)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xb355f2bc)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x15623c45883) (leaf 0x11c63126e)) (leaf 0x3846f0dc1b034050060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x17a2844e895) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xdf5b736c)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x14227c4e89b)) (.fork (leaf 0x1622b448831) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x110619430)) (leaf 0x1b634c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x79072)) (.fork (leaf 0x15229c52889) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0xda19422825) (leaf 0x12e8ac)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0xd616c2580b) (leaf 0xc3d802fe)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x12e25449883) (leaf 0x129e4c276)) (leaf 0x1ee3a473867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(prev h 9 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 24 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 16 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 0 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(inc h 30 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 13 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(prev h 27 4 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 5 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 73 [74, 75, 65] (by decide)),(inc h 34 6 (by decide))⟩,(up h 115 [116, 123, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x1f23a4738c9)) (.fork (leaf 0x16e27c4b893) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xcf597242)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xea1941a825)) (.fork (leaf 0x1da2c4568ab) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x102dfe3fa)) (leaf 0x1aa34c62895)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe7dc8250)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1d239c728e3)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0x13224444809) (leaf 0x11862926c)) (leaf 0x1be35c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xdc5b1360)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1da3345688d)) (.fork (leaf 0x1e22c457891) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x10de14266)) (leaf 0x1be3746d85b)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x85)) (.fork (leaf 0x16e2bc548a7) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x12d82a)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0xb212422809) (leaf 0xc05792f0)) (leaf 0x1f62fc5d89b)) (.fork (.fork (leaf 0x16224447889) (leaf 0x126e46274)) (leaf 0x3d0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 8 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(prev h 23 5 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 15 7 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(inc h 29 6 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(prev h 12 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 26 6 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨⟨(up h 72 [71, 68, 88] (by decide)),(inc h 33 7 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1de39c6786f)) (.fork (leaf 0x13e2744d893) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xd5da4246)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xb215c2a853)) (.fork (leaf 0x17e2bc5382f) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x1328b4)) (leaf 0x1ae34c63897)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1662ac51883) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xee5d53a8)) (leaf 0x1a233c4784f))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0x11b806)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x139842)) (leaf 0x1e639c718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x144e82502))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xe25bd24e)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1622bc568ab)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1021f43685d) (leaf 0x1358ba)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x12620c09803)) (.fork (leaf 0x1d22c454889) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xfcdf225c)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0xae15429843) (leaf 0xc758730c)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x16a2644a893) (leaf 0x12ce52278)) (leaf 0x1ee39c63867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 10 6 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 17 6 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 14 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 21 7 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 74 [73, 76, 90] (by decide)),(inc h 35 5 (by decide))⟩,(up h 115 [123, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d239c728a9)) (.fork (leaf 0x16e2644b893) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xcd593242)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1762bc5582b) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x101dfc260)) (leaf 0x1e634c49853)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ea3545a875)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xe65c5388)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1ea2d459895) (leaf 0x2bd))) (.fork (.fork (leaf 0x14624c41803) (leaf 0x116e2626c)) (leaf 0x1be36c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ea3cc69873)) (.fork (leaf 0x17627c4d88b) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xdb5af24a)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023f44087d)) (.fork (leaf 0x1622bc56891) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1ea1d439835) (leaf 0x10ce12266)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x2023fc60881)) (.fork (leaf 0x1ca2b452825) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xf45e1258)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0x11d80a)) (leaf 0x1f62f45d83b)) (.fork (.fork (leaf 0x19e2bc4f88f) (leaf 0x125e44274)) (leaf 0x1ea394628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 23 3 (by decide))⟩,(up h 105 [121, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 15 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 29 3 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 12 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 26, 122] (by decide)),(inc h 26 4 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 19 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨⟨(up h 71 [79, 87, 103] (by decide)),(inc h 33 5 (by decide))⟩,(up h 114 [122, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1e23bc678af)) (.fork (leaf 0x1722844c889) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xd4da2246)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xea1942a845)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1021c436851) (leaf 0x106e06262)) (leaf 0x1ee37c6c8d7)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1822844e891) (leaf 0x14685c))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xed5d3254)) (leaf 0x1de37c688cf))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0xb5563234)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11e635270)) (leaf 0x1ce39471863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xe05b9370)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x16e2d459893) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x11161b434)) (leaf 0x1c23746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x640a813024043084)) (.fork (leaf 0x1622a452889) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xfbdf025c)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x11f88e)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x16626c49883) (leaf 0x13c848)) (leaf 0x1ee39c718c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 10 4 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 56 [54, 64, 40] (by decide)),(inc h 24 6 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 17 4 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 1 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 31 4 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 13 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 13] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(prev h 27 6 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 21 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e23b4668ad)) (.fork (leaf 0x16e27c4b817) (leaf 0x13666527e))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xd159b244)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0xde1ac1782b)) (.fork (leaf 0x1622b45288d) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x103e003fe)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1c22844f89d) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xe95cb252)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xb155b2b4)) (leaf 0x1722dc53897)) (.fork (.fork (leaf 0x19226444809) (leaf 0x11a62d26e)) (leaf 0x2023846f8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1e638c69873)) (.fork (leaf 0x17a2744d895) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xdd5b3364)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x17a2d44e895)) (.fork (leaf 0x1622b454831) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x134838)) (leaf 0x1be36c6985b)))) (.fork (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x5702e)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x159eac556))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xf85e925a)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0x11e88c)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0x16228448889) (leaf 0x128649276)) (leaf 0x3d0760e81ca388620a4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 9 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(prev h 23 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 16 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 0 3 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 30 3 (by decide))⟩,(up h 112 [111, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 12 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 20 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(up h 72 [68, 80, 88] (by decide)),(inc h 34 3 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x2023c4748b1)) (.fork (leaf 0x13e2744d81b) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x124898)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0xee1cc2b853)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x109e0c264)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1478de))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xf05d9256)) (leaf 0x1de33c6588f))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xb956b236)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0x19a2744680d) (leaf 0x12263d272)) (leaf 0x1ca38c62865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17e2844f88f) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xe35bf37c)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1762dc59893) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1021fc3785f) (leaf 0x11462126a)) (leaf 0x1ba3546685d)))) (.fork (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1322240c809)) (.fork (leaf 0x1762bc568ab) (leaf 0x160eba296))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xfedf625e)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0xb615429843) (leaf 0x120890)) (leaf 0x1fa2f45d89d)) (.fork (.fork (leaf 0x1aa2d44a893) (leaf 0x13d8ca)) (leaf 0x3d8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 25 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 18 3 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 70 [78, 102, 6] (by decide)),(inc h 32 5 (by decide))⟩,(up h 114 [113, 98, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 14 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 63 [64, 55, 47] (by decide)),(inc h 28 5 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 36 1 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0xa400e8017001e003406d81a30412078210ac5b70b61084e46e85fd0c3e025c05281d903b6081c400820b8d7e1acc35041e183960782104c4e5083e23742fe80a5040e20040ed861703b1081e47382db067624941a141fb91ce100c471834d03f507860f0806883f71954117409f91ba14a404f8526814b07ec46e40a1814a02842924097812e2372102c8dd006600d40128027004607cc47342038f3a0f3c0ec41ff886e0fca0fdc0ad014614920fbc7830eee0a3a0f9c1b703a207240e041f1869a03cc19f41ed88921a0c23786a100ea066a0f5c5730975078e1a6833e83c30484036832b01510776068819b0d02190435141db8d561aec35041d78d3e263434e40ef9ac203bc6b14097812e026429241d58066017446e8035004a008c0ea8777035607040e488e683ab00940118033006a009c46e805d03aa075c0e081c911cd076624589670919075e3c1824b051d07560e8878304960a3a0e8c5fd087611b20e7c93d051d0736221846c839723840828180836f1ddc0db40db81b6237a0d9c6a1036606e20e4c8e10c1a03e40c141c78112028406841c58a7a25dc29f41c38db61b7447941c188da259c23541bb8f061ddc14840ed91c2183407641b991ba149c4bb8524835f239c07981ae836f1df43c188e304020a3a0dac6cd131a1b2a0d5c5fd035506ce050819a8363237429286a1014a066a0d7c34b068106060c088e0835b1a04322869e83571ddc224846c831723840c980f9030d03b6076818a834f09bc13580ce834720d441b80d581aa237a0cfc6cf13121b4a0cdc6df0db203420ccc3bb0dbe1a8a0cbc2cf06ce0cea0c8c73f0e8203420c6c369067505ee1048207019505e66c18d92825704ac5e1417782562f020bac12b177d05c60958bbc82df04ac5dd40f781ee2b520b6c0f715a505ae07b8ad082d303dc567416581ee2b32088c111158d05860888ac482bf0444561415d82222b020adc111157d045608a8aa682af04545524155822a2a8a0a9c1151541054608a8a9e829f002c54b414581be291a0a1c0df1489050606f8a42827f037c520413b8092288208ec11d142104de08e8a0e823f047c5014125823e2802089c9f3024a044c4f24135824a2782099c8d903a1029e46c80a680d3236403441318a96131c296412f8c9e203433f412d97b619a45ee412b976e00045dc412191b21394053411b80a6013208cca1914360176204805d11c5045654d80dd1539044655d84e51579040e56b8ad90203030446e850311bd03de56480e31595012e5448a87122a2982005c00b14ea2a12005c12b0096037c524811714760484513811d142e040c0808111022a046407b800b1b22363c4d3400b801626d207bc0f71385046608c89cc822b04544ed4111822227aa080c10113f5040e08d8a088097037c08b8049023a047c52e8a5f149a291c51b8a391456288c5088a03025a044c08189e313ca277c4e9804b13a104b64f9848513dd04ae06f8117009229c45398a61025229645238a39144228644848a1a8253298452589131499049609289cf01a62742092c10313a5037e51e80df147d045e0248121144901260928129022e044c08189f513ee27bc4f189e513be274c02489d08253047c5024125823a284a090c121023e046c5034121823a285208fc9fd000627fa08eca0b01b2283208dc101022e27e2080c111020227a2088c1150222276208ac119022a272a08cc1190236363c6c689a48237002c4d9411981ee270208bc1010226279a080c1110202275a088c1150222272208ac115022e36346c589a2822f002c4d8411581ee26fa089c10102062752080c1110202271a088c1110226362c6c489a08227002c4d7411181ee26f2081c101138a040c0888d871b0a2672088c00b1355040e07b89b8820304040818d891b0e267a081c00b135904064dd80f791b226da005c8d5135100260048951001503d6004894f001503be004894d0015039e004894b0015039600489410015001e004892d001500160028903000d038e0028901000d037e00288ff000d000e00288fd000d000600088fb0005037600088f90005036600088f70005034e00088f50005034646d88d711dd033e46c88d511d9033646b88db11d5032e46a88d911d1032600588cf0011031e3d2800a818b1e8c00540bd8cea001a05cc673000d02de3378006816b19b400340b38cd6001a058c63b000502be31b8002815b13dc00340a589ea001a051c4f3000d02862788006813f13bc003409d89d6001a04cc4e9000d025e2738006812b12e4001408f896e000a046c4b50005022e2188006811310bc00340878856001a03ac429000d01ce211800680e31084003406f87e2000a035c3ed000501961f4800280c70f9c001406187c6001a02fc3e1000d01661ed800680af0f54003405587a6001a027c3a70005012e1d2800280930e8c0014047800e0e840024045800e0e7c0024043800e0e740024041800e0e6c002403f800e0e64002403d800e0e5c002403b80060e44000403980060e34000402f80060e2c000402d80060e24000402b865e0022014c0470009009e0168000804b00ac000402380520002010c0270001007e0028021000d0076002801f000d005e002801d000d005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xedc297410f8c9a1a9a080c5b90b6e066a06bc6e30dce0342030c8df0a82035c03080d081e31f644c387da81db1c7c47140d791be009c04c854081ab0cfc47340ab8a522372053c1010a122382052c34f11cd02562478065011f126c068407b81e2013203bc07700f6032a034c2d905ae032a032c48f00e6122a01ac72111c500ce68688111a1d00a63a7875101a1009e29e88de804b1e143c888f280470ff423640218d12033200ec74d0e92034200dc5c711e5006646e8033006a000c0128027004601a4473882301b607cc00c81b911ce237426482128033009c01288e711be088c46f8023004e0094019803511ba008400c806911ce07cc06d8823037600a4001801f003a034c008800f0426025c0528065106e068c4c480d70396239448c80a705b602ac3ff820d003622a4453828d03a6097434181330d6a1a82032c8dd11ce208c06d81f30426025c0dd81d70c8e027c050822b11be019446e88e7104607cc0dd80ed11c608040e4836903490196113822f041a0a3421e846f00ca06a44b1847f01aa043c454825d03d219a40da40658142025c032809f011e02541018207115219a412e4065819a019403185b0842706ec109822503b6100c471420b83361a82102cb11164d05665af815916c106de3c9876c81db081447081a1024102be20885ac80d32374019803500060094013802311ce208c06d80af0372132446e88e71046036c03481f2815f008c0128033004e00d400180d301da085c46e88e711be07cc11188dd11ce208c0db80db013e028404b8227015e06a409040af91ba239c41180db012e02940db81d70c8e0284470809f015e105c066808f04060dac32988e711c607e407c81e2815f1e740eb85b1011e019406680af0416076211cc8e109fe17ba11bc8e5059e0c640e542338cce20d40da41d5857e0752111c22311c908be20e88a7021d089e46e882303ae185c282820511c6089c20b86470199089e47381f90b6216a42c1836b03c5043e47085a90b5606a4087818084470b3c18d81ca842f237447380db104607cc034c05d11ce06dc0eb8213127a0a3c1118499080601a405988e3047a087c10b88e08447075c32780d0842f03e419f42138d0610f4350846f0932066a0c1c18311c108263ff89891005028605088dc8407237404b80a10b5d07de26184ba83db07b447241398dd604e20f6c30312860c1a0e5c30311c9070603880750921039e69d80e71a7903b601a8025004e008c06980ed11ba000c4738823036e239c46f81c10342238410288e304020da40d241c191ce072c10288e304020da40d240ed8046009401988dd11be03b401a8027038224f40fb41c991c206840e541b3858a0d0a0d2c20511c607c4473414b990a09c46434139893e1e9a076c5fd11c2068407640db8bfa072200cc14b004a008c019803501b6006446e8003004e034c0d280db00460064013802511ba034c0018033006a052c4118138834b208c20f81bb11ba07b447081210c46069447181db0d06239c0e481b301f20d3447384e30b5222a40fdc1f9067d06960eb88dd08060ff40d6864d034a0344066854b09fa14aa0d9c087036506960eb840303f504e646e81ed11c206943068138834b07b4470841f11ba06e409083cf040606940ec413981da04e40c142038376075c3c981db0406238c0fdc3fd035a193406684bd01a107b60dd88dd0bfa13fc102809f11c607b40edc29112720a320a5c023004e0094019803511ba07cc473414998ae31b20a3cccb01ca333209ecd5d03f5036e4728021004e006446f88e711ba00cc0148035004a008c00180d30412107c09e88dd11ce208c0dd85fd0166081403a88e3042e1a0c35081b10336185c46e88e7104617f404f8505012e029434186a10f260814471841f03ae036c0ec81db0d66052c46e85fd083e239c46f81390292051c06b831b040e084c16d8218829716a42d881f906d6160c110821281b7239c46f80db01aa246c19180af019a01941a682010b62239c079814b067d04f609e81c9044606a411582270932100c24888e3087a085a113c1bb11ba208c11581d90416089404b88dd104606ec11280a5013e089c46e882303ae10f4341846f036216c4032808f019a02bc18d82cf060508ae3c98229841a0a32113c20d051908960eb80d10336193435088e30d06085a111c023004a0482110c2cf0675086649d8340838f0b1419e41b18d421b640e381b0815f198c0578800842f0804146420591ba17f40eb81ad0c9a100c1fe8204841307cc46e4207814a025c4004205819a0344282809e827b238446f81a101b604f40c0420380ea100c23788e3087a07d414640ef81de359a0fdc0ef1ac90786405880911e506a630f81a911c101b621e846e8033006420f806c83ab0d241a141858686249419d412191c206144918180816717f421d846e815302cc05a869c80db188410140198566006447240698806238c1a68655045d0066125825311ce0064167833b124a0d0a00cc00303aa08fc12588e7006a008401388df004607dc01288dd1046075c327820504a607ec068841f0052007400b800f001a078410988e1039206840d48097014a01a40ec806d03b60064054812101ae0c8c103880083c3000c0ea823f0496239c01a8021004e008c0fb802511ba208c0eb864f040a094c0fd80d1083e) (ReplayFast.packedGroup 6 0x96a146c80d101e034212dc649051907c6130891f04b507560ea88e6837f239c1a6858301a906f6473834d01fe035203dc1f111cd019e0df81bc80a3019c028807a85bf112c12442a7854e1dfc47142a383ca079c06542a1838616fc0cd429d8cc209b214dcc93192a052c63c8c5b18c9085e6308c7a8427318463a4207986e312a0f9cc0f184106166078c2682df05bc0c241eb96ca2dea0adc15b169d07a659d8b4e83a72cec5aa415182a22c9a0aecaeb1609040e0818afe826f2bac57f412d800e084c61c4007800e081c6114007825a04dc0ae8007179904b60968c10826f074c09b82a31725074e0d482a116f906a60b2829d16cd05960ad829b16a1056e0ad82171679056e0a881f31651054609c8165162504e6081815b1601046e06c801302f6046a081c15102062bb2072c77b01ca04e206ec50b0f5a037426f84c503d5058646287548227044c0b04125822629e409281d3151d05460898151035229ea073c0e703d1080e10181e885bb342c68d42db9a12346a16acd0b1a310b4e6848d1885a333a467d42cd99d233e2165ccab02e90b0e6418c988583320464c42bf9906325a15ecc81192d0aee62b8c6e857330b462042b7985e310215acc2f18850ace0b58c1882572e1c09542b1971204aa156cb5d16e10aae5ad8b7085532d745b9416d96662d1a005c00b163d058653c8150822705840898a5282c3293c53341459ad605120a0cd69028904d66b48d6e823b0474583400b823a002c584411f826a2bba08ec2a9028205b40b0811f023a2ada154c13515e90a9609a8af0828b35b40a240ef9abe03ba0f4cd4d03d108be6a4822e81cf349407342039a46039a0bbcd2102ed05d665d817482e332e40b84147996e051c1018cc4828f051c6694213983e081e0968c0c82d72f5c0b5416997a605a20afcbcf02bd06165e5815c825b001c0c28207179204b45ef420784262fca0c2c207180104ae5cc812a82a72e5c0a9413f972a04fa0b7cb91026d001e151816f000e2e3c0c28b9e800f001c5d642a396f20a865b1829d969a0a6e59c8217964a07ce587816595fa056e0818ae882a32a34092410383a6040c0b2815b155a2a2c0a8410382062b6a0e9ca770353293c531411993be04620bcc9dd023105160bc814503a635e20a2c1451b0105e60bc81a903a635da0d4c1451afd039e0738d3903e634ba073c0e71a8505de0bb8d3703e634b20bbc0e71a8105d60ba8203199105d60a38cd682e305c41018cc682e3051c66a416b82d605c40968bea82e3084c5fd416b840e30220b4c16902d604b45f3416b84262fe20b4c207180d057e0af8169025a2f8a0b4c21317ed057e1038c0482bb05740af812d17c1057e1098bf482bb081c601412b825605740c28ba682bb001c5da415382ee054c0c28ba482a7001c5d9413f82ea04fc0c28ba2827f001c5d8413782e204dc0c28ba0826f001c5d74135826a05ac08f8ab302bd04d60818ade824b04940b4815d02a62aba092c10315b9046609f81a9023204dc0928135042d06c669888371a65022604481b0851b000434686630c7d0a2606c83f907e5013606c805100990a1e3ce8757052504ce46e854f026506ce4738349036507de06e81f685070364033804c80f7036403d40238882008a115c79d045507fe06c81fe826304c446e412f800a04ba0cbc19711cd0a0654484a1150d09fe237896108e9061e4708183123a061a13dc34111cd09e619d88e684ef0d0c473426f8a5e2372116c22d11c509b6000863e84d7001433f42698bd623820dec0010379099e39288e28123037404842318462238a11ac23511c5034e07184fa8063034c018426386122392130c30511c9097618388e484b70c2c47242558a4e237207ac0f51191002600488cc849b17b4470424b867a239a0c4c18911c1092606c83f2848f17bc47042438bca23820aac3c111b9047e0aa811f15222a1c2508a88823f29d408f401d990a007464342418bf2101c23840b3877a02ca11fcb0b0aa62c3211dc7930d061b4a10bc21713e1047e08f8a7c83d307a46ab422f83d2355208cc119143906a60d48a2c844f2d7c2de8b60844b32143a18c86830b2e743138b9a82af2db45af892b16c1053e61886e11865050e14689110529043e0cd810f01a104ee0fa82928217043408580ca82530ad408bc41d091504560c288e6804f237c27180268223034c1d740f7899e237206fc4db0b6e16aa024c6fb0dee0332005c157044a03dc088811d157204540a1813b0016012408b80df152e2a64094814f149a2a2422d8a1a829f288451c814f149a2a2423c8a2a829f291c5198a4514b629b453a8a80827704ec52a814f009629a20a1c14f0096050c5368a8300162a62112c10315c5055e5728af68283040c570411d82ae050408f8a83023a050c5374141952a047c53a8a7c823f04745358a690252044c528411d822604ec52b411382820894113811d023e085c08942278232287a112c1a9145d085e4f683d113dd001e5d480071755084e5f7800517e1081e5fe868717fd080e65e879d197d07ce69488251a4d07a66a980a51aa1074e6b980f51ae905166bd80091af9050e09d8a5b028a06a408b8a368277050c0e981190275074e0d48a328207237456b810311c2142456c41bb89c618542d741a99452107c51541a58eee0ef4344869e8267))) (q (ReplayFast.packedGroup 6 0x4421f8cb0b0ace2c321f7c7fb132e1ff21f6c00501a1030647080c103910cb65c683d717150466196811907d62c0a08cc11916310fae5858b0d15f6248457c4211988e08446224111888a0442199c20106650fa6266865307cf1f4c4cb87d487cb20dc0e543e38c4e185c0904375883a0dd21f0c7d7130a1f6a1eec44b089e0332004c8a50011089646f83cf07b9084e6478c91044a31c4109412380b6048a1efc8e1032601fc0c143dd91be1884013436b8f2e0daa1cacb5f02c62d82156c8e7069609ea154c2ad05522d7c5b08b5712562d2a17bc06904f10b46237807508d90b36171819f03360a8426d85af0fde1fac0da40b585ee02d20bac17505a1057e0ba82cc827f04fc0af432d82322c6a168c39505a105ae1ca8cf682d305a4196816b18350f6e0b48c1687b305a460a4171995205c21e0c08107810f5e30688dc877f00fc1df426d8cb209b21a1c6810685046e2ba83ff05bd0036006811a8487090c470425b8dee096a1eac0a501a905760bc815c87a7239c034824a878f0ee435243c3994e05c21e0c08301950efe14684cb0fad0ede329830e854b0a941664397991e051e1cb8ca3028d03ae58580eb16190d7e2a7835e876315fc2be80cc84db0bac321826c875f30c449a8c3280431a2c010427b91ce092c49f827a875b2d2c1138b5316d10e0e46e83bd07050cae0bb839506550d161a6834482af2dbc0ab8b4b16a50eae1468802875318141d243a786b60d1c06843a58eee0ef423743a3872a33d207ac5fb104203d21d0c6170b4d0e7e40289730ffd09ce3eb896d0fb9000e0018273019d0e76332826c83570ef40d5439b829e30ea1ccc8e7020a06321c2c77d0f06238c0fa829486ff07d403f82af06ed023e24c808e838f239c1a481c682f7239c0bd82d906fe01a20bdc8e7069a09ec13b80fd02f50dfe0bd81bc86fb29d40254327889e141c1e581a685970d3411641b18362341c16e8385064d0b0e0d8837d06fe30fc6298c3b05850ace0d88326854b0df4165414786fa051a0bcc179054905be196816e82bf0cb40af4169865a05a208fc32d056504760bc811e823305e408e400782f20cb408c800682b705e408c815a82cb05e408c8164825b04640bc832d025a312a081c11902f2040a0d4c11902f206a45bd413982f2046409c404b82f20464025416d801605b2101c1b10405039e0d880e682ef06c40bb42d186fe0b42166c37f059905c61be817082eb0df46568174872f0dfc670439586fe3392099c441088a0332055c8dd02660edc2a780aa87270344146865d10010e4641b81ca8687198c1a1426f91ba09bc055c96d01550e3e47283210186072a1c6cb5f02ce2d8209dc29f02750e2e4708193030d0e2654484a1150d0e1e525843f149904964718c5d029604921c2c0331a290e0e302825482a304640bc8139040a054411f8afa828b03bc117813d02890e062d4897b0b4d044e30b857f02250dee340868501990a4603f8193030d073e0e78290801705e4572837b00150dfe66c87af19b505e655480f71555046608c83bf02f10df66588783195d05166b8814486f7047c08e4249889a105c1244379847e2b9a037c07f066501ae037806b09150756473836503a90dde14f829686eb124402b848a862f126c1dc831712be11ba1b9c49d093e23ca1b8c499082212521b7c0d1078a025201bc4990822124200cc019006e00c20ffc41703fd0db646e8823099a06e205cc6a101721a7a1b5c41d03b107160e288de86c3077c15781428663066c19880d08683066c1a042c3989e31ac63e82c2867f066c068864f0d4d0cd619f86a6826323742a584c70262255c13741a191c2068419a435f8a960342074cb0b01d22c321adcb5f0b8a2d82092cc65020331e464740af833604040574113882e169a025c113009604921accc1318490d5e585855f16190d5620b80cc84eb321413a8c8686a72c2c2ac8b0c86a32cdc59f434f86960d121a3cb5f0b922d82014cc850052321a04ec5ad013a169a1a1c64504d90cb65e28655178d0b0e161829b0596329c166817106590cee2da833a86830344087864d067f255c35243018b6e0c0219ec0a711b90cee2dd88f2867331f4649433791ca077c1844335817e0602199c29f051d0cc632786a2865f208c0cc432d85a63394193832b99ea0ca66828d14864f080c0bb80ef045e04d409e8140864b16e40684323852624c4147431f967e2d4a0f8c1f111c90c7635089830d4508ce1e7823281471f5405187dc862f0ee424d8472862b126420984908627239c07c8311869a092a01ac8e30ca6223401a430986122392187c3bd10461a7a186c77d077a101c302846c8617239405f81ca861302fc19081ca860f138c20e88a70b4d0c1624c840108e10bce14682f2860701e403e80ca821320dc12e41078212041c151430189b616ba17fc8e706d20452150c19b0b860a8217ec8e706d201ea121c24312f209a217dc0ff01fa0a8a088c3b302210be6286850b01990bde307861d03c102d6032848f00be0a32030c6cb0d9e02d4030420f8a0e141406641a7876a0442028c20f00f20142071c0e3034d07de28281f6842b136c10a42f581a2066c32e86d485e71f743ed864f05e3132c06842eb8f561eb406642e78c8e09b2172c0bf11ba17dc053824685c710442dc82e18b6225d42d6425b8f56) (q (ReplayFast.packedGroup 6 0xc0c14f81f5051d12be33387970d9512b607d80f9048511d6411847488d71df41de846a8957052415e42ff80d20bfa1c7c013002a0b641c744a98efa208c32983bd03ad129e181828e89430d5c1f880d08927132440780f0807300e406643b78efa0eda1f4c88d07d109fe21d85fd013e17f413f43e990460fa2246c49312d21232070c77d077a075a067c0e1019d032e229856b0c2e0b92061c0c30195127e68e8176893b07dc06644958b5225f42d5404d81fe0132248c4c9101e1f62245c021061d122607d80f9048d0d8e1b188f0890f0f4424541178c2e045a1c7c321071e072c065c0bb01951216157829689072da40a9447d900a25d4400424b914e092a21ac3d9086908466148210828300fc265814088df0ee424d846e842331c410842f58d0615ac17a440d931e103223ccc3d0575056e5308a7502b60e240f5822702c90846605814f182630f415d821088eb194c34f41f3983a053c0f9447381f609e2238c68704c10f3620b848a84671e5c1194111879a044217ac7930c2e0b8c17a41b788a606da17ac19b05ea0f140cf4171991e05c2234c1f90625072647083c10391081e103817080c3237c30d879300c10efe1ed8c28801323043ca8008870f1ebc16283bf070d114645581e2870f0e1c0684315829210e422e41418ad60c542ce40ef81de0502158c4e3056110ce219845088cf23842b58615048d0eb61d6813e88cb0c444a481e288c3012c09b4435985210c661e843887bf08341ef41e38402078a093c34d00b6049a1efc36504f10dae1e7862106d50e16605816e8563229c33383ee84db31fc649416f830a053c2074165966e05940f5843102dd08a6157822882d31ddc1c2403b91c203e41ef4039807200ec136412b825605a208fc2b1023d04d6095811e81df03bc09a42bb886a0aea223c43518d510e621a8c688233046421c4153970a054a21bcb17086d0bde17b88e6853b1bbc14e407b80f6239a0fdc1fb11cd0d3e079834e879314341e443f387e623921dfc043077d0e8622388e084931bec12441ff87f607fa01ac03511c50c9e342832683ef15f43d684e103ed081e103812484971384125434b84020a7c191424b883a0e820d4c34b049505be0d4816e88b70644146845b01a10e061c0848b09c2013e02780cc88bf0d2413d445d857a31f41528c93078633f46768033045d081610281d288b7197c328826a88b3229c20e862109c60e02080c10102e1111e21d8617088d115e171830101a10dce1b9816685e30bc40784451808e01040228392888305ac682405980b211b21cdc39b0881113e612840e842330740a78210855b0ab4473442f91ce0d94217444d9706054a223c56b0bf209a21ffcb15086d09261ff8248881f30ec2204289881e0a22221c0fd01fe032a124c56f0491043e3be810e8833136c40784cb0b6e034a1d1c20516810ca610281e885671044221416398761104632400582c600141d34211984a08420a2c3a31a8e051209fcb7f027d056e5308a750712056a0a2cd051a2a05dc0a2422f85a60e8c19482b2821f066c087421387721a82103cc6718f2084c1178c8e8237106408d41f383e6081a205c56d0ade03320cec8e70402102a0c7c44708990636106818c831306740c7818884ff023c13f443392ea10ca226c4330895016602c8470853b192414e4035880e00d2219c041008a10ca225c03706dd09d6020836e800732146438275000600a2223c03f008610ca222c651073d110e0228043011e12544ad803682c72d7c0b18b6088670a3440282090cba136c068442f841a045218ec4db04110c4647382010621043e18e83b9021d10b621980d08767111c1d9846c870f02dc40041ff8ade07fa117c14b18b504f6117813c86c308341b042dd861a2372161c42f05b906c621781b08423084421782c282a310b41c38150856710bc15942078422081a15dc21105750526108814882b70e1c216815a82cb0e1c216816482070e1c08141a9870e10b40d44139870e04e2025c38700950816216820482db10b40b6400b885a002c5998b4881df10bc077413d885e04f2220c211189d10e62168b2e886f10b459544358422314a01ac77d006910ce32e82f512b61b4213bc8e704ee24a412543258876023c23b43158b6e0c92096c43b0f2e0c541b74007885a08441c38007040e0ebc0964145885e039c0a2443182b22d2a030c06500c10ebe1d78c1c885f35644548d5a82af2d640ab416788e2255423a416382ce058c06742ad81f20ab2216cb2101f62c8a215c8e70692080412540fb81f6160c470426591ce08341b48264838f239c10081c684cb239c1328278869f0da41a7442983ea0bf2213c3a31a091096346868f01990e7e40687dc83d707ac0b740a981520e7a211c82504b910863bb878305290df61c3837c83f70da40fd441587b230a2206c8e30efa101c076440b86920b140e3892904ed01ee1b481f900f50d3e162820d069d09964a280d4843f087c13244098ae615d40664405858a0ab2183c621060d0ff609f8b6916fd0cb62df80d2827f0cb409f416f865a05ba0a9c32d02a50ac619682b082570cb40954007865a001a096c32d02590fe621e87770ed90b7667e816b1a0a0b7415980331a2901863c9806087ef209405c83f5877a23721f9c1df064207b21a8cb6d02ae089c1a843c98792) (ReplayFast.packedGroup 6 0x208c1fa428189960f8212fc3db11cd040e57c88df14ea29841c481030501038e32e825f01c60dba165c05b05950e3e47281df071d11862fc846884ef0d2413b413191ba17dc098428f88aa0a3a105c283041510de11e82348303189c30b818086eb185c1ba43ff814e23721bcc43b012908e611c88e0850329d41408378857711e41d782ba82ff05740bf8ae6879310c41e483af875e30921bcc3a306f205e21f5c8dd104609520aec15d07fe10dc1f58136888f029406a436791520d9c4024329840a0ff409f815982b20ca2221cae5009510e657281e88837106c17542398bfa08e2212c78f090d103605283e6805b181401644058b8a034a194cb4b06510cb6407855b06590fd61de87770d410f965a9848287b7110c017406188a60182025c04b07fe10dc1f5846087b3238c329888d081a00d2095c16d02550f2661f8438878f30fc22342bb987e0aea1cecc3d088d0df61ed8c2a85430f64150415396d6054a09fcb6b027d07d62328b42823304645a141d382322d12005c119001505460a881d283d305440f4417982a22d020aec37d02b902ee1be81788097012c0ae405383ea014a049c0bb01250dfe0ef837e831b063447340f5911603d2017c40511cd0086017802085bf105c2bf82de81d31a0407441118d0a04420b4c6890e020e72095c2a902d204aa1a1c04b02f10b8e5a5822708ed0b4625488dc810f0834199810700a501c603880870b59050641283f503ad026e0a088de8127024c04d82d9012104966388124849b09344b5824681631eac14e80b106850a0e1de82d0802f15ac30b82e2800b07ac00b83f10009014e0f282a30606014c14143458efa0f1a19bc823066109ae327826b0e9e09c447143238c8e03320d8cced19e206c217cc1f906890a4614888e084cf1a2c1e4423f814a099a0bfc8df15f208fc25b416985621132059c7830645009e472817f05f2077c21283e5066e186c03f805f11ba13fc3ce816901661204013433785f20cda212c2f9066e237a17cc8e711ca0b5c16c83c0856f22a41ea42b5853e129a150c2b5056e0ebc6144225879e20d428582f90f26198c21286ca828320d4112413786fa04da064c41d0f2e125a00dc5f9080e22340a040158dba1b6c064801b0541003e007801508851376454811486b71ddc341835b068e084a263c1e503ce110a19fc687098d084e0cd8213067d0ee6327880d050901961e386df0772019226ac2a3028512de58183fe879b0f741e680cc8967113407c8b74815b20dc19e4099813202b4104406d811e01b223bcb5716d9113e60e814f089d075647381f903a909d64728069066d00f601e827483a3302c1ec81d088d3101c23b405f91ca017c47382d905ae0f0213ac03f04e9112e4548456873f023c18a427f83be09fa0e8cced183a053c61482b903a10bbe3d7883705de20121ccc28d08f90d161b2834484430884473421991ce09e427184b6835311a4473417d91ce0e6449f8218829b22a4272814d0225017e03f805e81472034225405f88aa06a40be88e7050e09ec10680a504f222a446e861703ee208c19384b305d603341bd818f0c8e0d8c35980a3073e017a259c3bd0bfa12cc18888e28897203c22544b9896e09e218cc3c509a90c562fc840084ab095446e42c991ca0c64164423791ca077c11b42c983be072a04ec617083a0272163c55f11b90a163ee896f0fb1074661e8314835b0ef40e841a98352239416382c90781018646f83cf00c106a60d6828502fa06a2200c40102cd098e41b8262891f23741078383904613341c1445f88be239a13fc2af02d1098646e85050971077619383bd0bfa0c140e8846f07f6077406641ad82fa06b4471842a84ab0ef412a41ad80fe05fc13088dd0bfa0ef4259877d01c206b4326820f04fd11d633388a310622012235c0cd06f6044219ec33d039501964c286a080bf0194247805f01a10a4e3ce879305250ed63cb811684430d94110408580fe0214186436d861a1814203896708d5069e1da8474805b23741de836c804300b401081a6852303e4148427384e623721fcc7930d060fe226bc825106e098a26ac6df033d134e0ef8228896b080425a44d183ea0dda0d3c507034d0ab647382c5055912de454836507dd10be47382cf085d0d8e25b86a686bb0d741b1415182a223720d4c1a911cd100e21d84030efa1264267c3bd0bfa11da263c19b033d060e1eb85f90305119608c8ae502390e1e47182710ea507f647181fd0e210b9e167838684ff09fc46e4141808e0502064c0c905cd03a63d580e8873b1eac1ce438f871e2392088c50d0221078e0f188e687bf1194473428787be239a10cc8e7043209e208dc6f30235007e3c18286802f007c00b80ce804b070c012819e898b030c11144c1910a222447944bf906e1b3225ec8e708860c42046c2a30665013e046804e89771a6c0cd869905a108b632a822c897323742608382896f255435140098c2e20c4004433b867615ac1704261904a098225ac0a504ed048e0c9834d01f2048a1cec64707390d463bb831684bf19a4333825e80bb017402d81aa85632cfc5ac8350843f20d4158421d843a087a098c8dd09fe04c2108cc1d07b608421e3c6df078d01ce03982e089671df401142e78b820a820f9cc0b03e503a633182e6819f2c2c58688dd047e237c07480ce8963)))) (q (q (ReplayFast.packedGroup 6 0x5e00788e3002e077c30b8067002e032447380cb046d019e00c88e7010e035a00bc8e30ad6003c45388e7018a1e5c03383b5002e027422a833f066504161da80b107b9035e14f820106660a5422a81288193239c30b856b059e042416440c788a6185c121408d812e0cda043c78f00cd01be11687da80cf114c08b405f818e035c209848c807b0f1424d80c8804f2d2c11383e4804b239c1008276801f2394033800f059e239a010c02700bd003e472800f00ce239c16280c505ae0b643d788dd004202bc10683c1007a0fa4471806f010e009409d403d94c202ec00588e5001e239c03382d9058a23740108a750886074c154843b0c2e0e2405782d70782083464d8d470f5e31c4605882307d2238c62e8d1d02960fd40ab811f03a212cc01e810a804b1a1c3ce80170119008603388e511ce0b1446e87af001e208c1f488e3004a239c46e806711ca0b1400780c503ee00841f4837f11c5009601286830f26041418c810b91ce07e4085834d03f502360cf8319023a043c086888d011a238a08ec19b021e106422388a90131043e14682810335019e46e800f00ce0fa40d488e2815f009c269406791ca003c15640578cba1b640974055981630740a78434801f239c10688e511ce003c16783650229003e00788dd00aa003c473836911ca0b140d7405587d201ec471400f981623746a388e716ea31c45a5822715ca047400582ab026a015c4718c5d0296019c68e810f00ae238c02a88e711ca07e416281ab08be003c30b856b11ca015c47188e7035622a41808067015e1e4c34180c5033d043e0128c9b03a229d4226804b03a60b8a012c823099a15ac30b80170f26002434180f5018a067c16686df0dba066c1798215110e0092033c8dd00aa239c472856b0c2e0d842fb824d0a0e1414229826900ae238c062836103f20e3c3b0826300020f3202bc8dd11ca0154473861707d20b1402b820d064e043c343868103e2050c412879d00cd043e46e88e711ca15ac30b83e9058a083400b802f05f604540f888a9104a0c040874067803209841e6400f801e131c0d884b104a2019a02bc3270c2e15ac2fb824d0ee209243418505019a015c32283350dbe1b6426e84568367304c22740f5917603d20d5c8e703f206ca0d1c1e105090156472842f00a905ce4468445051a0bc202ac43b1a3a298405d800b14ea05cc0e982a90712015464d8b75181604d40d1843b0c2e15ac2fc824711ca239c10682c511ba0c3411a88230a0a238c0f8819d03660d24454830103ba0ba43c184370841068e0d5830d07ea055c22682a1034506ae0198ced14c202ec0058a7502e6074c1548c0b026a10ec00c861706e223942b582e51a3a33f41c485f915ce05e40ab844d054208bc05d800b03a60aa4605813502ae11341508d4703be08440d582dd11c508be0d184070efa016460582a1006633b468e8cfd1a8e2394638801b005203440b08321042208bc0e841a39a8e238c62e81ab034508d605d817303a60c3462e88e300aa239464d800b16ea077c11a830d11c6239447384c7038d08d60a58d1d18160aa409a8d4718e20744226807b05c508be0d58c5a80ab239c46e844900aa07dc010421589b60cb20d5c07b0759068e1e481490345008622481ab0eee00841fd83230915033e1ab83f1019d010e21d8043073d07b6638829b03da31f20fecc7105820af463e814b18b60f220f6c39d075e0f1a05ec77d017a016201ec317003e00f20eacb610b8a2d7a0d8c13b00f213520d1cced18e2052c22e410985a20b9408488e282e72b940ae41618396108c0f687af0771033e1f680ce828f302c1c28185078d03d63ba80f4824b351c4718125028e05ac16181d5036105061e18d47045d042e00b856b0c2e112a084c4550695038e04b80d0818b10ec02a40bd868a191409940558032185c47282cf06ca083423982e504460bec1678286803310ec473801900aa0fa446e40558032031430b856b11ca0b9416288dd0ad61df402a84070bf2133c05e847b04290316473801911ca0d3c1f488dc817b1df41de8403064a0d04326814108e1006600c88e680bf0abc0ef81da803310ec05e83c508d2005c00c819b01a2193c30b83cb00be1ddc341833511b9017e02f868706c6208c46e405f802e034432e819b025e17e41ed805f002e15ac3d582eb07f607fc20b872d03fa0b8438985bb02c20e1c46e877b018a133a02fc05f086502f61e28469002e0a3400c819b01a21974135864f0c2e238c4ad85f911ca0f6c2b581f906920b1423080bd0daa11c417481410f0608d202fc3b9104a042200cc61711c611a41e583c5002e0a344ad85f911ca0f6c2b581f907a20c0410a84cb08320b1c454841f082e06cc17583e1022a111c16b82d9062a07e402f8173021a042c0d182a30032038c23e4315848e237441184910c8e083a131c29f0606077c24240738ad601ca072c3bd066d02f64ad83cb106220ac35f846509ae098c05e864104c20fdc07280cd0f02105c19d40738b7201cc18a446991c601ea1edc3ff07b5112e17983b90896111a059c7770165119635f84d706c5118623088e4873f01141cf446188760b941f943f595ca05e2116c285014a08b21d1c3a307590f2660983c887d70e240bc43c986fa0f2204fc09f04150f6e46e84cd07d5015e10688e680ab015c02a846086df) (q (ReplayFast.packedGroup 6 0x5740e980d7026a0ae40a48a75000e024c0ab844d00aa023405080a70c0a33b41d6802518ca025c0af8d1d01c6043c1e180d319361e5c453841d0cce1ddc341843d07f205a4382806d0702013c3d7818105160e42071c8e501c2238c100822081a731c40a581008153034c0548007087a0c3446e40d38152001c47280d3061a2372069c43f09a502ce04b83c2815302a401680068153239447181c70152080446f832103be001c069838f01d602fc18484230f5e0b5c0e483c1008602cc18b828d050a191c07140eb91be239405480d311c6071c100832103be001c47085f900860f6c21181cb0f5e036a071c8dd091e0fec0d640db84fe0da418b844705e5034e21f843b034102a6003802d000e0e8447288e311be02fc13f82af07e602a2029c2af11be077c0298308805b00b446e40cf8f5e0bac13c88a9022502a61c7832103be08041d080bf0616108c0b087af05ae014c1e0843d06a2060c0c0830501a20bcc14684cb088e1f64454864708ae163c1d9840a81470fec0e640a18706237204cc4c101d9025e0a5826c811b052c15f4089867205c40a34077901e0c72038c49900e1014e16b82d9078206a2003c8e5000e0b3c143400791ba03840198cfd11ba001c68e88e5181602ec59b817f02322b940ae82b1023e2cfc4718c5d069a071c18881e319da1ebc454805315f604dc03b8c1d029e0ae40a480891936025c21d800711c60c443d781e3115223742fe806d0f021dec046409798e207ec0a58b4b02362d4c02a848302a60e34067408d8f2e199c46e85fd10460ef404f8375022e04f41cc82090d7e0232044c8dd0bfa208c1de877708920e94341828300ca084c044828d0992025c04c80d280ef001c471831103c622a43d788dd11ca10ec2fe827f00db237441183bd050611bc0eb828d0c9e038c104405383c622a446e85fd10460ef427f81b904de130c0b688350a660fbc331846b03f6044a003c8dd000e0384471402b87860afc0ba82d30219001e6058a6101762cdc0bf811915ca0574158811f16ee113415088e11a3a239446e8007183a05dc0a780e1082a02fc23c8c5d0862071c1ef831103c633b467e87af05ae0b644548a7500660f040e483890142048406d8053004a189c632802b11ba208c1de87770d0610f43c9820b031e028c04b89890ffd00ae64d81790466059467e814f086207cc10b80f5029601da003c07b11ca0c4416c88e105ae0f040ef822911ca0c4416c88e105ae0f0446e800707ae061c0b5400791ba208c5bb8a61071223945a58189166e2b940ae8b3f16a6302c09f8c1301760464158844d06fa02a418882d911c20b5c1e081e311521ebc0e38ced03be0f7c68e806d14ea237c57d8321017e04e40c3800504ba06040ca8185073610f460580bb166e05fc08c8ae502ba0ac408f844d05420aec0f183df04020d3446e882302960abc24282bf05320d74075802b000e067420e842503dd001e63881ed02be043c103835b000d051e0af810e8153051c1ad81ea80db1ddc46e843d050611bc1468823077a02a403640638eee1a0c031418995ca2cdc53a81e882cb2bec002cb3715ca2d2c0f488dd000a0592036c8dd00da13240dc413d9012202c09e80a282cf298453a84388273062447040a194c20e2409c409f8876185c159407180e2059a031c8dd0bfa0ef4236809f0416083c26d80a100c6125204fc8dd077a027a0d4c1df03b504e659b8ae502ba2cfc46e8053027206a20bccc710212046c0bc83fc83530ff41c68b3706520ff4067c347019d04764718c5d029604720a9cb37040a054a0cec259049e03520bfc11901ad001e5308a75000d05e60a588e303aa0e54001417782d62372087ccfd021d0566024828882a7120c0ac815281c3194c41180e0824b326c09240078712001a0b6c8dd02d7237c2718835079e18840e24151817605fa085cc5b00a901de1e18427057e0e5c1528cf105b6340468b810a802f237400b88e111ca01dc15683e880ef005c47088e502d605b416b82d900ee05420b6c8e303f2005c18988e082d7005c07c88e082a3005c1c54145848a08c20a0cae502b904f6308862511e5043e2138033021d04261df8c1303fa3094152840f05a607b4084413b829e0e72086c0c9072e0432027c6cb009e0fba097c2a3052d043e169810e821b1104086410b8192042a025cae50095047615e8431054a0ce416983c30289046e15e8339054a0502087c0c9021b3454085c10b01dd042606483c3021203ba085c1770169042619580b4820f30740a782b8820b05ac16a40f598fe3252073cc7d0581002e00582aa81af002c15440cb82da0aa2064cd47040503166a380e6816b351c09e40b1898a2392049c04b07d501be16588e280bf132410a405d81fa024a029c15102ba05e201ec617087600f200bc01711c9009660581b2802f009400b82c511cd005e00b83e911b9005e473802505ae0b64471820104c6238c00b819d00a62374012800f018a239c3338823099a238c14f87af05ae0b6410080b1056a03d411d805f00ba01ba02fc797101e017c05a4053804a005c47388e305b2041c02940c5818a239a058c453051d021e3cb81b4804b003c012811b0162123a012c8e3002e009447388e3053e23742668823002e12d410083e70caa0b2a033c7970da5005e007801711ce15ac062824b0209) (ReplayFast.packedGroup 6 0x52c62e8c9b18e204640038afb0096059c59f82b109662d4c150813f0292304c1e482bd06720f0c0ba8125000a0e1200ec00711c203e4473401b803600740b4800711ce03cc4538023889223744118062803b001c07d88e701e60c1c472801d11c6038446e401d9a3a001c47380f3006a229c6058a6101762bec0a08b3702320ac42598027183a10540bf802316ea04d4150814f08f22d2c59f8b53003603ec53a809f071200f404e8439033604fc22d802518ba04ec6328097000e03ec47380f3114e006c04e803d003a0e240198cfd00462dd464d8a61000a07cc10b802a806b237c18d88e7059e001c17d80ff003602c40f8833d0002237441285fd04aa130c09986170911009e473800701e6006c21d88a7076a1b0446e88230bfa0ef400380fb0876185c01e8071013a0cc2011c00701f2239a00dc00711c203e4473400b9046191c0d2400791ce002c00380530262008c132801a8047237c01380070016006c029800f0856008a013c01b058a239200dc00700360f64188800700360f64100800b09961ebc47282cf101e0f841ea88a900ed006e00380530016083400d820d000e014c00788df0016132c3d788e5059e203c26c83e1056e082200dc56b001e237c0c68279115216dc0dd400b91ca00bc005800700a6239400d83d90402065c01a80390cce17e41198797004e237c1ed801900ce06d402786870f5e0e4201cc43b00a500d602980070036239421d800b00860f641008369031a09fc1ea87af062e036c146898504e5006e0298007001e00b446f400b800e014c02c800b0036087c46f80190769006e01a88e5059e0be2005c039000e014c00788df00c2016430a8073006a080468e809b029e30746058b4b0176001c113800b00a6003c0a881d305c6047c15c88df02222be400d85e109fe2dd4573844d026e105423c800f11be20d4271803319fa053c60e8ced1816033c17a839319360d4c1d1810880c300d447282cf05f1016621d8052806b001c47280530bf2238c1ec8035080e1df44468653001e086c07688df0c2a138c41a80590876014a02cc05900e6034414682e70cba12e201cc053000e2394035843b040201b4030800700a6239400d806b00da003c46f80dd055e09fc100843b03be17e4021846f01a202043b4876504ce07fc01c4081851a003c46f84e3015e0a5423383ff0a1a05840678837075620044548669043a0352030c8a703be15ac2fc861708b2237c1ed8019064204a40b0842100c101b611b83ff014101ae47281df000e014c2fc801b11c60f6401a84070efa2234329800f04361d9407680af11be10ec23384e3048201641ff808b01a20a340b080b7106e0b9c25c406188de115a029c05311ba23944708007005a028446f80c1010a020c04088e300d205f2029c8e5005e239446e8007005a014c21e83a90eee1814030841d0f1e0ef4051801b01420ffc46f88e1114e05a41c0818108fe1da40418081051601ac25780690159014e47288dd00da001c68e8ae514c200b46768b77181602ec0ae81d301ae04d4171844d0542238464d8a7506da024c62e83ad02920f2404682a50402326c1108053021e009463280b280c3239446e806d0036001c68e802d15f633b45bb80bb15ca05740e982e3089a31c40fc814b04420fa40198c5d01121ddc6058a61017605740e980d7026a0b8c22682a107d231740a482bd10462d2c1de860514ea10f40498283075a304c1e4806118f21da463280b9010e05ba044cb77181602ec572815d03a6035c09a82a1029223940fc822119fa052c4708c9b0236014c02a40878942056a036c0e111c501ae041808104e9013e33385f900861e5c0138087033e20dc34380bd02c20342013c6d90336023c200401b91ca00bc00d4023800e238c3be84070ad6229c03680de8037006c05482330036001c1ec804f0bf2199c01180890d0a1a0420481e306221ebc05384cb101e009c23a83e106ce221c445859b105601aa053c01b000e0f6418887af0152013c46f8089131a1a1c01180190bf20f6c02180a7017b0104096843b062e183c30e87810d261dec34881a2814f199c06880a700ae058439784be814f0a3406882ef02c1022600388df009e02a400d80230032199c2fc83d9062211443d780430112132c40783e108ea2014443888b0b3620ac03540898cce066c033406b88760dca030cced0111009e45380df083601da011c3df07b1006e00d802f11c9006e05d8007009e003c0a881d301ae02a41068c71029e30746058ced11ca088467e80331a3a006c4718c5d004e018408f86830572326c0a4811d082a040c0114061803602a40278007041a23941108d1d006633f4676800f11be20d430d83cf18ba238c05d815103a6035c638814f183a302c0818157023e0ae40a48023082a047464d877700c21e4c0db806b0449009e17e82e2804710a4013401b800e013c00788df041a20d406e85f9080e1df4053868106f604cc011824100b21a5400d8043011e034c0b940a7809e02a400385f9080e003c46f80dd017a1df441a801b014d034e02b80b70f5e0862053c5f90876010c21684bb0425013e02788e1055a2392036c27b0e721cc411f404f96ee238400388dd005a028407088df11c6080402780c10102020c472836905ed013e05488dd01c2238c62e8c1d029e302c53080bb15ca))) (q (ReplayFast.packedGroup 5 0x3647181a703ee0122000c8dd09520002004c8dd03ee194c411825b0ee21a0c0f381a703320cd406680250db2036406883d309921032000c02d11ce238c14f834d00b608c400688e300f6239c1a6805b005a0a7c11880270caa1a0c1488017087a237407d82fb01fa002419387930016185c3ad88bb002222a411e84d106060cd400080150b5a07dc1aa401191c6239c148829f0c2e0c9c1a6805b046209c4013865502f606ac08a80110f5e098c41180e903ee015c2488319019a03440e082de801b0c440f182d705b2091411e8303001a04ba016c20d11cd008e02882fe80330a7c4738079009a06f41298296801f053c60e8c0b18e2105400780190296042a00fc8e3069a07e4118401791ca001403f8017007e01041e2820d004608ac00f868700c9008e0168023017e00d446f4023802e0f14020803f000a00b404a80bf0046237a016c00500fe00ec1f183788047118c21d803b07fe02aa00bc01711c6038446e4017800a005c03f802d11be02fc1f18291087608040918037056600f432a82ed11ba00e441180d10046124201ec687000a0a7c100806f076e237201bc005002e048c07b820100fe00b446f80bf07c60a4421d83770f3a00dc46e8823007a1ebc162828d01e21f6432a8026807b03e4188402d91ba001403f8035005900e602280470d0e039201ac6270c36062a016c02d01c2238a016c005002e03e40c9807f0402048c14f812701ee0a4c1e781d9005a00141bf8835079e01fc100829f052619740da402d88220a341af80d109b21012015c0170009009e471829f00dd006e1e483590672058c1e18c79072e05d422081050036007405a80ee802f005c0b588dc802f005c47340258762056406640238f5e0c4a010cd150189007668a849e80373474064401988f2039a007c4790579002e06388e0800f04ac083400591ca003c1b5800f000a237c0058007003210ec1da4007800e001400588e70bf2237c1ed82fb0445003e002800b001e00b446f400b800e238407c88e6800b239c00380f911c2001400d88bb1182002a00dc00511ce001c07c88e101f6031c46e400b800a237400580050d06001c47380f911c203cc46e802306de006c44a805f0385006e00284490d061ddc1de85fd1046082a002c00501c22372002c01b11c6052c638800518ba02ec59b8119071229d402582b1000e239c25980550672053c60e8c0b02fe047c15c8149057a326c1e18175167e01ec5a58b5301f22dd40b3813f004a34740924005803a10ec47188e5000e03ec0108617000a08e446e40059a3a238c00d807b1696239c53080bb166e05fc605801d00422dd409a838914ea) (q (ReplayFast.packedGroup 4 0x31c41d3800b08ee05042268007001d006e0d880e111c5003e18f800f07fa006a006c00500020834004814303ce079412f882305f6005406c82a300d2030c1e98019022a0294471865307ce03dc0a68090801308340108015003e045416c802300120a8c06c849c80130834015801f022a0b14411803319da0b5c00282d906061ebc53a879d085e33f400083611936005c5ba8015039e12c415388e318b6124c329800903ae00a40aa800d18e2199c12b8191009a015c03480c301a200c420983d1091a06d425184a500ea20c44158098801b053c60e8c0b166e0d0c08c80cb026a0ae425582a505a6110c158844d00aa0ce41e18427003a0032011c20d003e045416b800505b20c0c00086810c8e008c00f81e702f603844714023839e0a9c187401f847a038400288e3053e016c00f4021802a0c9c46e4019802608041a680fd07a500360068020802b0a440024011800a0834011400d816a03ba005c02b166e07d2004c8230776075a000c02d11ce0a4446e8001001200043b288e7002e237401780fb0015002619380110eb21a0c473843d11ba079c0f2827d05160bec006817b097a0d3402d80690012051402640118022238c0fb804880231d944738017087a237414f834d00b600640fb86170016012425681bf04620f4c11e807d09a1) (ReplayFast.packedGroup 2 0x8e711ca23740b588dd000a0004106800900360014000820d0012050c0f3802b03ca097c3438021002a00440fb800d019a191c197882305d612440198b4b05f60d8460e842f19fa302c0a78c9b002e2dd459b8013003201741e988e318b6000c052829d088a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x404a00000a00000800000a000000004000000088010000020100040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x404a00000a00000800000a000000004000000088010000020100040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x404a00000a00000800000a000000004000000088010000020100040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 44, 53, 76, 87, 91, 122, 157, 159, 183, 205, 207, 229, 231, 234, 242] 0x404a00000a00000800000a000000004000000088010000020100040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j15.mp hpred)
