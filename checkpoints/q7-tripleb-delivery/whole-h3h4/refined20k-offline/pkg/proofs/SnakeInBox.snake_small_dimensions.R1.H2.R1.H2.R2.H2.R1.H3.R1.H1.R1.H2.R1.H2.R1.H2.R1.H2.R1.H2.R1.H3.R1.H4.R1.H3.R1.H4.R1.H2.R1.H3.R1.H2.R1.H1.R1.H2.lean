import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1c2344678cd)) (.fork (leaf 0x1d21a432849) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1a224447889) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xc214427811) (leaf 0xc7d8830e)) (leaf 0x1f62fc5e8bb)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xee19c2b837) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1622bc568ab)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1448d8))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xe2dbe24e)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ea3646a895)) (.fork (leaf 0x1021c437869) (leaf 0x10760740c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xde19c27847)) (.fork (leaf 0x1da2f4588ad) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x2023c4768b1)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xd5da4346)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1be36c6789f)) (.fork (leaf 0x19226444809) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xa212423809) (leaf 0xb7d68236)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x2023f478881)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xea1b432845) (leaf 0xee5d5254)) (leaf 0x19a32c6288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 6 6 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 14 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 10 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 2 2 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 17 6 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ae354698c3)) (.fork (leaf 0xfa1b43582d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xea1941a825)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16a2744a893) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x122814)) (leaf 0x1f62ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1c23746a89d)) (.fork (leaf 0x2022043e841) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f63cc6d8d3)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x112a23)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14685c))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xe75c738c)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf21d439865) (leaf 0x10d613266))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1de2fc5788f) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f63cc71873)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xdcdb224a)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1de3a4738e3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13b846))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xc0d7a2f2)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x640a813024043084)) (.fork (leaf 0x14e29451883) (leaf 0x14b866))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xf5de4258)) (leaf 0x3b06e0d019a3286208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 15 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(prev h 4 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 19 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1e2344668c9)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1722a453889) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x12e25449883) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xcbd9031e)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1c23746d8d5)) (.fork (leaf 0x104a07) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1be35c678c7)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x17a2844e81d) (leaf 0x1458da))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x128820)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1be3646b897)) (.fork (leaf 0x1e61cc29833) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xde1ac33863)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f63d479873)) (.fork (leaf 0x1722644b889) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xd9dac248)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1121df)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13a844))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xbcd722e2)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x5b036)) (.fork (leaf 0x1822844e899) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xf1ddc256)) (leaf 0x1da3346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(bitC h 46 1 2 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(prev h 3 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 18 6 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1e635469853)) (.fork (leaf 0xfe1bc35867) (leaf 0x1318b2))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x720dc1a833)) (.fork (leaf 0x1762bc5588b) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x13e2644b893) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x123816)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x18622c41803) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x11a804)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x14227c4781f) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xeadce252)) (leaf 0x1b633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1c23646a859)) (.fork (leaf 0xf21dc33857) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x14227c4e89b)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1b62744d88b) (leaf 0x144e82502))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xdfdb824c)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ce38c63867)) (.fork (leaf 0x15e27c4788b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xc4581300)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1322240c809)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x12e82c)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 16 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(inc h 13 5 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1c2344678c9)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x16228448889) (leaf 0x13e84c))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xc9d8c240)) (leaf 0x1f62f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1f636c6585b)) (.fork (leaf 0x1021e434859) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ea3cc5a8b3)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x13a26c4681d) (leaf 0x14968b288))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xe3dc024e)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1e61dc39863) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xee1cc2b853)) (.fork (leaf 0x1da2f45682d) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x10d197) (leaf 0x141852))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xd7da8248)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x13623c45883) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xb212422809) (leaf 0xb9d6c236)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x85)) (.fork (leaf 0x1c22844f89d) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12b8a6)) (leaf 0x1a23346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 14 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 2 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xda1942682d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xda1ac1682b)) (.fork (leaf 0x1762b4558a3) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1181ed)) (.fork (leaf 0x1aa2744c895) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xd1d9c244)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ba3546685d)) (.fork (leaf 0x20220438841) (leaf 0x1378be))) (.fork (.fork (leaf 0x105145) (leaf 0xb1d5c2b6)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1be2844f897) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe619431843) (leaf 0x1298a2)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21d432835) (leaf 0x10e615266))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ba3544e895)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1e634c59873)) (.fork (leaf 0x1b627c4e89b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x12681c)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1de3a4738c7)) (.fork (leaf 0x19e2444788b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xc2d7e23c)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x12620c09803)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xf7de825a)) (leaf 0x1de33c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(inc h 9 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 20 4 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e234466891)) (.fork (leaf 0xfa1b435865) (leaf 0x130830))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x14227c1081f)) (.fork (leaf 0x1d22a452889) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1d239c54869)) (.fork (leaf 0x1a626c49883) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0xcdd94242)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1368bc))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1be36c678cb)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xe65c5388)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ae34c4b857)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x2023fc4087f)) (.fork (leaf 0x1de2fc588af) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1b22644a889) (leaf 0x142854))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xdbdb024a)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x202384688a1)) (.fork (leaf 0x19a2b44688b) (leaf 0x125643484))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x11d88a)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x79072)) (.fork (leaf 0x1c22844e891) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0xf3de0258)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(inc h 8 4 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 15 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(inc h 19 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e635c69893)) (.fork (leaf 0xfe1bc3582f) (leaf 0x106605262))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1722dc1c837)) (.fork (leaf 0x17a2c4568a5) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1de39c5786f)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xd4da2342)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x13224444809) (leaf 0x11de34270))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xb5d64234)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13e25c4781f) (leaf 0x148860))) (.fork (.fork (leaf 0xea19431845) (leaf 0xecdd2254)) (leaf 0x1b633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1f23646a859)) (.fork (leaf 0xee1cc33837) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x17a2d4568a5)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1b627c4d893) (leaf 0x145e84506))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xe0dba24c)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ee39c63867)) (.fork (leaf 0x19e2bc4780f) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc658523e)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x13a2340e80d)) (.fork (leaf 0x15e2a4538a3) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xfb5ef3dc)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 10 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 17 3 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 13 7 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(prev h 21 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1a233c66891)) (.fork (leaf 0xde1b43582b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x16224446889) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x120810)) (leaf 0x17a2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1f636c6985b)) (.fork (leaf 0x106a0b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x17e2ec578ab)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1422744d895) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xe35bf24e)) (leaf 0x1aa33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1e61d439853) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1a233c2884f)) (.fork (leaf 0x1da2b45282d) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x2023c4748b1)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x124818)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x11e23445883) (leaf 0x1398c2))) (.fork (.fork (leaf 0xd212423809) (leaf 0xb8d6a236)) (leaf 0x16a2944a835))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x2023c460881)) (.fork (leaf 0x14227c4e891) (leaf 0x149862))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xeedd63aa)) (leaf 0x1ba3346588d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 14 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 2 4 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 17 7 (by decide))⟩,(up h 102 [101, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ae35469893)) (.fork (leaf 0xe21b43282d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0xee19c1b827)) (.fork (leaf 0x1762bc568ab) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x1aa2d44a893) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xd0d9a244)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x2022043c861) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xca13424845) (leaf 0xb0d5a2b2)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xd619431823) (leaf 0xe7dc838e)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xea1cc32835) (leaf 0x10de14266))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1de33c5788f)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f63cc59873)) (.fork (leaf 0x13e2744d88b) (leaf 0x14267d284))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xdd5b324a)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1d239c718a7)) (.fork (leaf 0x19a2b44680d) (leaf 0x128649276))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x11e80c)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1c629451883) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x12d8aa)) (leaf 0x1be3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 9 3 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 15 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1c234466891)) (.fork (leaf 0xe21b435865) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1622a452889) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1f23a473869)) (.fork (leaf 0x13625c49883) (leaf 0x13466127c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x121892)) (leaf 0x1f62fc5d8ab)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1021f43683d) (leaf 0x115623444))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ee39c6b8c7)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17a2744681d) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xe5dc4250)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b235c63897)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x2023e440879)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1422644a889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x12589a)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x2023846f8a1)) (.fork (leaf 0x15a2744688b) (leaf 0x124e42274))) (.fork (.fork (leaf 0xda17426845) (leaf 0xbdd742e6)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x6a054)) (.fork (leaf 0x1422744c821) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x12c828)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 15 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 3 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1b635c69893)) (.fork (leaf 0xde1ac3382f) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xee1cc1b833)) (.fork (leaf 0x1da2b4558a5) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1de39c678af)) (.fork (leaf 0x1ae2644b893) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xd45a1246)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x18624c41803) (leaf 0x138840))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xb4d62234)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x10ea1b)) (.fork (leaf 0x17e2844f81f) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x12a824)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1b235464859)) (.fork (leaf 0xfe1dc39857) (leaf 0x110619430))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x17e2ec4f89b)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1762744d81b) (leaf 0x145683504))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xe05b924c)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x19e2bc4788b) (leaf 0x12c651278))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x11f80e)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x19222424809)) (.fork (leaf 0x10e1a5) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xfadee25c)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 10 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 13 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 21 3 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1c234467851)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x4207c0e81b)) (.fork (leaf 0x15229c52889) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1a22c448889) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xcad8e240)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1f636c4d85b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x114621440))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f63cc5d8b3)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f23dc738b7)) (.fork (leaf 0x17a2844e895) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xe45c124e)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e61cc31853) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0xda1ac32863)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x13225c4a889) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xd8daa248)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1be33c4f85f)) (.fork (leaf 0x19626c45883) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xd214424809) (leaf 0xbbd702de)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x87)) (.fork (leaf 0x1822844f891) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xf0dda256)) (leaf 0x1da3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 14 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 11 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 18 4 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1e6354698c3)) (.fork (leaf 0xe21bc3584f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1622b41882d)) (.fork (leaf 0x1762b45582b) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e23bc738af)) (.fork (leaf 0x1aa2d44e895) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xd259d338)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ba3344e85d)) (.fork (leaf 0x12622c41803) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xae12423843) (leaf 0xb2d5e2ba)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1fe3ec798db)) (.fork (leaf 0x17e2844f88f) (leaf 0x14785e))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xe9dcc252)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1ea1d432835) (leaf 0x134838))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x17e2dc4f897)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1b62744d893) (leaf 0x1438d6))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xdf5b724c)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1de39c71867)) (.fork (leaf 0x19e27c4888f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xc357f2fc)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x18620c21803)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xf8dea25a)) (leaf 0x19e31c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(prev h 9 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 16 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 13 4 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 30] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 20 6 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1a233448851)) (.fork (leaf 0xda1ac3282d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xda19416825)) (.fork (leaf 0x1d22c454889) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1111e9)) (.fork (leaf 0x16a2644a893) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xced96242)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ba36c6685d)) (.fork (leaf 0x2022043f841) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ea3cc6a8d3)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xe6dc638a)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ee37c6b857)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ba3344e88d)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1b22844c889) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xdc5b124a)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1e639c718c3)) (.fork (leaf 0x19a2744888d) (leaf 0x126645274))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xbfd782ee)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x610a212422843084)) (.fork (leaf 0x1822844e821) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xf4de2258)) (leaf 0x370680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 8 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 15 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 12 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(prev h 4 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 19 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e636c69893)) (.fork (leaf 0x1de1bc3584f) (leaf 0x106e0640a))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xda19426845)) (.fork (leaf 0x1622b45282d) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x2023c4768e9)) (.fork (leaf 0x16e27c4b893) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xd55a3344)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1be36c6b89f)) (.fork (leaf 0x19224444809) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x101147) (leaf 0xb6d66234)) (leaf 0x17a2d459835))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x2023fc78881)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xda1a432825) (leaf 0xeddd4254)) (leaf 0x1ba334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1be3746d85b)) (.fork (leaf 0xfe1dc33837) (leaf 0x11161b434))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1de39c578a7)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x146685508))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x12789e)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x14224447889) (leaf 0x13d84a))) (.fork (.fork (leaf 0xe214427849) (leaf 0xc758723e)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xfbdf03de)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 10 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(inc h 1 7 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 17 5 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(prev h 21 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e2344678cd)) (.fork (leaf 0x1d21a432829) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x13a2540e815)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x14224446889) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xc8589310)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13583a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x17a2ec568ab)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x148689288))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xe2dbe37a)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ea35462895)) (.fork (leaf 0x1021c434831) (leaf 0x1328b4))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xee19c2b847)) (.fork (leaf 0x17a2c45682d) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x2023c4748d1)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xd65a5348)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1922a444809) (leaf 0x139842))) (.fork (.fork (leaf 0xb212423809) (leaf 0xb8569236)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023e478881)) (.fork (leaf 0x14227c4e899) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xda19422825) (leaf 0xee5d53a8)) (leaf 0x1da374668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 6 7 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 14 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 2 3 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(prev h 17 6 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xda1ac2682d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x7e0dc17827)) (.fork (leaf 0x15e2b4558a3) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1da3345686d)) (.fork (leaf 0x1aa2744a893) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x122894)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1c23746689d)) (.fork (leaf 0x2022043c871) (leaf 0x11862926c))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x1ee3cc738e3)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x2023e47a8b9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1468dc))) (.fork (.fork (leaf 0xd619431843) (leaf 0xe7dc8250)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf21d439835) (leaf 0x10d613424))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17e2bc4782f) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f63cc69873)) (.fork (leaf 0x13e2744d893) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xdcdb2362)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1d239c718c7)) (.fork (leaf 0x19a2744680d) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xc157b2f4)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16629451883) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x12d82a)) (leaf 0x1de37c688cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 15 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 4 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1a233464851)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1d22a453889) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1f23a4738a9)) (.fork (leaf 0x16625449883) (leaf 0x133e604be))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x121812)) (leaf 0x17e2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1021f43a85d) (leaf 0x11562326a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1de39c678c7)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x17a2744a81d) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1288a0)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1be3646b857)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x2023c440871)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1b22644b889) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x12581a)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x2023846f8d9)) (.fork (leaf 0x19a2444688b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xbd5732e4)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x6704e)) (.fork (leaf 0x1c22844e899) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xf25dd256)) (leaf 0x19a3144684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 15 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(prev h 3 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 18 7 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xde1ac3384f) (leaf 0x105603262))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xea1cc1a833)) (.fork (leaf 0x1762bc5582b) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1fe3bc738af)) (.fork (leaf 0x16e2644b893) (leaf 0x140850))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x123896)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1c237c6d89f)) (.fork (leaf 0x14624c41803) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xb4561234)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1be2fc5089f) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xeb5cf252)) (leaf 0x19e3346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1f23646a8c9)) (.fork (leaf 0xf21dc2b837) (leaf 0x110619268))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1622bc568a9) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x145683286))) (.fork (.fork (leaf 0x10615d) (leaf 0xdfdb836e)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ce38c53867)) (.fork (leaf 0x19e27c4788b) (leaf 0x12be50278))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xc4d82302)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x15222414809)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x12e8ac)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 16 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(prev h 13 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1c234467891)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xee15c1b817)) (.fork (leaf 0x1ce2bc53827) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1a228448889) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xca58d240)) (leaf 0x17a2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1021e434839) (leaf 0x11462126a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x17e2ec5b8b3)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x17a2744d81d) (leaf 0x14968b514))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xe3dc037e)) (leaf 0x1ce33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1e61dc39833) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x20238440861)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x111197) (leaf 0x1418d2))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xd85a9248)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1fe37c6789f)) (.fork (leaf 0x19623c45883) (leaf 0x12263d272))) (.fork (.fork (leaf 0xd212422809) (leaf 0xba56d236)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x7)) (.fork (leaf 0x14227c4e821) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xf05d9256)) (leaf 0x1ba3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 14 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 2 7 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 18 3 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1b635469893)) (.fork (leaf 0xe21bc35867) (leaf 0x103e00260))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xde1ac1782b)) (.fork (leaf 0x1762b45588b) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1aa2d44c895) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xd1d9c336)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1fa3746689d)) (.fork (leaf 0x20220430841) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xb255d2b8)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x14227c4b81f) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xe619431823) (leaf 0xe95cb252)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b235c6a859)) (.fork (leaf 0xfa1d432835) (leaf 0x10e615428))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ea3545a895)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1762744d893) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xdedb624c)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x15e27c4888f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xc357f23c)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x14620c11803)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xf85e925a)) (leaf 0x19e32c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(prev h 9 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 16 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 13 3 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 20 5 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e234466851)) (.fork (leaf 0xda1ac3284d) (leaf 0x1308b0))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x7a0d416825)) (.fork (leaf 0x1722c454889) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xce595242)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ba36c6689d)) (.fork (leaf 0x2022043f879) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ba36c6a8d3)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xe6dc6250)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1be35c63857)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10c611266))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17e2c45782f) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f63dc79873)) (.fork (leaf 0x1722844c889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xdbdb035e)) (leaf 0x17e2ec5b83f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x15a2744888d) (leaf 0x125e44274))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xbf57723a)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x2102202402803004)) (.fork (leaf 0x14227448821) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0xf45e1258)) (leaf 0x3b0680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 8 5 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 15 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 12 4 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 4 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(inc h 19 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e636c698c3)) (.fork (leaf 0xde1ac2782f) (leaf 0x106e06262))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x20230440841)) (.fork (leaf 0x1da2c4568a5) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1de33c5786f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xd55a3246)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x15224444809) (leaf 0x11e635270))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0xb6565234)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1488e0))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xed5d3254)) (leaf 0x1b633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1b23544c859)) (.fork (leaf 0xee1cc2b837) (leaf 0x11161b268))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x17e2dc578a7)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x17627c4d88b) (leaf 0x146685286))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xe0dba372)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ce31c53867)) (.fork (leaf 0x12223c46889) (leaf 0x12de54278))) (.fork (.fork (leaf 0xc214427849) (leaf 0xc6d8623e)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0xda1341680d)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xfbdf025c)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 17 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 13 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 21 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1a233c66851)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x12f82e))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xbe15c0f817)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1a224446889) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x120890)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1021e43a869) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1722dc5a8b3)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x13a26c4a81d) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xe35bf37c)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1e61d439833) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xbe16c2b853)) (.fork (leaf 0x17a2b44682d) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x2023c4688b1)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x13be704de))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x124898)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1be35c6789f)) (.fork (leaf 0x13623445883) (leaf 0x12163b272))) (.fork (.fork (leaf 0xa212422809) (leaf 0xb956b236)) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x5)) (.fork (leaf 0x1822844f89d) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12b826)) (leaf 0x19a32c4684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(prev h 14 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 2 5 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1b6354698c3)) (.fork (leaf 0xfa1b43282d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x620bc1682b)) (.fork (leaf 0x15e2b45588b) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1121ed)) (.fork (leaf 0x16a2744c895) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xd159b244)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba3546689d)) (.fork (leaf 0x2022043c841) (leaf 0x13783e))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xb155b2b4)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1fa3ec798db)) (.fork (leaf 0x17e2844f897) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x129822)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1ea1d439865) (leaf 0x10de14426))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x17a2d44e895)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1e638c69873)) (.fork (leaf 0x17627c4e89b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xdd5b3364)) (leaf 0x17e2dc5783f)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1d239c71867)) (.fork (leaf 0x15e2444788b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x11e88c)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x11620c05803)) (.fork (leaf 0x1c62ac51883) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xf75e725a)) (leaf 0x1a233c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 9 4 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 20 3 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1c234466851)) (.fork (leaf 0xe21b43582d) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1422741081d)) (.fork (leaf 0x1722a452889) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1d239c64869)) (.fork (leaf 0x1a625c49883) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xcd593242)) (leaf 0x1f62fc5d89b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13683c))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1a233c668cb)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xe65c5250)) (leaf 0x1ce33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b235c4b857)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x133836))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x2023f44087d)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1722644a889) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xdb5af24a)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x2023846c8a1)) (.fork (leaf 0x19a2744688b) (leaf 0x125643274))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x11d80a)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x72064)) (.fork (leaf 0x1822844e891) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xd219c23827) (leaf 0x12c8a8)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 8 3 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 15 4 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1bc3584f) (leaf 0x105e04406))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1722d41c835)) (.fork (leaf 0x1da2b45582d) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1de39c6786f)) (.fork (leaf 0x16e27c4c897) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xd4da2246)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1c237c6789f)) (.fork (leaf 0x18628c41803) (leaf 0x1388c0))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xb5563234)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1be2844f81f) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xd219431845) (leaf 0x12a8a4)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1f23646a899)) (.fork (leaf 0xee1cc33857) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1f636c5d89b)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x17627c4d893) (leaf 0x145e84286))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xe05b9370)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ee39c638a7)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x11f88e)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1171a5) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xe21a432829) (leaf 0xfb5ef25c)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 13 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 21 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e234467851)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xba16c0e81b)) (.fork (leaf 0x1622a453889) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e23a473869)) (.fork (leaf 0x340580a012223846010) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xcb58f240)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x102a03) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ba354668c5)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1422744a81d) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xe45c1380)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1e61cc31833) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0xea1cc32863)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1422644b889) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xd95ab248)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0x1962ac45883) (leaf 0x12363f272))) (.fork (.fork (leaf 0xd216424809) (leaf 0xbc5712e0)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x5602c)) (.fork (leaf 0x1c22844f891) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xf15db256)) (leaf 0x1a23344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(prev h 14 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 11 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 18 5 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e635469893)) (.fork (leaf 0xe21bc3582f) (leaf 0x131832))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1622bc1882f)) (.fork (leaf 0x1762bc558a3) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1e23bc678af)) (.fork (leaf 0x1aa2744a815) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xd2d9e33a)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x14622c41803) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xb355f2bc)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1be2844f88f) (leaf 0x1478de))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xea5cd252)) (leaf 0x19e334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1c23646a899)) (.fork (leaf 0xf21dc39857) (leaf 0x1348b8))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ee35c5b897)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1762744d88b) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xdf5b736c)) (leaf 0x2023045e8b1)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ce38c638a7)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13c848))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xc3d802fe)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x12222408809)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14c868))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xf95eb25a)) (leaf 0x1de33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(prev h 9 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 16 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 13 4 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 20 7 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1da1b435865) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x15a29416825)) (.fork (leaf 0x1d22e454889) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1aa2644a893) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xcf597242)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1c23746a8cd)) (.fork (leaf 0x2022043e879) (leaf 0x11762744c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ee3cc6b8d3)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14d693524))) (.fork (.fork (leaf 0xce19431843) (leaf 0xe75c7250)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1be35c4b857)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1da3345688d)) (.fork (leaf 0x15e29c4782f) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1b22e44c889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xdc5b1360)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1e639c718a3)) (.fork (leaf 0x19a2b44888d) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xc05792f0)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x2402803004003004)) (.fork (leaf 0x1c22844e821) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0xf55e3258)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 8 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 15 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 4 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 19 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xde19c2782f) (leaf 0x107607262))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xbe15c27847)) (.fork (leaf 0x17a2c45688d) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x2023c4768d1)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xd5da4246)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x15226444809) (leaf 0x11f637270))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x11b806)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x2023fc60881)) (.fork (leaf 0x1be27c4781f) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xeddd43a6)) (leaf 0x1da334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1f63746d85b)) (.fork (leaf 0xfe1dc2b837) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ee39c5b8a7)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x144858))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xe25bd24e)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x16224447889) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xc758730c)) (leaf 0x17e2f45d8b3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xfc5f125c)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 10 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(prev h 17 5 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 14 3 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 6 5 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 21 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13f62208bdc89f711045ed44ed88822f62222c44517a5133e2228bd0899b11145e744cb888a2f32264c4451795111e2238bb2898f111c5d844c5888e2eba261c447175913062238baa897f002c5d144bd89222d3a25dc491169912e62488b4a896f12445a444b588f22d02259c19d165512c60ce8b288913122458c44af89122c5a245c48b1615124e2458b0888972bec249844b15d912b62498ae880c7272c03144ab93261e5447e44a981320e2c07d44a7905220c41c08354894b19bc532866c894715fc4d9873489430c241db449f8bfe19b224ec2b705cd126e33985f10ca5123e6708ce305731e5c15c89d2890f330c0008cc480cf274c02a82ed00ce03fa01fc0fb007e0402242cb211646114629789d4888f2e9c1f08ba8888b2f1c3058bc888872ed450f8bb688832f5420b8bd681ef2e4c5c88a1716d103d607a8b7c8017002c5c68b7d033e002c23c8491171a03dc59f8b4f16c2002c248819d171a03dc5c78b7516ee2da45ae8b4d09362cea0cfcb53142a2d5207bcb7d16622824599400b893a03dc2488b5108f22d0c2478b2f09122c7c0cf8443088a111c2288441001639c47378aae8017002c55e444188822b2a228c48515a9111e2288ae2888b111c579444388862c0a0cfc487162103de2488479033a12242458b6516ce2d4c5aa8b4f167e2d045988b2b16322c2c07b844b088a2bac5768ae715b6067c56c40f795f603dc57a449d892211e40ce8b7916f62da424a8b61169e2d0424dcb291642280c591449596d22d4c5088b548927124c56b83d715b1124e2228ada89232d141f58b4688f306742478b2c833b124424984790896111457e8aff15ee2bac5768ae715b6067456c449389162c32248c4891635123e247848b090e2c3a247c4891639122e5828003160d122658983d91629121e22184791601110e223844315e1111e228844715c11146242845115a5121624284871cde39b4556448780162aea242c441159111e6221844b15dd110e223844315bd111e228844715a1114622884791cda39ac555447980162ae2228c441158d112e221844515b9110e2238443159d111e223844b1cd639a4554444b80162ada223c441158911162218acd088a111c7338e651549111e0058ab2888b11045604443888611147348e67154d11160058ab488872b0c220c9cb157d002e4e38ab08013002452c800a887f002452b800a884f002452a800a884b0024529800a88430024525800a800f002451d800a800b00144fa8006882f00144f9800687d700144f88006800700144f78006800300044f6800287c300044f5800287b300044f4800287af00044f3800287a727344e489e087a3272c4e389de877f27244e689dc876f271c4e589da872f002c4e28008872b002c4e18008870f002c4e0800886e7002c4df800886e3002c4de800886d7268c005433f928a002a18fc8d900150c7646b800a86372354005431191a6002a17ac7ab000d0bce3d4800685c31e9c00342d78f4a001a167c7a3000d0b363d0800685971e7c00342c98f3a001a163c79b000d0b163cc800685871de400142c18eee000a15fc77500050af63b6800a8577187c00342a98c3a001a153c61b000d0a6e30c80068533185c00342978c2a001a14ac613000d0a4e308800684f3183c00342738c1a001a137c5e5000509b62f1800284d3178400142678abe001a132c55d000d09762ad800684b7156400342578aae001a126c555000d09062a98006844f1544003421b8a9e001a108c54d000d083e28c8002841b145c00141fd8a2a000a0fdc513000507e6288800283ef143400341ef8a16001a0f6c509000d07ae283800683d3141400341c98a06001a0e3c501000d071627f8006838313f400341bb89f6001a0dbc4cf000506be2668002834f132c00141a18992000a0cfc4c7000506762628002832f001c2618004832b001c26080048327001c25f80048323001c25e8004831f001c25d8004831b001c25c80048313000c25b800082eb000c25a800082df000c259800082cb000c258800082c3000c257800082bf000c256800082bb0024255800a82b70024254800a82b30024253800a82af0024252800a82ab0024251800a82a70024250800a827b002424f800a8267002424e800a8257002424d800a82531254004412789160022092c4890011048e221800882370e5c0044119872a002208ac2cf0009044e166800481f30b2c00240ef85920012076c2c70009039e162800481ab0b0c00240d385820012068c2bf0009031e14d8000815f0a6400040ad852e0002055c293000102a60af8004814f056c00240a582b20012051c155000902860a98004813f04ac000409d824e000203fc0af000901f6056800480f702ac00240798152001203bc0a5000901d6050800480e7027c0024071813a0012037c07f000101b603e800080d701ec000406980f20012033c0770009013e03a8004809701cc002404980e20012023c06f000901160368004808701ac002403f80d20012016c02d000100ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1b4436c853d057618de4ca855712022a4c482427393a209cc32586d88bef1da43cc45cd880e2934205432588661daa18fce1b084a3872134cc77192a32446528ca3196632c46608cbf090e141c66f8cdd19da33ac67d8cf91a0e341468c8d151a5e34ac6a28d411aae35546b48d651af635dc6c68d891b3a36646d58da91b6e36d46e18dc11b9e37346ee8dd91bd6379c6fc8df51c0638047078e0d1c32385c7118e211c5a38a471b8e351c7e17da0fdcdef1be2245c48c83d28363011c0258029004a009c1eb8a0701361fa44e982ed0bca0ba449c82b9036219244ec81fb0e82009c0128047140e1f9c01481b11246102432489d90a22248448f8a07009600943f482ed0bca0ae44e982e91272173401380310c2e00dc00186250eba1dd412685c70b921e5c47e85ff0dbe0f4a0fdc9d10ece18da0d8ca07009600943f482ed0bca0ae44e982e90b9a026c0198031006a011c01b8003004e0f5c0d88027004a011c50387e700961fa42f289d305d224e417685cd006200d430b8033006e000c1eb87410c4a1dd43ae8615052e09341e986df13b207ec4ea85230f061f5c3da83bf04d209bc3d041fb940e009c183835483630c943a0893913a21d9c1aa86170fee06c430a89d10c1218942b9870f052e193c2ce8679049a191c1e987770eda23fc3eb87d5133626343da831f03f51fde30a89d10ece0d54304861701fe15a43128775052e193c12685c70b92191c1e986790eee1db447f87d7133626343da81fb93ca0efc4d581fb0e691fd61e98783109d1b7e15c802707ae00443fa84a30d761b2c2ab86de8feb0c941aa47e98b9a00cc0148047004e009401b809b140e00d400183d7013227443f4864913b2165c3b3861c8fd3185c3d489d48ecf1d943b380fe8f531bdc29485230b821e0c3d483d3077e19cc31186508c3b18744e847a98dee14a43d447e7940a03fa3e9c96f151a25d23d4c5230b821e0c1df85eb07a51b6e30b87a913a9191e4e8826d04de1b6c3d086468c6f274430489950d8218dc47e461d8c1218723e7cd571ad11e7e718846d1c6517de3768e3d1c9e1e7c2fb461f9b7210846dd45f39c7a1e7a2e6c027004a00a40188037008e00d40198a070b9a012c00183d70c1e0d5404d8a050f9e275430b87410b3615ac3b0861f0c9227642f985ec8f9f0c94176461f93a2185430f85c1077e180c13686da8f9b0a1407f47cb91821f1e18383548f571b6c4e847a98e821bdc2e087830a52148c1df83d30c520a5a3d3c52913a9186e3c8861a8f4b274c21d82e88f47148c4ea47a18ee21ddc48146ed8dda391a3cfc6ed1c890e36466838d13a51e762b4859c8f37188c30285908f3326b44dd4797931e26244f2477988ba28cc229477785ae0bcc3ea47758e82159c2ce4771858a0b1c3ea476f8dc21b6a3b6c78313a91dae1cd84068ec726bc4c7876313750a5e32782970c991d6e47f8aa312050b3e12d82ce8c970a9c14c864a859f0b3c1e946c18d8227423a3c5630a351a2e154829b0c95184e309868a8e8b074422c42cf859e0b843ea46ab933a1aaa167c25b059d1cee33985eb0ca91c3e312874f0cea19b2385c6750cf227921facdef07ea37c2384c93b080d1c163fd8a650ff11bfe0e8845e8def1f5c54b87d48ddb39042138e428dbf1ed441d877d0ef51b3630488fc84e709cc13c864a8d971aec35c83be8d87155c4b546c1932a1aae30486d08cbf20e432f46a98e5a2a3439946979006247c3ec46918d6e1ad41df468d9c0e248c704468b8e82159c2cd4685948e0d5a107c20f077d17ce4e887410eb627443588607132a18042f986d68b9b1d042e6465f906e0efa324c92313ae0e84204464784ba0a641e9463d8cca2a04333461f8b32185412e82990aaa187a31bc6b70aad18d6400880313c9187e1e987830fa9186e3d787810c361f5a30ec9d1132a24d436886b70d6a155c1df879111f9186e491877b0a22102230cc59b14e2166230bc8ad11360d6230ac64d1502192a2cbc9230b2e2944204460d93b207443064613914e2752167c2cf07a518464e987f3152e1fc2307c7410b4d165e491859713ad15362a689d48c1b119422d45f98aae12aa2fbce591c9a398472b8e5f0a1117d63ae872c8be7169c1ac88ad13aa166c2cc856b04ba0efc2aa87af0f021f722f6c9d10d62265436845e790760efa2f2c9d305da290417445e393a624e417442ed85da274a2f0c6b113b11236213848c8287050c4eb45cf87420e9c25589d888af115c4ec45cd8b4e03fc1ac8567115a166a2e0c7af0b7f1e043eb45a7913615cc2cd459787361032053c9d7078e0f3c05383f107a1165626f86770ca916461f086a90bde17a22c7c98112d916364e881470465159634686930a91157e30286648abb188c2a3455b801226b4498898f137515663fa8a930ff1155e46e88df077d155640287ff07a5154e4c989d88aa322bc45d89e48a9321942a4454f912e22444f2431586260c541db454d8a16212c2a4c86907a5151e30288df0bd114e63378a7d0cd114d6084810b07a114be51b86c88a4311ec2294519904220941df451788a61456187830d076d144e4e88233144a08ba288c3a713ad14363fb89d28a17275442382cf109514267318e72890f121c6674507890e3332282c4871995140e2438cc88a03121c663444188822f8227fc44117bd) (ReplayFast.packedGroup 6 0xf4a423c9d10c121d542f6484589aa166a41ec3eb07a120ee159829c906f17fc33548218f061f7a40ec8a5113e2792409c00105420a721fccdef07f237c2405c82f0a46146a367c60b01361b3c11447fd93aa1ff454e884c8ffb21144ea47a98cca09e433447a793a2185c04883d08f3f35fc6c0887913a91e664ec896b153a25ca250c305094108ce11989d08efb10cc208446788ce275a22cc45913b11d9e19a80d506711c262e283d28dff07340e783b68d2b032c1ac4693847204ec104468d829e08a2345c1cf0101197e4eb841d07460f1a1f8c3f107e60f4231bc3b507660eda30ec813103a0f4a30dc84713a9185e114822f0146184e11d83d08bcf21d443d83d28bc71a0c4f245dd8406280410344f9916222fc4f2406180c213e44e9459788f61bfa288c5110811158e2ee85df13c91576291859a896b1a5434989e4896720f42f342e98c521ae439542bf8f6a0efa134c9d10eda18244ca855711f906c671c84831c7500d63a08034809738c4719898313a901263368a610cd5011e3ab86b10e5d00de3a0872a806b18942b3875d0d5100ce37989e48063242c48889e48053197c4b54027806600d40188047009600dc0018029004a009c1eb81b10702040c02489d90c921d0430982690c2e1ea44ea42698bca09a4312829684d3185c4ec87410c2609a4324861507a61d9c15f861713b21df43eb87b5060e0d5215fc3bf0a462752134c52913a901260138025008e06c41c08103006a00c40258037000600a402486490e821d7413485e509ee158c4e883ad101617f438486730f32199a134c025005200dc025803307020124324874104d2274c17682e9057224e415f85ff09650afe01380250052000c01880370096011c01a81b10702012432487410206184c13489d305d224e417682b90c2e0b3c30d83d30eee1d6c304842d13a20afc29189d4857f00a402483d70c92155c15f44b38d161d6a134c0270052009402381b10702040c02483d7000600c401b8035006619243a0856310161db431b4049804a0e04025802904d2179402487090736275a024c02500960e0413485e5004e00a402381b1020613dc02489d10eca12cc33985fd0cce10d42e689d6896700a40188027004a000c01b804b006a0e0402381b1020609a42f285970e82202a191c5550fb109a61c0804b004a09a449a85e284d30f5c0248027004a011c0d8838102061db42ab89d10c1226543b2804b0006003c47e890505720b2c176861d0f2214dc1df869107a617ac2ae424b85d2274a024c025070200cc01b804b0e82158c4e982ed0bca0ba449c82b9009219cc2ff875b0536189432a40498702012c012856305da17944e982e91272347c0188037004e011c0d88103006a185c01480330e8238940248c1917e22f8c5c884bf088e2d4c57a844b0916122425984b5097a2d845b48b75090a2c9c59e84bb16ba2dc45c58b9f098e2f14222844117de300c57384ad15f2124c2578b25167212e45ac8b6d170e2e6c2628bc3099e13fc5f68bff182e30ac5988b35096e2d5c5b58b83172e130c5df84cd09fa2fac5fd8c15184e31046848d33003a33bc001843b180e303c6118c3d18aa1e9c48f8921124637f44eb8dd1081210dc288861b07a607ec3ae8dc71cb6395470982b9091e378430b87410c321a34125861710321dd2125ce3b11fa241c305860905ae244417a8c5918d21dd42e38a710b9232dc4f285f71b02334c62c84510e82368c6d68e4919fa36441aa830b06460c9c4ea8d591a9635b4296884f1886260c3cf8c4f18ca32043fe861f063e310c6548c990c4a1aa41258251040a30bc11f8c3918de312c63d8c6104d11ff6114862503961aa23d3c047004e009401880370362000c01a83810206158c4e9804b05d20f5c3a086170c32186c1e982cf085a0afc30b87410c32155c29189d48bef230c2fb47a3983e30d236dcc6d047e31ba15fc0350066009402583810ac617944e982e9127200dc01380310c2e1ddc3d182ed0572241c01487410c2a1d9c02381b102060f5c30c86db0f4e0afc3be89d512fa213a3d3c3bf0a46275236dc8190db51e8e33c881112911b6e30b87748c371e9c30c4563806200dc0138025008e06c41c08103006a185c01480330e82186400183d70ac6165c3d489d48ac7009c012804703620e0408184f7126a158c33985ff0ffa18943354563806600d41eb80270052000c01880370702009402381b102061b6c49184090a22102c490891f126a13dc3a085630c2e1dd421d85c70b86172440c83d30f16241c30889111041158e2b1875d1061158e49a8031006e009c012804703620e0408180350c2e186400183d70ac61ebc3d183be8ac7186c2b1859c8c37170c40c83d30aaa1e2c3ee82d7120d158e0138025008e06c41c08103006a185c01b802907ae00442b4856306aa0efc185861b13a920c6311855e9043232c4f246db8c2e1d0436d86189033171c2e487968ed32304447463793a218043b48636902b181c31b480b8c2e186437b87a713aa20263c183d28ffb0a2408347f98c4a1cca3d0c84f13a91d9e302826f0ece1e823fbc9390b991fa63ca89350c211e661d68435080d0afe15f82c10fad1db64e887650a7a1adc360476b8ce6188c2f586508ed31d043454767927217344eb46df88d2081a1ffc3ff13c5191e4e889950c02))) (q (q (ReplayFast.packedGroup 6 0x2ee4af84c709fe133c05d84891785257e2568c0092bb12b45fe44679c9a119a376ce3f0dd9012e717804a92b338b402548cd9c52233218fce05063d217e701831e8a0f380428345059b561412281cda90a05187e6d3861f10be36ca30fc61f1b7d2526690889d891e342a27eccdf09f913ee66e84fa899b336c266487d99ae132a247c501113a21f466a848f19c921f643e8cf2913b33f467f4487994a121a261cca3098512de65084b6910332742574501928e14044408c9b113a32aa440c8811971251e642894598e2236e62d8891988a220e619885d983a216660484ed89822fd2264cb970925130642a885909da13245dc8b950981216642c8be690ab2dfc284cb5716d512165738484897b2b94242446788ce12f442e8e58897b12f473044678a12119c42e8e5688cf12f472f431f863e38642338e0e863f0c7c71145078a0e385c2338e0c8a0f0c7c71045058a0a217c6db45058c3e370a281c50310be36d2281c61f1b8113f627e8503091e33b2281c87d19f513f667e8d0689f713ec27e848f19d513f643e8cf889f733f468244cd899a13ec2478ce889f721f467b44cd99fa340a265c4cb099a123c67344cd90fa33d2265ccfd1a01121e24384cb113a32ca265c8811981130e28384c3113a32c2261c881197d12de28284b7113a32ba25bc881197912be28184af113a32b2257c881197512b625684fd01762ef426644ad90b22faa249c49309f6132c2618bba892721645f44485896e215424284af092612b444143a7874e275a43bce11087a384a437c9d30aaa0f4c3ee82c50a1920ee43388630bc61522258c46508da12c230bc61713a1145e4ec84770a2d04b61f08179029604b241bcd7f1b021e7c448451b87b2147c28d480b8ce620da3f4c30b07020d52040c3d9010a02023f3c00110751f2e1ec880a83bf032c0ef828103020962345c3d9012e02022fbc3d90d151086210886f11b515762b5855c801300242fb47638fd2274a1c6c38d0f951d1e1ec87468b9f0e6c2e746fd80121d8a2a3c3e10a8d168e2ce8a690b450f2e4eb80ed02260f2a2b0c52b07d61bf443b85608f371f9c081477391be1e6a382c70513a502c61f580b088b7116c4ec445388a6276222ec45d13b11b6636c89d08dab1b544e846d78dae2742369c6d313a1001e00387728ef700043bd47f1884a2522213c42713491eb600287ac892f1fc44e9443f887e125a4a1c3eb0ac1213642689d4909321244ea455b917e156a14ec0010539151604d89cd0a89212e42589d48a1f000c28749418842236a2acc55913a51fee3fd89d28fe71fcc4e943c7878e275a49fc3e102590e6621083988c43105c310493d87b2020249dc3d7005d0f3e1e789d6878b0f144eb49398796275a1e4c3c913ad0f361e689d682c7105c0b145e987c217a2116c22d13a108be11789d0845708ac4e84291800e0a42118c23113a124de21f89b885df0bbc4e942e785ce274a499c96f13b124a600489ba919325ac4ec44c592ea276225cc97113b112664b689d888ab11544ec448b87b2146a0cfc009093102ee26280bb173603dc5c88b93173a172c5be8b8116da122c5a9857516a902ee46484b916fa067c46480bb09162dbc5ab84b710aa12142578493110612b457289f915cd067e5b48b6d033e122a05dcb5301762d52493c1cb124b0a0412c491d8e562a14397491b8e820ba2488c9d9132a1ac43cc490b819203141db436f86de22541ac48ed89c21dd2475c9b306a9239e144805901f5236660c867b1835235e1d283b689a30f5c3d984f509a1127e339849e91ab14e43d4867707a5234e437887713c9220e4418af8897312e45c2404b809638da466c04b1c69232625c8b86890b1214592485590aa2cd2462c16d02e6128245dc9d101320a2411448b3840a288410442f99a660be469a46e798da1b9c637486b9afe21ac6c048b1807e0f4244ecca90ec2329a44bcc7b18fa31b46378c6114723162449cd33100e34d2448c87113c91b4636889d091170d54507835e887b10f449b89d29043155441083d28ef3032c12c44bf829e1d544e844bb90ce218c4f244b192e2208c4ea4495887605ac20944918ef2276223cc6090cc9111e0a185dc888b07240f787d4888721ac4ea42eb85d6274a220c3d709a10c0e4e886010dc21b520cec82b104e0efa07ac0ff140e0412079cd33060634d2005c443111611042228489178a111c25d84b10016067423c849117462e445d28b53092a03cc5aa8b930b0a2c8a079cb29168203d45a98b9101e62cc207acb4f16762d345b18b7501ea2e22258c4b116ba12fc07b8b70897712fc07b84bb16ea2e2c0058ba4911721645f74443980a300c4458bf10885222e2448bc1099e13fc263c85917d91226263888b09722e2c24484bb16ed222e5d084b9170a2df45cf8b9314322e4225cc48916e62dc424a848b88962d62244c44b09622d7a225c4b911162244244848b1106112a448c485164d222e42a8b3691072bd40308af6910332d40038cb690fb33bc0028cf090bf36bc1c88dac88cf275c703841f1c11012e0258e3308ce38c2025c04b13b12176729843f1ca912f672d80091cb912ee2588b63097a215423c8b3e896312ec42e84850961217642a8b3a90b32f8c3168be4845308a44e8485793a218243aa86d890ab2cc404d8b32909f2e445c985db0baa) (ReplayFast.packedGroup 6 0xad419a4b1b93aa0efc58887810c352c660c08183076d2c5e36d8c7a962b0df41aa4b138f220fb2547c849151e212a588c82d105e0efa587c0b902012c3621d817d080d0d2e4e984f7126a125a1a1c3430696278a585c6b113a11d164ec847b0e892c264e889950c121b62541cb930b962e420a8c9d10902054411540478d62011c3ab8a830e512c1e24284bd09da23643d14b05884605c4528c40914a2102a581c7bb160322e44474aff8f0a114430d40898112186a214c141008210a40cc4afd8e5a1cc42bd86ca95f70be46938d091a212be669e8d3f05f234244674af58f5e1ecc1df496786d21a163428358801712f44b38af9180e06f457a800a95f312b400541bd837a2fc257bcdc5074e371a25ecbb502862eda242c48509c612f21f7c3ef13a92bd624480ba94d729ac4ea45798af214f42454af382e210cc209457d8afa13c44fa405180a2009c49d4af186ea0d82577c9d30a1a1ea42aa42cb85962412576c05b15d700e449d4ae98bde1932573c5c70b922792534ca690f410b3617082cd10911d1e29e874695cb1e54484441f883e275a571c7d9059a1f5a0f7c03b127507ae0f781eb0b312b8633985ff0ccd0b2e16588fc95bf11bc230845e95bb10742044adb86fa222a56cc6730bfa19ba56bc6730bfa1292555c55515552b564e88995144d2aa655487de95a720144914ad185fe0f4224dc6730be2126c52f8654959f10544f14acd8ce60f4a565c6750cd12b266fa8df707ea37846f244938efe1dea225cc6d0de231ba07bc44b01ee124a563cd111a4d06f660c81bd18352b166bf834f1b0120ee41d894113c92b0e2ff8905055219b2560cdd51bc92afe04c80fa955b11e43048aac957b30643448c1a9577310c62542a793a217f436c82a70cd92ae6232845e84bb097437586350842279255bcc6d0dea31ba2f3cd7f0bce360255ac2410422212a12bc26704ae212a36bc14107990a4e36b82930da1096e3d0825b0c350fb63c0877a850f09dc14383ec956707540eb83b69247137c49187da956317bc1df4aaf9b4227046d143ef99a21e1466943ed87de0fb22f5c5eb0bd12ab60e2866c95570f4c41087831553297c3ee4a2793a21b845134aa78bd20efa3c4c3d30a921e244304aa5850a03ea550cd771b1107de0fb81c70cdd2a7e6c48d98953b10cc2084a9b8c9a07a43294a7994f2193a54cc38311150fb61f689e28dc71b8c1e94a978c46189c1df4a93989631823edc7d9151e1f6a548c5250915296621a8a588ec713dc3b14a8989b20efa269c4d308812a1e4e885fd0dc21b62540c2bb052a1b6253fc7d703d61f7a3fac9d50a9a152429587f494d715241e987831099299e0b88a65883a102224ac41d0929298645384e114bb14b43a4859a94b305ec2034a5782f610ec2034a55885a10542084a5393a218242a1899d0da1292e3a08a2288db11b44eb48bb93a212040a888ba901f032c14080fa901b203c40689e493db27b44e84a438e7a1fe2520c45308f6274251dc0bd017e0eda51bc43d081528ce1df8a070881289e30086d8944b1cf4511c6250e69287e35d89f713ea1b2a50ec1810306128250cc3a71405285e4ec847b09211ba62aa86ef0dd1285631981710e511cbe3948a830e5d284649a8478941f135c2204a0993a208e40a389ce940f18c431783be940718cc2044a0182da0eda4fdc38101720d82497c92f0cf219a24fcc27f04b127de3158629077d27d626c84408bef0c2405e85f693e714a42e1859e8edf2744300876e93e305ec39e862d0e6527be20d89cc93db14dc4f5c6e313d31eac53f86d693cf11ec24188c893c3098406081cb04b1277e1db86ff02592776298851a93b705ec3168036939f27441188a0b046527362048a2b0821235e1d188d6939700e405f8169127507960f381e5076d27260a5893e836b06d40dc83d0938f032c1c083608bef025c04285f6938b144420d89d6938715dc24549c191522752374c6350dd215524dfcd8b1ae635646b042a3854626864ea88950c35257e312873d0e61256631885830e511df620d839b0ef925266ae8d74928f35746b749459a72353a46dc48f1a45233e6868d2291033434694487d910221f244ecc73190d22466398c8c9107311c62e485d988e318a260c4c1182121665fb8c1090ab1304605450197ee302a265c4af129234ea257c48f113a3492247c48f095e132c2808cd8891f123c68744af90aa12bc4a38c9e90ab20544a28c88902b152c46d8c748a97152c4488c5e8a97152c4418c488a97152c42e8c368a9713b442c8c2089db13042768c0c89830c7c2608bf8805f0f5c02d802e8a130e4446744c982de058440a43939342152a032c39300c9112e225895e8927112c5c0849310aa2e6218fc44b099214245c1404b863e012a42fc85f12b126f66f58dfa937737b46fc49b99bd637e24dbcdcf1bbd26d66e78ddc935b367428249a59afa363a4d1cd7b1b1d26666be8d8c931b35ec6c6498b9aae35aa4c1cd2f1a8925fe6988d4492f734c46a3497589fa3462243cc93090d25ce64a848692e331ac63f496f98d231fa4b6cc6b190125ae61f8c528017002c6164967801630aa4afcb810991112e4af844b16b5257e5ab8b6e88cf392c23344ff9c92119a267ce4b1c9d131e7248e4e817702ec60a44ad8176304a005c0bb0016305a244c4ad17f5)) (q (ReplayFast.packedGroup 6 0x2a3a568cd331a6a03cc568466f8cde19b4030843d05cd297e32a8a5f0ca52f86304866c97bf06440ca8a6a97bb13bc33b866896a32d444ea4bdb800a0f4a512c9b30d4a28925ecc08701e1028e4e88281045e028c1144b5196a215325e2c6b117892d0e140822893ff26cc5a1423d847a08dc4f142eb93a60bbc4ff82ea97af34cc30e8d3494b717c437086730c4127ce30385e88b43168452d89f297ab02641c0833497a71e0c436884c8843174c21045d78ba2175c0fd49b799321d2c64b40bb936e02ec5178c0e817702ec6134a2f9832306c5178c0697a3352c1858d48951f37bc5478df0941f15bc5074bcf84be032c0b88926979b07b41e94bcb887a101a58fc1cd075e2c7a5e4ca3103fd2f1e1b0836d06ca278a5e2c7550c661ca2269c7b709a52a761d68a9c978705cc5204bc18aee15ec1df4b8793a6017c1c182e680f3148c245407780ee01e45c380b0977f05ec12c4bbd870200fa5ddcdf5133735dc6f38d8917422d5a494c99b12511dee3c0819d0ef52ee64e889950d3e289c37186d8976f13dc5d749f9839627e239ac5670e692ed630f8bb39b0a361c4358d6d128d2ec61b389e2975f1d9423c4bad8182259a2d0c5290b86168251ccc6d048e31ba4b8c9d908ca116a4b6c97112da31b46378c6518b228e462b4b21912a20a4447424d8b3a09342cd4ae984c2076412c49b58022005c25082b306fa0cd2458c3051629206e699881b1a691bce57583d712760efc2728ae884bb1bcc12e487d89420e043b388b089fb21f427e45058a0a13f2266c505136912de25b84cc895b12b461349b7817630a227ecb21136d13ee5908dda87df13ec1f784fd1a352dbe27d8d168a0713ec68a40cf9b36140a066c0cd019d2d164ea85e70d0e1a0c41b45e58bca2d1259bc16f16dd2c4e13080c102f627e204fc1a9013d2bb61428b368afb189c2be442984d610a2520c0b515d91ebe3d78b128d4f1a944ec86a70d3229024e1c6a30a4a270a5c5c43d08212d7e02c8b8a967b13645af4a8f88062cf2409ca8f13a914c60f080cd06121a2a1cfc39f060a0ad4409451d8d4614c428e89c290b312f442c48358d3a20d2289c51313a12eae4c984c49753260425c41298812101c094842b13c52e9e31b829c974b15cc3aa86b114952e8e20d8408974336642814b9f89ee1992067c0cf076d2e7641189d897370b2c1e94b998cee19aa289c2810a252e5e02d8102972b0ea41d583b6906b149441a4b8f87060d824fec10113fa040a5c6c87d13692e2e05a816915d52e2608089ff02092e1e038807504092c8e6c2861f9646365430f46ad8e822dfa195c6ad0e5101ee1958d6c80f301e403f820480ef01dc03d8204970b167c52d85a0959b19dc56646ad8d5e1ab41df4b8385520f4a5c0cb93022e2e425bfc72d15161caa54fca9f0a052dee44989d2948b34cc5228d3496f30c846b64a498c4a1d5439842bf8f6e0afa22dc9d908aa292422d4b7791822dd644c888e96e71ca4539873096e30a040804b6f8a322a425b6cc6118ed2dae6fa8506837300f40dc81988c2708e43094b678ce617f433646ab8d56274241ac8350a82122a0c2c9b3077e1b2c2c08728813f027c0158184959f1064567489798fa225c62b8c6083ef1f6457181f707a528fe4e982eb147e092a5b2c9d1050208f42398099045d2d8e27a862716c31354220444b88962adc1e94b5f8c4e1342346c89b09c216721ffc9d109021a32061c0c316b50fe66f78df107f20ffa5aec34d09192d6e04a893c96b302cc05a83b6967b10041e8891716792d5e5908dd896a314a41e94b4f8b0616041df4b4d88a22682506c0fb141a03f253ec67b0a7100de4fb80369203241c53e89009697026419c4b4980aa1e6a55ac9d5156a146a5a3c73f0a5a166a5a2c24b05da10f415c88fc96871ac44ca89768007000c1a483d09683026c04c8846967f04e41004b3d80060f4a59dc09b108d08c63c9877a845b27441188a0504592ce6135820096671d843aa8b3313a12cde3b0828916161cba59ac93509552cce04c8228821b0434148460f89c2183a4acc75512b12cc63aa895e8583026407e420f8b0612ca0d7c1af0582083a597c9d3112634f253fc7df14fe0b841e94b2d932a2322565c109011e04023a9c7531595070e4ec81e30a4106fe60c8c1b037e070c1e84b2b87162ca604c83348e13170c38440a5840202941024b27821a043c4f14b258836275a512c75d14492bde15283c4955f01ec03b81fe8d8727644ca86c289e715ec31584f313e917d62bf85f494d3105c1e949ad819615d4399497588fa2bd43bd484993aa29a4424495d8ae626cc48e487d955e26b230fcaaf0c3d12f625e895c891f0fbc43e4485897a0fbc242848f1a5113361f784cc89f70fbc27d496b87de25d2256c4bd0959122625e84888983121425e84c0817712f405d44af897a0fbc24284ae91b7121425e83ef11b5152e25e84850a95132e24284bd07de132c6a74855890a12f442a4815890a12f440a8c8689db12f424284ec863f12f4242831e81ef12f424280f690ef002c4b5485f90ee217a025c8770095141e43b8506936f2bdc4db49b595ee26d2281caaf0a0514165578d9f0a092c8e57b8dca96432bdc6e648ab8ad615bc1df4785915624da23ec78513a90e1623e8431070a0a340cf4b1f829e24fa58ec3b70942) (ReplayFast.packedGroup 6 0x34cc17f8d348d131a2464e4681955a2b0a225ccab000a112a0dfcc19183606fc1f5868099d700144274c8b9ac237546b98b22896f322c25b493d8f4631346304083810624f2674c0970d161d9c04183d099cf02640514ce58242278a671c09911cd338623589e297370acc14e4ac395862e6a66fc0c5012a03ea3bcc25f03b21de266ec40108060f42653c555194d336e4e8809913a208f413d822a99b31d5456b4b338ec21d5459989d1146202641154cd78172259a66ac4ef0cd1334e04789fc81ff09f407f4cd183460a42667c0991419261e05b8261124d134e27384d2930b261c4c289e4999b0efc29fc53f138525164ee83be90ef21dc257894519970be46844c7f98fe275a21fc36d087d33261b689e2998f233c4a24c1d806221cc3d6469b8d361a741df4a4f90d2204a1bac3751839153e52789d689f3153c27c4cc58d622922658c78b0fe5291e6588a471959330e4c484c4998304e449f4b439686274232bc65715992036699880d1a691e1e26d85c50b45124e3c384928c070c1c1b489fa8bd3180c2f443cf879e275a46ac49f07a613ac46a4cbf8196132a290c3070a4132f638485a2995f1abc6574cbb8bfe246454a4cb9964e03d265bc67709b6193a65ac9170f591d1e6038746839307242cf437986f20d8c1ac4cb38ece185a658c8ad11320d5a657c54100f11de614287788e8f21543a34c8d8ae63232220c4f5088132b6456889906b12be656283d11afe0d246c047478f462362344cd1f13a6344c6938af889f313e444740039afe360456280030bcd05162918746825f051409746818d021a241e94b1f826a2c7a655cc6d048e31ba654c3070921329e3ed84dd104132961c08abe994705240b14ca18702327a527c141149d327e2508354962b0c2c4148b149927142c12b83d298ab229c58d4027804e324a48ac8771289243e0e085989207243c48a89e485eb0bd4164890294c7274c2868a630ff530fe27a866497a3245c1e948cd955a0f4a0f4c1e90ccd17ce46685f296a700c43844b0788da0f1a527c46d078d26de1838ada8d2b0e0434a406380c2018a4c5ca4f16a62c1a4a2cbd1128912165278b53136e121246dcbd113151f3e5e887ce89832d4c260487796a6293c46d454b96a6293c2a5485596a6215240acb53149e2052276cb5309d903de5a980f68f47293c3d146ed949e21da005ca4f001630fc62a41b183621bb22f9c1b10be532765e88d529877293c61d4c39949e30e264dcbd11aa9326608f8bb0992f01843cd446193b21184237845c992b1e544834c93809a24ea51ac9d908ba28d422a4c8d87060d52644c3571427284c1af4c878706032c1aa42bb8bfe0aec54a46e38dc21b8a642c08d01f900ee09b893e805f00ec064802e990300ec6014c7f828211941e34c7d92160d52265c3810f8d12be5278bd116a612bc4a28c2f099531d636d8c568d431a845214c7393b212440ed85149123224425b43898712067a097c12f127d30c64ec8829175130be68e8a451a3d06c60d88e39133e38ea0d8c1b113a109262aa861d13a610cc15b837d05dd091e124824707a12c5e0ec8970949f30bc0e98c309443108c4e646b393a231646328b1683a71acc0e989d092731acc4b8445393b2293c22943cf879e288449c4c718c16273a635c613116531a6150890a95fb1d7457e465988f630ca32bc6570cb20b2a631cb3d0d95317e46b840898bb2d5c6f347b98f721eec1df4a0182e6280262dc89d091d2d8e2b887bb16c5282e27a850c920305141e8433d8f16143219dc33b14160cf2163c2c705e62402131c28102e2098c05b825898a70e8423286d698930b2417a8900988f0e0c05c835886bb02e41ae4c45874227ba613c573184d310618b8354825b04e40964c3d8f62295c4e94b55874a242a44dc89b115a0d7a119c61304650c7e18f8b5396a615d45aa42c5858a0b5c4804b4381322d0a61bc5031a551b5e4eb841d0dad30d605c835a98670e841838ab8949f293c22c46a18d421a8c1df4a83874225c218fc31f01ee2a0c5be4c2d93aa0d641aa88a906161e82615c3a114cd30a64ea88950f41309e3a0872c8afb1edc2be45438a862182610c1710846102a3dec7bd0f82166a54ac903152a241260fc17902fa0c521bbc377183b0d941ac4c1782e605b418a4a5393a21d945294bb186c62ec2534c34910ea29a2594c48116512cae15b84811655305639f891c982712dc63b8c8a982327542968c0a896f26dc25b448f936e123a261c9b7098525ce4db8972890f26dc24344af936e12ba46dc9b711b5132e4db84ca9817302c4ea4c0d93aa1144605c9810c352dde2b48b76981315a444d888e94d329a41e84c05816e044408042ad855a0a72601c0c900b224ea600c09916e1087e20e840c842b087c10a88b297ff097c4fc4bfd932a181c1654bfb883e2b8c2704bf9914e13842cd4bf793b22604411893297eb10ec2e6458f93b220a42c74bf393b226cc41988c8861f0774187809501012fbe4eb813f07e60f3255dc86b1ad9225e63d88970dce2aea5f6c47b0c0e27424c8c9d90d6226bc4c884b897d7155441084df0fb52fa62328477060e076422f4b9989e2283a5c1c4ef17312a6e2ff867d0cd91ea627b875d0f51194e54d8b830ca52f9e34c8755166229dc5214be587aa37825f1cae315992a3e6f78df11232)))) (q (q (ReplayFast.packedGroup 6 0x277e02f82891b3904c609889de8733043c1cc4a8b9bfa141a403c4b50c9d1b5621d8383170e0d5405580c516051b4e36986d515162742178c2e705e21ec440387de9b43074c0ec873280ef021c03b4d9f88ea278a22bc1d108f6115a5b6c13f07a12ba66258b6d096d03b606880ed05dd02de05b8ae8829b05e40ed814d1981366606880ed05e117ee11c8d988bd717ec2f54d9d8716333a69ac62d080d2c0e21d8b0d1b36101a226c44d0742275a226c44d0ae6226441489b30e8210ec52b840702f218b44ed86a90d621d844e88b031b3a275a581cd9f0706017c69a800101561b2c5818b869b3f017c23d8533013226d44854d3582fa05e41db890b1a6911366cf80ad089a0ed463e4d9f88fa10ec203841102f2307c20f838319120d5445682d5121602ac27086f7170d31f61c18c7c9b3b1d5c32c89d09b3705e41db4d99827e17726cbc37d06c1365602f8383170e201c1784ae982f60a145744d93874210426c7c82906162b6a6c6c8dd0f5d126625c8aa3093129d63958a750e6134ce2b9872a98ef31dc2614bdb8de22f6c1234a1397262e4408e8b811a66339216dcd8d05b6284a6c6c2db06ad35262818d489b070a1466f45c589ba17142ce44d78ade135a6bec11d07a127a64f489d09af71d3436c4d7595662efa6b8c9d9136630c26b7cd4111b535ae6ac89469877316c3738c3a8a1b14344e94887910e22143944d6993a2182455682cb8da20b2c36c4d6793a634744498cc68d8327444ca86090d822c2455682cb844e0b2a6b2ca770e612d4656883eb17ad2a065408b509abf274c68f82f9069935762a486870975317e35889328107020c1db4a818f062122165c90505962a041e940bd92ce02f405f8c5e98230e8c2044467914e304221fc46b087d06c60d884669ab7023c0814a9f9ac22a7a4ffc55713fd355e39f85730f552bc61b28af08a1b1554286467f93a21d5434c867e96970c1c5a54ce599ca2e4a3b1c9d3118e1d8a6aac42305bf010416f4d5389ea283a6a8ca0108112ebe15c879517a92d2e1c08b4a949f14ac5274a7f84b629fc3d0451f90d2147c40941b7834e06dc5d747698afe1da2067cd85019d2e3e05c8b8e8dc32dbc695450d89de143233fc9d10bfa1b8433f4aa78eaa18c427884789253281c55348c39362230c494485d8a5221726a7c609155a19b433e83d29a9b2e4c2b18b90963f05b458f461d8c3a1f5264acd1f13a6344c6488d271a120be46824b4b88f62d2a639ca07077e13d43aa847889ff264c64a44c7898e13fa543c6a50e7e2572537c5ff11fd1eae34c87550e65145e291861a88ef11dc63985168cff1eac5378a868cfb19f433f89e489af229c26b8b469a9703dc2804d499a561de66a08c2482cf059c3bc4d479a1232426a2c949176934fe6bc8d889a2b0e04657c09913f9326e48588e6992322046828c9d1126347c4674c758b022c3a61dcc430a96316c63a848e811b0084046861697a7064c0c68b508f8f15ac65747b586fa1f1a3bdc7b503121dea4b9c9d5113e2f4a1f7c97307dd121e24383ee92d725cc4b544cf890e25aa0d8c1b1099d131e0d884c691b7326c46d4c399936359a612cc9b1ac912b62568c3a817702ec61d44c39922130a4cfcc251871120e4cf848313a119be252866e995315cc1838ca8991b15cc6544c538aea32325fdcd1513a9098e0f182628cb3074432c4bdf832e2f7a5f4c39d17d12e663188b98966f106c5fd4a258afe2892589c15f166d25d60ba818912e920ae0e58b128af320ac2bc43dd87ba3782210cc5313ad0c3e4508420816702cc18744f38f6613ca69ec3fb07fa14d2587c895160103fe59380ff13c51abe5938b0e8d57274435785410eaa1aaa5a4c10b16912a6e3a78a9a8df712ec37d8913084d34ee03081110f3534e623289d69207240c6f84d3788ca1152155c2ab053934d604980fa99030c1c67e4bff8a822a42041c08b010520560b38bfe891f2054247416982d23202699c3fd07f60f4267fccff1bdd321608b8c849a631d841408728912331dc4484a9f9af22a7a697c60b166534a600286128eff1dfc4264d258196249a691c06b04012e562328b9508a934866b18d5912910aa615488fe90bb21a442647a38f46217268dc4510d1515862b08634993b34fc64e4d19860e33ca16fc36905bd345e5c9811d17213456295887b1025343e29e89c28fbb1e0c3ff87dc99cb2e4408fc11f19c901e603c83be9a1b27b451383d29a1726044ec4a6d94da0c0a44ec89d091d20f66f78df103f6100c200883c86bb0e041ae445393b2078c2294c35870230d2683c4fb1bcd32a62ba838106a9227667d889c965f06cc55241c98392166a522cc9d148a2cba1a6cd271a0909665598258868b0d141a689e2962f2c5c4ec4c8f93b211dc6544c239216132a5f2cc8f098529a61c080cb09420d521eecbe507ba0f3a1a7c34f14d1118e6118c3888bf118c22f45798a4a15e2682cd3d193914ce14484a88a3714cc28d4d0383b607741db45798d3a15e2653c8a7194d3406518822a99ff33746f84cfd8702242c1aa4b5b92162d6a50dc20314360812626c7a318992e7e3ae8b9e99f71e8c4414cf99032168a40bcd331a6a206c40b89e499ef187c6c28cf59afe36045628a6899e70e04065835499e3344c6934a6990f629a2677cd7319db34f464e8d6085ff) (q (ReplayFast.packedGroup 6 0x334e0848cd2891f31642474903920637ba699c3a7074224ca694c08508ad337e60183b6997b229c2ae4bf3873629622bbc5770e5d29d646b8a748dd71bac37445a98722026c2d480b9022227f2596cd091acd2c0e29480b2920f253c4a589068b77026c2dd80fa95e727643588b2c93cf1ac446443f393b2264c5f9435b90520e041ad43c983a227440e981d914910b0e20e8af2843f074c0ec872e83db15d406086a8824f2c644c340b3914e13842cc40ad827e0fcc1e440578d96279a023c9d7087636a402382c3015a02cc09389d90586011c576838300be337c02b89df13a224441d38807160502b605989d7024e07b43a0838300be276402b8bf909c2229c29485a3015a2bb41c1805f19be10ec4038d9b081d07b61d1821e815b107c20d841d052e193c0f683d30f0602b2642c7b1161d037e234848c808f049c0598047074e24444e88c8513ae0e943a082c309c2168c2e583a301bd32560bd840a808f049c02b88070166011c4e88c8513ae04b4161874109c2168c2e580de9913148c5fc4c858166049c64283a7122227444eb85f70746366c526843b0815321609380b3008e274402b88070bee2c0a634c5290b492ce62fd8076887f1d745254271883209c421f445782822ce2161c5750ace017c299812713b202cc4e8891111be2374455426f914e13841378781058509be2b5874113ee22ac137864c85870b0c3eb43fd93b2155c6d243fb915a322218bc3171052115a125c1390bb9049e4eb8bf502f205f428a89d7024e11940e983a108aa1ac432c89d0824f275c059843b04961d042b98da90742295c395408b8a6a0f440458b88824b04fc1e383c907fa2b3a058c3fd024e04941fd853501620f424f9c55713e51b561de81270bb9092e4eb80b31b461d0418383830daa0d52069c24b01a60b9a5e1c7411a652c362b989da947f0c5463e493783a6072c01b48a58e122e12403c30517351ee63e7898c8f4b22e43dc888e8e8718dc50b4735828e0f42180c613060208f22c7cbc3076d0d5e3a188a485ff28ec1ab40f39a0a325417f80f31956316a24acacd0ce1031e566864e816710ec0598495018e0c246cd85cd13ad1256059843b161a101c0bc84a085ab19dc32840b3816627644d982d507060d5406280c911ae275a16ac0b313b210ec20381791366015c5cd8c7c835726043fa40b381660e844eb40b385aa21fc4448a77087634d40d5840702d602cc3a0840d188a275a206cbf909c21a3429482970c9e2b8c5e640b38876101c20680b31605103660f805717350e26433880685e3340c69b42d580ae0c1c3da80c5019218dc5cd8b028357107c20840ad8dee36e43d2405d8ace1d0414b87411979015e02e8057015a0bc416a8057015a0bc44ec89b30356275a16ac9d7043f017c1d383a51216244429989d083570e945fa8d8518f903f64ec86a51366163a02ec0fd13a2017402b89d7074a02b445388ed0b96037e1be805f01320a24485810680bb015c4eb83a506fa03f44e880ad0bee28ec46b8d9b00ba24ec04c828901be041a098c47f071103f63ab82f113b210ec4eb8da917ea05ec6d640ed93b21a944c0849880ef184c03b83d080af36541be805713be017c299828919be026407e87410aea0bc44ec82d5101e246c07689d7025a31a208ecc851af903b6064843b00be3664144847d17f2229c27085230b3a1cd4642811d01560f44098890a80af10ec69a805713de275a02bc2f105aa365402389d9092a1a940e9837d0876275c02b82f113b2125435c882d16222f0426c80ed05e2363c4ec40ed8e82168c52b85b51b59015e6d780ed1b2a0bc44ec84950d4a04b40e982d5008e0df421d85f7043e015c02e83b7053e184c6db81aa843f04b421d8d9905ce02ac51d8d9b076e103402883c3078236d2076c7410ace24dc45384e10b46168410f8a3f00ae03b4270841f07860f0414b8d29040503b620681a9139e03b43094a3f89c2229c23e8a3f199a36e2694cd290e1136e614b861c9b6f0f0c1e085dc9b6b184c2ee41ab881a06ac0d489ce892b10ec69a84949b4b264c3cc412d839a04b2058c087016136160be84a094eb0edc37f812c892b0b544eb843b14ea05ec6d284950e820d7c2708d8494eb0b543a08a74808f276448888df11ba295c5e080469b2b10ec69a8d949b63229c27086f69b2b274417882d513b2244435888dd11be295c5c3c7411b611cd65c38d9515ea2aa236acc5301961caa1afc7410e690b5617889d908fa10ec4d98b0d080e10441be8179083e12841af82d5115a138437b86d484470a244e842038bba080c2288bf88433088c10c85dc9b6705ec2094db191561caa49bc76104fe36b2452c8a5126d201e431854909be201a6c2c65b0c9d2ea64ec86a5175133be30f8cef1b0936be2798d8d0d9524de4d4897d126d029607080a49b5b1d042b386a89acb05ec6b289f09b5702e44fe48358b0220d210fc16b043d36a631685cc9b4f14b430745198afe14626d1c62d17e9333620f84108a331a643ab89f0889b146466642f193ae11941d0844d08760bc451e82a108b6104c0be8d0285e3275c22688a709c20e2c23283a100be11f422d81db03ba0bc461180ab1b45366e0be8d9a9b4b107c20642f188fa10ec2088b03083e02ac178468f8d1e12ea6d1c38300be10ec17386f7083e104211ac1470469) (ReplayFast.packedGroup 6 0x3c270ec451010a167a378c381020108fe378823f13a1386e6bf88711b012ea64ec88231751386668f89d312f6260c66585029c2f0a941e84e158d123582709c28d033d127625986c281e3274c1be849c807b042c01e80f0815702ac5ea4e1182d6144420e89d696170a145854e0b86d2311a5ecc381060a0d522a7c7fd109611f42a74b9992f227923dbc7b7173104260848bd89a57301c46c8e0a92ff225c5f2474780c20b94308422f8722230450640918e8e220a03fc9d1012201fc1174449874e120c22487d292f725ec4bf8c2f1a55088610e822101f52ede05c84ca960f11f43ea46e9926a2eda19ac38b01320acc19a4501863e14021b9c84d08fa2c1a019c80310020dcc01986e89c1f120c2484e0d83b207443d589d096eb207c5ba4e0b981e118a673cce713a131c631e847918e1382621e85e894471d545114baf860e2eba703c6b1179e27423cec7090f39055613a828313c5037e0aa823d01bd38161c08c0098f709ec35745218eba1fe20f2c9d903ca1482632c9d5103e1e8258ecc6518f5296e68b844a8bfb17f452d434d93a63474449834c80ff01d403f8338892b189424a45a58a5a16921ffc3ff1639380e29089d8919b10f421d88ff0f1a281c46641c7838e1fea700c433080d37fe1e986e30a761b726fdc9d90d720fca6fccd5f1ac1163611c858c814302840cc4cf989c21d041ab8cf88b7f229c2df497591ba1e444ba4de588da119424c468f93a20ffc6f2464d89c21932155c29f055515962b2868e939f1d042708cbd114e36c42e0878313ee0172297c52f139d0ab614f82ac9be725e46f14ded887a255a6f5c3bf15ea2ffa2f4c62d080d164654b85e88297182c0a583b707b227dc1df85570b21379e1cd840e8cbf275c150865e9bcb120458e4de384b61e8443983d29bbf1d743b08755095227425cdc2a117350cae3aa832a9bbb1b6411386d087d30fa46f04ddb82f62fd26ecc143028218526ebc0cb094d29c653087490a5a29c40594d938836364a6e9c46d08ca275441484989b9f057c15f8d9e89cf19dc273866a9b9b06440c68acd09be193a6e5c4eb0cee14e2537c91914dd218629d886910c137264ce879511fd34f669e8b269b8f0a046674dc5883e10f42074dc3860a36ba680c5570d81097e04a8bbc81eb014c07a425984be096240ac16713b2205446f88dd1155205668085751029340639389d11222275201dc3b711ae00ea1f6caf507d908a66808228889f074c2274a67874e299c4eb444f889e2322173c7bb1366160c17389d49b3f18ac4fa4d53839617ea58bc9d907422c5a69bc5d712051f8627087b10ae61d0465e89f7114e093414b864f0aaa2f343c187e085bb0b740be8c0283df00440078061121607ba647c7550ff12f362d1824d17990ebe1d78406901327543d08211101124c627b89350abd1bf649886fc919723046dc43ad93b20eb464746fd91961bf21bfc37f033d33a62378d9e97df0ae446e877a947b0adc6e040ad93ae2fbc51e80ac99bf34dc4ec4c1b894233f22e1c5670a52229c2e18c1989c21d042d244b188ca12c44ec4a338aaa1562516c3a113ad1f061df84f114650b8e1c882e30c211efe03084f7050203ea256c4ad183202ec2448bf1145a306a063c7bf0f061f040634125824a275a0e7c1cf19d12c2e0608b0a823b172c08e4a8193aa229c5404c75904a31d24f9c16113e532166cd8cde81e703cc4e942f185e227625cacb9513b114360c7850c88ef11dc4ec46eb8f620d5236ac41d13ad0dce1b986ea86b70c2c1ad43bb87761b52056c0ad13ad10fe2b3843e8763207c642414d876205325ffc6311aa52f6e4128bfe90bb21744ea451f8a3e2752527ca4f13a9119e23389d497a706545e947d38fa627622a3c62f0a8d16ee3b085ba86af24841ab412d874a04b237ac6f517b536364168d8c8f8f20943e3453f904a14fa3bdc1650ef5110e2218d7e97572eac4ec402982ca06244ec89930051370624083368467274437f823298630a245144057936612cc02b4b0f890611ec61842e7903e2c3a022c2ef008a0b9a514c0991779255e2038a29082111560e9846d12ae1152348c69113b135d620d84108d231a443614c5f874627ba4f3c9e713b12e9e02a82ec9697148c01b48118c0a19aa24cc49913b11fc640887f08887110c6c048779a3e21da161c39b05852c2e1308d74848714d41218b26846708cc4e849c988360e844e648c3974e0eda3f9c9d9132a317a229c7571262230a170c9d9060e114a164c2c905c21fca19ac0170022145423d833486f7107c2044177839605dc09c89c881ab1d84142828916162dca051c0cb07020c1c4e8828117aa2d2c04c803f01aa028c1e8410f821e0dec08045478d72151a053c9d707a20a94053495f8d4a257a6dfc6790cdd361e6c3861e846b08e411a4b5996b20edc02c80f49b7b0bec11e4d5b8212356a212c42513c936ee3a7875f0975197e4eb81410cbd36e63d88b20862f20a418b89d898cf1ec45f5407380fa01cc19c489798961acc63388969b6f182c30482289b6b14b444c859e9b5f15d41aa4da989422ca26d2c3f119470f443098ca29b4712042fb8b1f16390ad615a8b289b330c2c05c836906b536560b5841d18213616312849a8ea31d443544211842209044094d7d870212844454d6790e62b9a69ac5f714e9))) (q (q (ReplayFast.packedGroup 6 0x168c24c89790ac501765d28573080e2d943468437023d01164ea804703960df40228355143a1fdc1858359115a107420d841f01021d743a0814300ee01720aac75d0c4a235202ec9d50a5213842b386250b8a127c02e864f059e1e0c3b887770cf221243ea8cf904920b1c4838953087d050e1be80450e8213841ac88ad0c3201de022837506fa0d5450e83091162106420a89e1028609d414181550e7a01da0a1c04506ea0df41aa8a1d0fee2754184830b06b222b445887b5083a106420a841f149a02044f082610eba189413a828302aa08f423984690386136403b898102861144295820b11aa0ef43c18b5d1091050e45689d51302302c401850b08fa14740a141c393aa0d5c31286150c9e111c33a8679130203b4362861b0a16204c4d7847d11a6050a03bc46908e6105420c823d04c2354c36f83bb027212341db834700a201da022c045112a2752022c9d5008a13843a081c3010226cc20e80450836107c04087410ad2189434d82bf0819070e2918618812f0afc2df83be808b09840228d248103276423d82e0808b293452b837d080a287414a81c306aa22b424b804506fa28741aa809703c214c422880810c1d011658c82b3100e0ab44ea804508fa0f0c1e08b15040e072c30982610bba30341054803915a1dcc4ea89811635125e1be8a1d06aa0a544568a4d038618b427b89350f621d4c40588a508361ec449a841f149a201c4ea847d162a125c53f8803100225f44bc87971c71229658c853108a217dc2b48b37114938e600489e480a3060c02842078ad2072c1034d75873610cc6ba420793aa29c430982070e96080a709c0c9172d33860b781750d762e1a5e8c9d903a22a0a518c46919c103d608580f4945f275c1cd83ce9177275c20e8141079e0f141d3846d175505464e88099117628c40a8499f91fe29bc5e8431f863e118c4cf8a2f0a012cc634c8b309b7b316c46c8cfa9acb1e8c60984b71abb1b6c62a4d5188c606f407b4d438512026405c810685830a241604d4181ee00d45be405f80be19923fcc7410ff12116433867d1ab91c7e455874110891b4638d871f0da10c066de83009a5b234c5664c798a0233ea1c7c38f1c251ab64fb86ac987f281c61f4c5598ae33ea628c9d10eaa1b424f1c4231aa103fe1b280fe8dbf278c11e86de8e5338dc3588728989f274462c86db18c231da383c26103961cf43838c399bca2ce2612cc5513a90c5e41489d908ca0c5a07bc0f708c6267c5178d4a96df393469544878dda121a466c4331199130672684c094f7350c612498b9a8630e246dcd4311b525ee6a08c3891072dbc4bd485996de34b2281c50312f5130e63c84c2896f31e425b44ad895a313a25ec4ad18a1002e256800a817702ec627446f817631421cbc0bb00150e1e4c58882863f0c7c42c4371863e12f207bc0f710b104ae20f843d0821020e485808281bf04ac06f4295943a365a0bfc17f1ac906a61c38371072e18d43d88aa8813f032c2374065874e0a52031c1a90056027c03280628d3718a453d45918d3616425d7c47b175d378e6f189d487db06241f647c197821f0263ac7b118e92e964d98ba49b9f237c71e419f871e067a66dc41b1c71144e4e880990a2516362c689d095072a0c4ec4bff82c2373a4f9c6b513e514360c6850c82bb056c0ae81530266336a3a3c43d0e8d2d6e1848b5a828b20bc0a240278192009a227c3a7089d0b8e21e82e297b71ecc5ff469d8d3a2f6a0cec7b1112a06743b44b018f622c02728c52d1831393e2b38b7c92ff05ec4e246bf96221fca243c96d090d1af635f86bd0c29121e4bf84869c9b03dc25e4e4b860a27ea724c9d118b21b6c58e4e4793a2315c3738b1c94471a640b786290bde27ca107c9b30e7a1a645118773041e26cc3588995169e38dc46e88c89c8b11b423287d2926318bc3ae893092d325a44148cbe92d325a44b1882f105a38dc01b446f8aea00da22fc46f08bd0a3e2a5828e8b9f229c5e6429587360a542e74e4393ae0e6c20883d5079d39066718a749c7f24d45c14295852a13fa71ec60516691fee4e9863513ca24ac3fd490f8376243a561c55f0c0a19b40e28ac28827107450084129c770da41ac448f926a2f7424f83d2851f30ec24740a58a6a0364052400d802a00346818d28833f0a3c23a819e9c73107c27086f684fb09f41478ace976725245d94c73926a31ca71bc5731c6d00ee500803a9c6f15d42654e359b1a0efa299c05f0a6538ce15780ef066d38c607c83c69c5f074455c4e2d8ec209fc3974e2b939a1044501843d155938a64ec8823132e1f4a711c57f1366232a6f3c0cb0aea1aa20a1cacd0c4a1cf424d83d309be16543278143083e0f1a24ac191031a1d543048494993b1cc453b87328fbf10740b5840e892f107c20d87de838f071c24b4a4589c209324f6c9d10d321d5c4f64a3d9abe291468248cf913623b222ec9d9060e117217ec4351bcd0bbe4e982fd05dd020e2508082830f023c03989fc80cb01940c3407d81320e2c5c4807d147916461df85ef0b21079600b800f0026276431b81e48d6f341464e8c2f119d051635b81448a8726742a14d7b93a200cc6bd86349c4305ac5fa4b5b802a004c5ad46ad8ae61ab2551c8d714c903f64ec80fd154635c270fc55713b129ee35c875d06bd1fbe5ee8a7b170503c621e80610fde) (ReplayFast.packedGroup 6 0xcf619e89d2823335b44df81191aed1e766b689a31aee35642d2411992f604644c547118f3e386c38847859726176c5c8476f81320e0464d433d8aaa0cf41e9471f97262e4468b85db19e91c4633e8b44869f35fc6c080190d9a0d3a34dcd1d13a61b8434d4707860e0c2c07646e3905e343a36fcd131a4e28f211fc8931229070e637823f18d90086011802103851b360c6818f17ad1b1e0ca819717ad006600c801b03851af64ea85490c991a6e44987788cbb10d41cd87de8c9b149441288128a4f1e04455421b89063772028c0510ace15ac2b7857513aa018410d8ca900a1086e4ec89810aae17644e884a70fe506ee4ec899317ed01464eb89d50436276432689d10d32198c56a88a7037601440ca852680a319344e8821b13b21a643318ad513aa197407e89f1114e06ec1e987831302229c53084e1144602f43ee805115e9086e32e84f713ae0e04183865d0c9a274434c89d5114e06ec2968663188a306434d821b13d51a6e4e88699114e14b45308c190172044437589fd1556026c3b7465d93a619344e886990cc627c45fa89d68c9b193432e865913ad197627b89d90d4a198c39f80610bb219744d6464d93aa274c023462d9bba0f4a2ecc3810bb1149e4e886e307a627a4293821b1831187e35b8d608c33303c6a845f593a2267451342a9923e193a13cc2790551177635289d88bb30a2455f45d781961ed22e2cd05131516fe45188010fb106ae4ea882303550fee62983fa8b5f1b8420645a59a22047a1fdc3fb0b35158e4d98b0c8a6731343d14517882e070a08fc859023d02f620d80bc8953276458880ec8947155c48844978012275a249c29705290b861d08adc83830c2c44789b3060e27620ddc1c103760b82046c9d100320232027c043009e1e6a246c9d707e228ba22dc16102ca1c7a09dc79912d225da050c13b014100b63a0802c8793274462c86db113900b6246802d13ae060c1e484650742196422d89d11c6e2f12246c02d0c66275c4d98a770e820e84246875517a22742246c4651b42116a234c5d703f6176448144479a9610fe3ae8b7c881b1de457d8a7a880b1b6c57443c38db6304a103c2070c3d0ef61c08cce81f728f46a3402d8ae627640c189b30e8233144e886330bea00b401586a90ec203ec3a089d90c66060c354802d0056377a07dc9d301f626cc1c88db913a903ee04c80fa8777344c68f86891a4e35844c58d79134a13346c48d8b06c321ac6b68d7286471e6c59d81028027004c007816d154506ae0d589d485db391c621889685c31cfc2d2405f80c2017a0dcc16b03710b4e20e817314a10b3e3128cd885471cf46c240a3915a0d6203fc9d103c6028c140838100fd0a5652283228507344c4404275883a31fa12ac9d311ba1e440ba89d512d20fb2127c9950d99090e3528a42840f2ecc4ea420393a624d450541df9476259a0e1cad116f504c646c8cfa823f1de453d8119985e349a03bc383169100fe04c803e80d3016c254405193aa20bc28b40458546201a004c0450012032c0288295081101460048045081201a41be805101320a040658bbd13aa002450e835504aa093c50e860f1b4e11446358531055a2c62034c0510502026409880cb1c0a02044ea8b15008a00241be836d01b2038429881df09420edc1568411081210dc21682550d5e090c56f807680a30114004840900a20d941b6804500120464312875d1b9622b404089d501962c541be8a1d049e094c12a835511d628942be8e23082219642fb843d086e10b458c849f047a00041598807055a22cc03b8c710d9611f4228806109461ff417687070a9201a419d8291068901463ae8081019618941be874100a228741aa88eb09461a6c35d811f00021edc1df411f963214c4228860e80a30114204800986fa0e8c1d280cd0406081c2988b1911ae0024456805b038624ec06e85cb09c61dd2004cddb01020e8c1d280cd13aa2c5410182070a622c6446b80510d0a1fdc1be83a7073600243a0827513aa00143c18467023d09d631284e10ad2275444a82750ec2278213ac49f11aa1c24634411f83960984635400993aa22541eb87410ad22fe434685a10f0e1d74291811f0c462a5c15f8bef1b1a124c1e98ae100c216bc49d82ed18120b4c4d3805d123e002208fc49f11aa09d4561811f12fa269c490878484eb0afc24983be840f27541d183a5019a081c342889508a2080c13a874b04c2138430c427587460e940668207052a072c492420781d6080c45684510e82138430c420387460e94066813106fa12841b08e0511ae14c406c84510c1e0d520f5c3d3159a136c0f585db0a1d078662482c5109900262ff8819120a00244898ae683870264140805b020d04c61be809900b6203a08fc989131e13842b4879d0d1a171c2e488190e1600c448f87f0823310ec6d940458196011202ec4e10afa025a022c41d0832105420f808106fa0114702828100ba18b42028a1d052a04c41aa88ad0232275458a81cb0cb208f403b84e10e8219346ec811f0d8e1af452e888d0931047e2b9868d040611a408f4143911a222420640778396098406c88b311d603b202ec0450a661fdc1be8099101e016c03082811c0a107420c8415083e293404089d5162a072c32c89e11a4a18941ab874b09c2193c33c805d06aa1284660860b0c7a1c64388875f0e36)) (q (ReplayFast.packedGroup 6 0x20040e28940833f0ec438986531b9210f43838381033e118435741c582221bc20a5c7b1112a1e5445c814b0aaa071c55581c509d22aa43198a5f0f022ac2196cc4513ad0c860bc89d506420cb21c4c835103e260417389fe865b014471b83b0864305e44d983ac862b0e2448f84ba85ff261437d89e480ef02e403b428b8886203a11ac9991a7e1dba0f3c579151e2daa0decd730d9a33b20d5c0f7037a0a2a025cdd5009505e60d5805113aa14fc4eb804713a61e540bc82350d4a13cc2ab8d8d0376307c0f3423582f20c1c4ec41e789e60c4c463873d0a7e11344fb83e1062a28ec2e686490e8e1bca0bcc05113aa011c4e981ab0a7e05e44eb81e70d4a13cc2ab86590375079e02889d5008e274c3ca873d035614fc0bc89d713b20e846228a351c0607940f3888b139a0cb420f83c1053a230c17f89351476366c454823500c224ec27285c113ee1bca0d5c0b9064206ac0bc89d706122f646718a748643014419081ab835601444ec899313aa2ea405c838111d50e261c485f10aca297a0f9cdd509f61afc56485d30dd906ae05c84ca82f3274402880b902f2275426581f282f302e402889d1133a1a644eb817917ea274c3ca89d50b9a10f421a8845104626044d789a91a6627bc4e6837b083a09e46c6869d0e7a288c1c48685149e0e54454855515ea248c0d548458172132c4ec42798e7a274434c85f1144e09e438a8a5e838f274c5f58aab1b8a071a34ec7210d3a27da0bcc0b902fa05e465048258b5e131a025cdd113ae1afc56485070af2131c0258819937a1b8c1fa8de0901f2c8c2838dd515911ffe2638d610b5e35cc2838b231bea1ff66ea86be8fe334744e988931305070668481c08fbf2a843b7cb8d17421d464dc8c5d0ba637d4376c4c70a0e16ba27dc4fb13751b8e5ab89ba8d7f2d5c6f446a39af2362a326cd77134518ae6bb8d8a872f0e5c4b7460d8dda25ba2f9c39712d9002e005896c8ba7389442f45af9c4a17ca2c1ce2710bd15e671385f289171144245452f936627620a1c87f0285130621088ba8947128c4ec413d90c6211206fc13d01bd03fe35180fe833711fc0cd446980221dba1cac64d13a909d613a89d683530e540d443ed82ea0fb2063c56f018d08a611489d0871f11fc1c744638b062ffa217c16f13e50dfe2d7869a869b0e046a1428b8982118a142c7cf1331088e684822284ff1cdc3a8423593a6231c30841f393b2265c5d441c19a220d346b041778afe1d5c397414b93a622e43d88a32822f373c6f540ff8ad62c4a047cd370ba611a2028c9d7022e052c4ea80ff02f601440f9808f13a1014602883a5074605dc07f814b018207041c0823513a6045c02889d501fe28b41d3827f12220f5c3d9872711ae367c0308d82838327443b784a10381052e4eb89d5029629c213fc98114461afa11ac0ff02f62fd20a5c0510746045c4ea8381008e274c530814b1b1a288c455417780a2045c35289d501fa0e844eb411780a227641d089d6811f098406089f880a303fc047805102f609fc4f0408f81fe023c0bb85670702370c4eb80510012274c08b89d506fe052a0bbc0ff00a209fc0bd89e102ed07061c0835482ef2754530408f8ae6275c07f80510012274c0478117136630f44ea882916ed023e047805101fe05ec4c3408f80a2026408b89b313ae03fc13f86a501961cfc4ea8db5161e0e040e58177046a023c671887c80a301444ea408f8702023a063c62b16c101464e8811701fe032c21783810d4a288c02389d30e7a0a2c29787250e4e0a140288af51bae0dbc292851b018e302a028c9d1085e03fc08b80cb03e6011c4e9828b0a5e1c941c08a231302070402886be850b03fc4eb80cb13a210bc142817b1b2a2d7c12c452f894e03b2217c04713a6045c1bfca2314c23634455428b81fe02dc71b8a6082ff106c20f817e822f03fc58b89d6811f023c08b810083370a2c1bf40ff93aa03fc0cd804713a636342178773178110be07f819b0e7a1a94290419b8a5e03fc0cd8099051202e4378811113aa277c4e98d8d0ee60a4645388ab1ca107d668489d31a3a224c6a4419b81fe27440cd89d503e7288c371804713a613cc71a419b93a214bc07f8381017227544c0804713a6288c0cd830b060e07043f9419b81fe14bc0cd89b30702222a0e0cd8d0d4a14b445588a7183204444fe809b0f9627dc2ab8af500a30144507419b93a22cc20bfc89518cd03fe07f89d90c0614ba07fc9d701fe276423d83a10c1903fe4ea852f01fe276402389d313ae0e845db84f313a21d5c34c873d0afe327444a857911821ec431483bf03821e0455488050ffe383c68641318262316a07fc9d90a5e03fc05c84ca81ff1cf44e8869913ae14bc4ec83a1060e11841c080b904e22a0c24880ff03e607d423a817f139a1d8420a8cb9178e2c9c0cd829081ff27641d0830708c20e0405c8271150612440f981f508ea17344e689fb085e0d9407f8bc7164e09f466842239a220d320a8c22302a114be2978a7113a914be3fe87f10fbe27541c084e1114e011c5a389d31b86052e4e8828909c21a9439f852d1302229c26b8b471b1a32f42ba83bf19c617bc0a586ff0a5d1ff63fe89d4900723ac5aa89cc8ffb1fc426b87fd130229842ba856b0aae129c3f947fd9c6e29823f8c7df070227641838daf14c227523efcda713a9) (ReplayFast.packedGroup 6 0x8fe4ea89d3047e1d044538d8d09c2157408b423f9ba2274c49a8de100c62da41b88c4301760cb444b85f31896313c1f787f118b231844e886db1bfa275468e8c071ada0ac44d989af1352364411f8bf111b21d043128bdd093e14042f38cfb11221b840a5819f131a2a843b7808f160607ea158c9d3126a018c4e889d50de606c211fc9d313aa08fc5be856712622f6c4538d8d077e148c3e585ab170908fe4e989d51a3a310c5b4832d18960dc405d8897189e316463089d10db62f3c6418c130dc217cc1f787f1029626a44d789b31ba224d46f08c070e8218945ee812903f6023c29480b2846f04646b08d73067106c64e887410c4a1cc40e5848c81870e042118a51118a0ad467e406396d2275436680c3136626a438d81b113ae3474621832d18960dc405d8897189e316463089d10db6320c60986e10be60fbc3f889d3029636446e8875d150a1d846fe8c070cb2067c2408b33097e35640318dd11a3a310c1968c4b06e202ec44b8c4f18b231844e886db18261b842f983ef0fe2274c0a5886b13322e34411814913ae0e6c1fa875d16fa1d3c3af8c0707b6264c72289330dae25e45f8880d11b214041e48d131a4e34146b08d3f17421b8c2e984c70b5e141c6fa86bf1baa2c8c11b894880c7274432c838107360fd46418b7d02520fa41f38da901920b4c6528a2900c508de376823e80c7018c20341b193aa1d7c3a789d70d9a030c4d487010e2e046c6f08d1d18862da41968c4b06e202ec44b8c4f18b231844e886db0e36320c60986e10be60fbc3f889d3029626cc6e8875d16fa301c32c81291046373c3ca89d513a6138465e83ed1bd5067e6ac869a825336446fe8d1d188635b40e38d590d3619343b78aa10c5633d46b988d91a2e358442a83c90dbd046e0fd808f120614a4450859e81871b344eb8b6906e2310c05d832d112e17cc6258c4f07de1fc462c8c6113a2275437986590f32067c4c9876113a2026411489d707360e1432c83811ba21d7436d87410362072c065851316ca157c0618b71196608dc1588a1d1b82249c08d8128836334744e98c8318261b840a58d6d097e0e6c1fa8381150a1d743b08dfd0e5625742ba8d91194a28a467a8d59131a1a6c5c68aa117421b8c2e981b10b5e141c6fa8c5d0d7e0fa46ea83e71b522c8c0158d73081e358420d8222833f1d844ea89d10de60264114860b13a6275c1c086cd1ba22a143ae8935033e1c6438181cb0196339c06187a70f7e0014335867307a614a45fc419f93a61d844ea89d10de608a43058b351bc219645b48371188602ec19688970be6312c62783ef0fe2316463086db1bfa320c60987411a3a1b844e9814b1ada2a143ae87610e5625742ba8d91145233d441e898d171a26e42e98d59033e06c2376c6ed16591b3637d89b313521c6c38087171906274c49a89d313aa275c4e886591a3a310c5b4832d18960dc405d8897189e1b6c62c8c610eba2df43c2809111221b843668abd180e21541e48d131a4e34140bc8d910be60fbc3f8814b1ba22a143af8dfd09b62e0c2d1860b166612046f0808f0e2621ac11a8d591ac11bee4e989350df51c4e6b681190c9a1dba37dc9d313a22a143b089d501321bcc114860b17051bce241847b0f311ace6db88fc891b032c4e88381013212345a1455f93a2072c24080c319ce1e9a246c60b0f7e1992238c6b90d7636346f54431926a157c71a4389926a182431e436383020eba19ccb8d174231744de876f0ba637bc6f884c7080624642d78003101d07ce0f9886b071107ce6b6879d128e2e346c381f2850f1e1452d40c38502032c51440ad96fa2da4550862b1ae6358435986de814f2df44eb839b1a3a310c5b486df051e1e143768417015a11b434e409593ae106c1cd80cb073e0e045288a03082224d40c18181143a2c643f7842b08622acc04189c7012a030c1b3836308a20a1c23e8aff109a11b405680a704be1d8413b8b6717620d142a4847106710a1e06589d7145e1234143825e8ddb275c20d8b811a2e385c24646b38e3e0a3a34ec5491501188e31180968cab26cc2b98b630d96292a133c2670db9194e1e48cc6847f347411f89d28beb033c3a84571909e0e1a2b2c791049f155c49a824e8a7f240c04788a30b391466304893509ee1d9431e44e9932e24d43ca86090aae242214dc5ff0ce623fc14d8654878327443048935078111364e887550e82323c312856b1a01110e68b8caa87831aac2fc438993322c8c5c681f2865b0dc46954321897a1aca18acd5903e904ee4c0869f132a04ea0e3cd1d1a1230dc11181c685ff0e04669428b8ae22dd213cc9bd0ba6131c14585ae838f34443ce81190edd067e0cf85ae838b2a7c62e419f8a0e1a6c5dd4179912625ea0a5c8931add012e6e8804a80a3275402889d3008d01464ea805102f2207c0a589d9136603b20a5c9d702f227540a58659008e0e8402888bd13a21a643ab85190f62311444a879513da17d40e3414b93aa052c4e98046829705e402889d5103e067c0a5865913ad067e4ec89b301d9052e4eb814b02d60b820a5c17900a222e44ea89d70742207c19680470e7a0c844e883890f2a267443088350d32052c0cb8a27060618042f8876104e2026c4e68415083e067c4e88699133a0c0c04d8a270e9a1d643b080b9112a1e5445c89ab04f21c54495831505fe))))) (q (q (q (ReplayFast.packedGroup 6 0xaae17981bf805e306a0a4cd5913aa310c6c88149118a12840178d090f3a344442c81b1037e0c3c64841499b2235644ea89d7188631f41d182ab173634243ce8d1110b206c40df814919210c3e01081498d8e0522179c17302da306a16cc75f0e9e20da15bc979198506fe6ac89d5188606c46828881079223620bcc779081a008400c8cab1825053e3b0805e81e7301c0bc409198862da468280f30d8e02444278b810a2d05260df83c881e32b640788b6680fb0df424082b70ec21d7404c8b2916660d4c0a7814900d201f443e4003800627520f3cc43000636f2025cdd113ae27546ac837f1ac219346b98b8d0d462e840258c5d164626f46bf8d81158a160c43d81e7098d0ac63ce81b0854f0c1c23d83351c5e0eac63e423787160adc4e881cb09022ca41408099061201a41ff4003838628e400141b19bc235b46e8823713ad067e153862c811b27444eb87610eba0264485808d1b6e2ef454a861719ba2bda031c19f00c606c20f7c2e113b106c64eb89d907422c5c3aa8ca912721fe20cfc9d700c62744061c9d908f60744232830708b102b663b8d5d098502565ed8565022d018e4ea809500c602b431289d30702032c0ec8969114e2f6c358875513ae2fa432c8c330186120c49a8e37155a148c28d82a70d820f4c4aa850a815b025403186b10eaa38dc3fc409593a6018c4ea8095015a1d0445384e10aba0b3c3128bdb0d621d543048d8d0946155c25289290e4e2f3431d87830ded030e3588755126a28445a085570f7e1b02056c0630eaa18943a089d313aa02546f388a709c2157435882cf17b600d41c089350c1228445568d8d0aae12940308929064618ec37b878307a6029e2ea8b02812b018c3588755012a1d043128ba5135a132a04ac063012a27543e380a713aa018c04a87c713a6030c5828c21087a02b2061c063012a27543e380c2814f2fc45d280a713a6275c20d8935015a29440c181810671029e4e989d513ae106c03180950f8e24d4056839b08220b3c31287ef0a921d0466289a9135e1d5435887f90ade310c5b4832d189623646038501190635941b880bb112e2f944d68ba51046029c52383dd0c1206c4274847d094a1c3c714833f10ba213456689790b0a00c417988b51075030e21189d30d621d544eb8935015a2944169863302da2dcc4d98338815b373c3048c7302ca17e204ac09500c602b468c8ba4815b025465480630d621d543fc409593a624d44ea806313ae106c04a81450dd22a9c503863314a2159204ac9d3126a275403186b10eaa0e0405687410c4a2e946f38bd906aa1fa4523830901862c6404a89c50d81030e05689d300c61ac45d287550c4a275c3a08de70d0a0e2427a89350836113416c8e42815b2d044e989d50702275c20d8dd100c624d46b687551bfa34746218b69065a312c1b880bb112e17cc60386db015a275c20d89d500c61ac43aa8bcf056207bc4d980c2815b2fc446c87410c4a0b3c5d287ef071214043d18de70bce364403087bf18ee0de43428ca51ab2320c1f787f106ce0a3413d87cf1aca0fe44c6819f015a1dbc6f082d91c8507be4eb89d30702018c35887550ff2182449a87550ae615bc2b58c8d1b86159418488c5140e278c0f78664856b20f43ef42b196e62864488406393a627542388062847f189461341b1926a23cc46e8c3f0aad05e65f888d918f105766f5878f07d904e642a8653129104a62b988990f49018e4e9874100c627545ed88a709c215742ab406380c6274432c89d681872c7c0614063847e018c4e989d505622fc43a0812902ba2754031823f05622fc409482b50c4a1d044d689d70736106c09c841082bb229c270855d029713841ab88a717b6208c31289351326127c6c683fd17ba24cc1df89af12f218142a3866d15ca1c3c31d870b0eee18d445a830f07a5029e4e989d513ae0e6c5d1882310d6364468e86e116d20dc462180bb065a225c2f983ef0fe2052c46c83f51ba237f46038381033e0d5411a8d59143a35846418035014d04e621589d70836208c4e8839b070a264c1f183e707aa39141e783cd054204e41bc89d10d0a057467e8bb10632037a094cd1d18862da41968c4b06e202ec44b8c4f13a21b6c62c8c61180e140446c8cfb11221b842f983ef0fe2274c0a589d50c4a1d044d689d707360fd46e88dfd090205e44e989d5070234746218b69065a312c1b880bb112e313c4e886db18b23184603850111b233ec44886e10be60fbc3f8814b0c4a1d044d68dd113ae106c5d18935082206c45ee89b311d60d6450e8c83006a2df409482d907b905e66848223114e1384688855d0232274c68e86e1044605e45ed8d0913a202641c0862511b20fd46218d8d086219543df8d9119062e841e48d59165a35840f942b58ae626cc52541f3929207ca158c23f13aa0ac441189d707360ad44ab4339873e306a15ac9d70736264c1ea8e450dad0ac64e8823f13aa35644eb8bcf07360fd46e880630db6310c5b4832d18960dc405d8897189e316415a8b1f179e0ac215acc83083a37f45b482b5065a312c6308c130d360dc405d88970be60fbc3f887cf1ada193468e86e1044634246888119099a35846b989d317421b8c2e984c70b5e141c6fa86bf1baa2c8c6bf8d8110ea21ec312848e856b36444d98a0316e50ac6061862513662dca0f7c1ef11ad) (q (ReplayFast.packedGroup 6 0x225c6418be5090e274436d8c4b18b2318460988830f9e0e0c6c8874108362df44358de11ba237f42058ba3182210dc21683a518fa242c1ac837906ce08f4033802f15461bfc0358a1a80cf03cc62d8d13023e019c6e88d911ab22da41b88c4301760cb444b8c8317ca121c4e886db189631646308c1311061f3c4ea80a710d603cc62d8d13023e26645c68bf11046018c17c8de111b2301c3c282b5090a181468281c50551019e033860509c20b442ae81fb02ba37e411a4067932637846e889d7166a23f46af82b91ac208d441e83f904f6019a08dcb6906e2310c05d832d1906121c44b8be51c321f3c68f862511b237444eb8c4b180e14046b2837f0236189433b83270cdd046e41e82351ac21a2414783271b7e353207dc9d5114e35645b48371188602ec196889719062f9424389d10db6312c62c8c611826220c3e789d5014e21ac15380f318b6344c08f8bf11b221d0431289d70836018c5be8de111b23744603811b0c1617fc30282f3074e237447284111bfa22ac6f886a9046a1d846b08d5f01f60b942428b41194a2ccc68b884f01920ca40028b9b04650bce08d86051ba236446ac8b6906e2310c05d832d112e320c5f2848713a21b6c6258c5918c2304c44187cf13aa029c43582a701e6316c689811f0e82018c17c8b7d104637846fe82b509c20b442ae81fb02ba385411a42d18e82275442e852714890ad66fe8dd11ab22da41b88c4301760cb444b8c8317ca121c4e886db189631646308c1311061f3c4ea886b01e6316c689811f13322e345f8874111b2275c0318c070f0a136c242855d1a0a358469f8ba118ba09e40ae88771291046e64189d10db6310c5b4832d189631646308c1306e202ec44b8be51ab20a9c0798c5b1a26047c5f8848711061f3c6c887410c4a275c20d89d5014e208c4358de11ba20b441d388dd11be10446fe88ab087a1aa4387875f0556046c4ea82ab0e82189446e88df11561aa43af870f10461e543ad82f319c2148c4d4894f0a9a0ad442542f391ba045a08dc6891ac208d40fd811b12fa2f4a168cdd11b222da41b88c4301760cb444b8c8317ca121c4e886db189631646308c1311061f3c689811f13322e34031838316fa264c6f089d7166a1a246b08d3f174231741548dfd046a07ac41e42b5921a12ea155c7410c4a136c273855d0aad0aa659a8d1f13a21b6c62c8d911906018c17c8de111b237444eb8c43180e2da43c289151a4237f413c42a793a2275c03180a713262754411817302da062c1538e45074e0bca153c9d70282197c63e83b70dfe348a0f5c05505ee17920f0c4e10c4e188a0d3c56d1911024668f8d27012101762be84e10eca182444c805d03121dac348888903ed029e03189d713aa029c0a4c625019600243a089d1132a18243588755174a37741be8a4706aa28743fb8aad0d0211e424f88dd11be14441e98b3709c2069c2ae83be814f35645b48371188602ec196889719062f942438c4b014e2e9462c8c6113a21b6c60988830f9e05240798c5b1a2621644d9857312361d0431286a919c237f43a7875f12ba275c32c8d13136615cc4ea889910521d043128d6d1bc235646e8835708e2138434682bf0a7e0eec344888f0ea2358408c831b1ae6033c3cf81b18e160aa44f2414980c6275401a80a7136615cc3a086250d5233844eb80130e9e1d7c3b0895d03a62e944e8889910522d041c5865902920e9c1d182b71216377c0348bbd0202018446b84a119661a2c70e8483089211442ea85df12fa07840f589e5125a202a0a4c9d702822e944e8889916820e2c4ab8a65086e10b40c581490aae2d8c22d845116b608041048693140211ac11d83010566201c14f81b08293275c532818b028220a43a084e10b4e11445ad82011402052472241b1974e0f420a4c4831369029e03189d5006a0e2c5be8b6906e2310c05d832d112e320c5f284870e8218946b688d91ab2275c6258c071b22029c5f885011aca220c3e78149132a18243588755198a37f46478de7135e26a42b7856b1c6e314c58a86850aae0c243e98979054e35645b4837101760cb444b8be5090e220c3e78bf111b227544eb8c07083e106c68484e11a221e743278859036219e46a38d4d051d0a9e1278d1f06fe1b8432682a705a2179402d805f11ae2e2a153cd5913aa2da46848d110362349c6a38d05051e206c6a641499ab22da41b88c4301760cb444b8c8317ca121c62588d9180e029c5f885011aca220c3e78d9100c6275401a8b7d1ada37846e889d713a231641e486db054e344c42c811f0c9a37f40d880fb02921212127ca110fda093a0a4c7851a2e33d415a40a780c6275401a8b4107161d0431289d70292265430486b10eaa004c647856f0ad6314c2ab88c509421fdc70980a70d0105266c8806313aa00d45be8b6906e2310c05d832d112e320c5f284871ada37846ac8dd113ae312c60389d118b21b6c1538c611826220c3e78dfd0026052442a8b810f0a345c67f8cf5131a1dbc55085a51a120aac150c3a305410b1e3c682c719690cfe1cd843312ad0ce6185882316550cd649686808633197c155430f93662754453882311be237445589d7074e10742048993061e0afc447841d081205cc4ea8823002623144298b9b0a9e242c4f186ff1a350bce17982a18542201a187c9d707b21aec50084b10cbd) (ReplayFast.packedGroup 6 0xbc58b806a80fb1dc43bb88fe80d7275c01789d907421d04035857300fa2f444eb407d93a224e4647406b8e82189401789d700c601f44e8875500d501f60178bd113ad01ae4ec8a830f6a15d46d0405d93b22a0c0ed8c22805f00bc4eb806300ba2e9432c89d080bb1ed432c89d10c4a1d043aa8de6805f01ac4eb802f0736018c21989d5067e01f44538ccd011a051404888290ad207842d0805c812301ac0468765006a018c017843313ae0e6c03e8ccd09c22754453837d1c0217a41b18a1d01e236bc1aa85a1019a09245838806811b01ac5d28063005e10cc4eb839b1c0202341b181830942321a046c9d5011a208c4358d9100c600bc21989d7073617a46fe8b7d1ab22da41b88c4301760cb444b85f311b2301c035833f17e2140462587a3015a0fbc03e8d090a061f3c66684e107ea374464187410f8e1d5435883571aca32dc14b864f198a1aa468885a50d3a19e433a89af04de25e440b8d4d0a9630ec6a38d611a7e2e840a58d1f198e07ca046cd9100c6275c017839b1c02023450e8c86811b35b4031802f0866275c1cd85e91bfa2df46ac8b6906e2310c05d832d112e17cc46c8c0700d60cfc5f8850118961e8c05683ef00fa342428187cf199a13841fa89d51ba2320c3a087550d620d5c6b28cb7052e193c4d68cc50d5234442d2879d0bce19e458a89af04de2e345508ba10dc6174c3f984c712f216bc6a685070a9630ec6fa8d4719161afa03ec06313ae1df4017406b80d6018c01789d7073610cc4ea86250e8201f43be89d680fb229c2708ccd12ae193c14b826f0b9e29143c182490fa901ae03589d113ae018c004803480d7018c4e889d7005e0e6c21989d5067201ac03e82c3019608dc3a0899309c233340d386151aea17a40a1864f056e1e645d586790cea09b44be8551057e0a2c04b407d8c4a1d042b986a900fa1df407d406b93a2018c4eb80091b222744017838500c627545be8b6906e2310c05d832d112e17cc6258c4f07de316463086db13ae0e6c1fa843311b235646e88c07190618943a08c1311061f3c035886b09c233346ec8dfd0efa10444ab8d09083210545f880f30c9e16946888c5b0cf626646a38b8d1ac234fc5d084810dc6174c26385af0a0e37d435f8dd5164625242578b9317222e0468b8a1319ca04846d2834701bd01ae6ac8c4316d20cb462583710176225c62785f307de274436d8c5918c2320c60988830f9e1d043128d9100c6275c017839b07ea10cc4ea8dd11ada2cac1848305082603cc62d8d13023e19345c684e1199a0a5c65b85e715422e843718dfd0efa174c6a387fe805f018c4eb89d5005e052401a402f93aa275c017814900c500be3a08625005e38dc354875513a219644eb402f80d62df40178d09011a27544eb814900c502366fe88df11ba13844ea88a7014e264c411886b1bc223646ac8c830c4a1d0465e81171156155c3548755011a36444d9895d057e118c269895316ea198434e885310b63194537829b08fa1302035c06b13aa275c0a4806280d72da41b88c4301760cb444b85f3005e34244b584e113aa2df40538993104621ac6f088d91ab2018c6258c07190618943a083830fa60d5c65e8be512f2140c3e7806b1a3e37f407d8c371b2202343048cc50d621d544d78c8f18a6046c5b4837f0ef2359440d8090823704a46b0813913ae006440b811b0e1e2fc446287f6827334146938d111aca21545c98b911a9a175419a41298e8218944358dd1046a37bc6f8808f122e2c0c56683270cdd02466a68854811b2da41b88c4301760cb444b8be51a3e30dc2f9896b0a061f3c0318c4b180e274462c86db18c2304c0bc8d11011a02446b040fb9326208c3e989790e82138465e83570c4a229c2b989b31bf6169c35482bf10861d3c3eb8b75123e1542046cdd1133234fc26689d716d22e8411a8c5d1bde37c448b840312322d44427813904f101ae4118dcf02b900be03189d713aa0524017406785ae2332017c0a71326275441186250e82019c2b989b30d52338448d875f0e9e01ac4e287d3056e25f407d806300d6275c20d80a713aa208c03388990ae618943a086a9138a264c205842d086e2e8c7228ba512ba074c1c189d702820e941d187f70ec2274420d890b005e235c049810116b612840468e1d1b2e11cc64c406b9ab22da41b88c4301760cb46418487112e2f944ea862500ce26cc67080a7104615cc48d81291c321f3c68f8ba513a21b6c6258c5918c2304c370874112ba22644eb841b00c60be45be899310d637846e8806b074e155c4a9841109aa10f40c5806700d6018c0538ba5061e27420c5cbf101e6316c34483bb1ac2062c6ac8b6906e202ec196889717ca312c6308c1306fe34fc6fe88d913aa301c3c282ab122a23944a48df10be9062e15f8b210d3a216c14d406b93aa189403389b319c2029c411857312361d04354874f0ebe25740e9899313ae1f4c72282b712fa01ac07dc4e1057e2c8445781b080d7275c0a0818b0402114430740678e8218944eb806316fa029c4c989d5104621ac6f08d591b220e0c03386090d621d5466287c71bfa323c4d789a90ade314c2ab824f1c5239144bc81eb02362fc4009831880cf018c1c189d513ae03ec0338cad0192031446b8ba280cf029c4c989d51046275c03180fb138a39143fb8d5916d20dc462180bb065a))) (q (q (ReplayFast.packedGroup 6 0xe8432c89d5009605ac170404b828a363445386b10eae159c3a084f30b4227dc3c386470aae050c55540258cb22742001c9d7005e000c012816b03dd0096066889313ae00bc00189d5008e34746848b6906e2310c05680bb17e20c7c44b896b1306138445389d9074237846fe8d590f9e012c06689d7005e000c01289d4809735b458b80c31906315c0798075139a088c20f804b0b821f846c8402589c2229c4ec83a108ca0c1c22e8331139a107c66d85c108fa1f8414e805c800700bc4eb8025025a0a2406689d51b1a000c2708741197a01c45e78149010601cc06684e10e8232f46c6811680e70e0404c8469094201cc01b4071805e13844ea8741197a03344eb8025025a0a246c6800300e2020c06380cd13aa36342708741197a045a063c381013211a42508073012900de096846909420e042708741197a0a245fc89370b4600dc174845114121b2c57a8b5b018e29d446b8061055a0474160414982d60b82039c5750ade32bc36585570de601cc07dc229028e21f204ac12d08d213843a08cbd13ee2fe449b802708a22d6c46b89cc811f1b2c1fe408389c21d0465e8d8d0d62128c04f87b3018e01842ec40719b1a13843a08cbd13ee0e8471b89cd004f229c20f8cdb052e193c3c18bcc804b00bc4e886b1019a27546c688a70006275c27087410aba27dc04f80d5004a05ac0138e3702ce00da013c4a302c20f5c5c38d9504b1009606689d5005e27440018741114e13842ae80271b1a27443588741114e13842ae809f0702265471b83070dd6276c3248024804f2f6c25140258e8213842cd8025052a27dc300864b03f21b4a001c0cd13aa36344eb802f0006388468e8d95136636446fe8de1112634246e88b6906e2310c05680bb01f635640138575102a15ac4558c8307c2133c4c187cf00e200bc06689d51b1a009c45583e10702275c0018d95083a05ac0418469094201aa041c02f0702009c2ba80cd13aa363445586070e2e17b404d89fd151a2654390842f0ad615bc2ab8a73000603ec45389d7083a05ac51b84a705961fcc26e85db0b32210c32286f680e32744724828908d21bfc6188be5010628240fa8cff15f226643b78aa1022e35b2013cd59005e033400189d501f60e046c688a713ae3654710841d02d605044d98d911bfa26a44d78e11139a200c1d2830b0942242c1eb84691806016401389d109c626543f98e4500e227443868aa5197a026c1df86070da101c66418149012a023c67f85a30e9601c20a4cd8119ea21043a081c881f7275c20e816b0742102204ac0cd112634745b48371188602b468484cf13061f3c0178c5701f62f940fa89991bc237443b78aa1078235b2035c40916aa23aa001c003114e2752001c0cd09c2275404a87dd005e000c0a488931a122da41b88c43015a02ec5f8831f112e25ac6418be50a06011c68e8c371ade36343a08cbd13ee26cc6c88dfd151a26a44d78b7d00d615bc45585570bd6213c0908d110446356415880cd0e82138465e8d8d022d01ae06684e10fba1a5c4498d0916d20dc462180ad01762fc418f889712d6320c5f285031a3a30dc6b78b7d1bc237442ce8733011e0af441b8d5903ea08d44cc8d610ede088c5508075024235b462c884f1a9a264c25d86ef122601aa04ac0cd005e1d0427089d5197a2bd41f087b30aae000c0a488931a122da41b88c43015a02ec5f8831f112e25ac6418be50a06011c68e8c371ade26cc6c88dfd13ae0e0404a8daf1b86356418484a11b3611a42e689d118ae10f430380750956344411182b0812b0e04066802f0e8213844ea8cbd15ea0f843d98557000605244498d0916d20dc462180ad01762fc418f889712d6320c5f28503008e347461b8d6f1b1a27dc4d98d911bfa2a344d489af1bc237444eb859d0286023c1d1890b06aa12842348c57012a01d40e341499b1a1d042708cbd13ee2a344eb83a11c6e25840a18025083e27320a1c4e115ea27342f58cdb083e1e0c2e7864e8007000c45389d4804b1384249400393ae00bc4d489af09c21c9c3a0859d011e166c2288025019a1a5c0658ddb17e226cc1c08bd913aa35642918143000614c47204003819a224c6848b6906e2310c05680bb063e225c4b58d1d13061f3c62589b31b2237f44d489af16fa37846e88c5701e631840fa80951ada071c326876f1542000c3cf88911a9a0e1a04ac9d1012a03320a1c0cb099500964d98025115a1a52012c02f13ae05ec2e6843d019a1c9c392874109c22a344d9859b0b3a09343d980cb07022f641aa830913aa148c57a855707c217ac64284a1004a11a43e689d10bb62ff41e940fb96fa2da41b88c430176225c58e80fb0356070c6754023804619ec651413996fe2742090cc4317e20c7c62584ed024104a60018c128243310c6b288d8823f1b2c379411b83a227443ab8da108760e842f441039ae6006467640fb86e2310c05d8897163a110c0d540f398862df407b8c4b18ae31844e88b6906e202ec44b8c7709860a1c1c3407598862df407b8c4b18c22da403a8c13096e00146558d17070d03c64ec80c50192340c5ca407581ee312c5b48c61182612dc0e1857080e32abc081807500e207fa066c02f13a6011c4ea40ad817617ca053c16f0d6a1b0a04bcb190b9902464e887650c1218f427582ca811b312416282c680d725e4213402f93ae) (ReplayFast.packedGroup 6 0x13ec0e741718006108c4ec81711bae048449941eb82e6231460d83a31735078668389bd02ae131c2d781691ba22b020e7c15702ce2092062c9d7018a07260e481d903a227445f3802483932a0c32c8ba513a1071646c802081e3266c0b340c9974231740b340c58192000c06287b501e2275a064c0c5060e0df46d781c512ca175c3a08c8f13a219644eb40c5818a0ecc1da8c22818b0314001830705b62732062c30700c61d240e480630e92274c49a81c512b625844b286251c6e3834062830719e5031664786a913a2132c5a083810ec22ebc23d80c501921a3c35941c98c4a323468c87ab0996274406280c90e85002e25e800a838f05e425e41c5860e07141d983b519f907160128023860e32343538d191829007e09f801f00360fc401140218a660f0c01040f193b20c1c0a680f08043315425b40198042006465541c3904621843c441b18692184a0d5c9d510ca1dfa0d3cc5913a21b6c1cb417d9a3a274c678817c811b32ec04683d283370a0c30f414d87520c345cd414982922aec0a6418b93aa15342a48372830f0fd46f08ac0827b1524341813c82fb224c2e24139912604e2011c01b003e008a053c9d902c2029a0bccb6f1c9a18620b4cdf71515059e6fa8a8a82bb37f42c141579bfa174a0a8cd6f0c99053646d864c82971f3c326414991b626620a2c6b71315050e35b8d62827334146b14121874e102208fc9b306a901ce34c8072811f023c4ec404b80962762018c03113b1047615b89d881bf055c06f400f801e11a208dc3ef0fe1046624387f080f322ac03c4117873627ba07fc7491302208c453849b0fea32dc00187d108cd03ce33a86791a5903564e9850d155503361c180cb0b7502564ec89d313aa36342968981114e2f6c352873f0f2a06ec41188df0aae186c40988ab012a03fc3de87c910a21c1204acd8d197a37aa001c003012a2754063c73f09ae14b44ec898109c232f43b98c24818710dc1c740ad86fa327a04fc49d13b102560128e3714c22752049c9f7077e2bd4507408393a624d46f881fb11c6143203ac9d10d3e26545368ad480e7267430487551bfd01c62168415082101ae4e886b114a500be4e887550c1224d41654025804a2764001802f188a275a01bc4390335009e1d18ba2804b138401280cd004e000c01789d713de106c1d385670e8213cc4ea80471b1a170c2d18cbd00d61b2c1df89f7192a17ac1af843d0e1215542d985ad1961009601b8003005e275c62f83a51366009201bc003005e27bc4eb4027819a00bc001802702d227546c6807113ae13843a08cbd188a27dc06a8075074e0e8c1d288d71222242c4e88bcf0dfe024c2c68073122236342708741197a023c2b7803680e70e04250807304be073c2b7811e80eb00bc0018a21004d01ce5bf8037806e2742038c02f0006275c4d989ef18be0e9401240318d7620e44644027805e275c00180cd188a009c038874109c20e0401880cb17b227bc1d280248063275465e8d8d13ee035403980310aea15bc36584a30aae0ff44e880991862338c37984a1030e1d9c39a822880632dfc018407387c204b4455813880e31d044ea81a70ae636346228031122225fc3564031812a2742013c003005e275c4d989ef18be0e94012c90b18360b743424003819a00bc4eb8003004e009432e89d9073a27544e7841f086a0534207817d08ed0096066802713aa0092013c027075a000a013c003005e275c32e89d5005e138445387410aba275c00181510d6200c40388031005e000c0a886b1019a275427088a70e8215744eb841f0b821f844fb809f004e15bc26584a280e30bf42b189db0aea15bc26584a2806300bc001843513ae0e6c20889b31b2226bc0188d6d1bfa033444989d5005e011c68e8d0916d20dc462180ad01762fc418f889712d6260c6ac87cf09c2229c3a0855d06ae2df44eb800307ea374420f8cdb0b821e0c5038027052e193c2ba8727109e320c0908be51a221e7411186e1171a04646b08ba11ae61b8c26585d3098e16bc2838df50d7e37545918e1b0f3e12d42f34031805e275c001803100e20bf40bd81510e823312038c0cd13aa00bc27088a70e82157400189d70736107c2e089f7004e193c2b786cb14b2196c5b94031805e000c21a89d7073610444d780cd13aa00bc27088a70e8215741ab8003086a275c1cd841f0b82281c01382970aea22ac1f08031080e05f4250838100b900c641184e1114e1a5c56985bf194e1a7458185d11731009637e8d8d114e13843a084f30b860d5c476855d0d96155c1df85c90b8e27dc2f585550e121e2c3c180311b621eb448f8d6680070094001802f00e227444eb812d05120e041828099094227544858059114e041c2e588ec80d7159c3a084f317f21b2c5a540258702000c017807113a2275c096802513b203344ea8e2300d63654485835480d7363445389cf09c21d042798775083e157436585b513ee01cc1af8c1100d501ce0bd86331b5901c601289d5019a000c4ec81451b1a229c35886fd09c213cc4fb877506ae155c1df85c90b8e13242f58b5280bb1ec41aa404b874228d2012c9d7005e03340128003060e0e042b3846507422c5c0618a8308ba27440e984830eae273444d841f083a13843a088cf02361ccc12682730e1216c42db8e090aaa32c2012c9d7004a000c01780cd13ae)) (q (ReplayFast.packedGroup 6 0x38ca0cdc9d312ea01d41c0819b01320cdc10b803a83d3275c20e81411c621b5a0f2c5f70049076601289d70bee235a0dfc02d148106ae62181be833702145ad415193a6224c68e8d091ada30dc18a81508183208c06280c1094d063e41180c50182129a0c1c68506ea332209dc0dd190900666218018811b074c0ec81d1011900564d989d90022005431b80170a2a285c4e88957087a29dc09d8633145618243aa866d13ae25c46d08642827726cc4ec82e113ad018e0118062821b0dbc3ea410795121f0200ccced0032060a038c02500e2275a05bc6091bb901c618381d90742337c32c89d10d62265406580b70eaa180c1c086091bba063c05b830703b20e8466f8ab9168219644e889950d62215c22f84750702032c3aa827104c218945c7836500e233a45938277048a041c09d810c831f274c02e860913aa229c31282cf1c7e2aaa02ac53500aa0c8a0c5c433075d061e3a58a4880a301440114177967e0eda0b8c0f7180e23640fc414d9ad6361a094c9b302ed04261cb85f30dce310c05d40f98172042204ec09d16dd031e6848d1d1ada35640fa814b171a26e40ab84c70b5e059c62e8ba1154204a408140b39a9602766d68b7c801b119400640258046009204ac42101f209d2046cc8f13a101ce011802480cf1d54556404b8742337a013c4650095008e011857513aa019c0118575004e132a033c9d9094e260406289d9132615ac2b785570fa5008e01180c5012a01cc03389d080e705c439f87ab0c49019e32c89d6804f275c0b8818f13a22a1c5e8402380e6019c01389d70742008a039c5730e7e27542968bf880cf1d240138003018a061c4ea852d00ce064c0c6819500e627441c1808d13ae0e84063814d0aea314c2b38c41195a0c4c0c5809d147e016c3cd85d5016505364ea852d0e922fe2046cb250005019e4ea804702e218942968749011a27443d587550aea0e0c656814d13aa000c0138187018a02341c181710c4a1d244e887ab0aea32b46208755133a182433f86ab0a5a01cc2a489d7035621340338d92811b02346548026829b19dc4878538811b061c4ea80270a5a1d2404684db060e0fea046c0c513aa061c0b8802703362a744eb83a1171605344c9895112c2258c12189a9011a195c1e7847d109215246dd85ff0be2243415d8620829b000c0a681e51901066e5928002830f1d2453b89d50a5a2fe2067cced019d03fe3b082811611009e06289d913261a944ea8d7113ae009c31280fe82d301140cd89d117cd03360b3818702d1001e028883705b21c4406687370df219a469d800683c7297c385887301e5066e32c89d6828b17146658144831f18946ab40cf899a35cc4dc80cf18ba05740b38579098d040e5638d6d0205043613b810c830733c40cd8ccb19d904ee0308a7c819b179c5a28cd480ff37740f44075912a20cc5a78b0080930e4445c8e3a808b011402489d91856275a024c04500fe27541be804901821a7c4ca8a671b1e260409d8933060e047a022c9d7162e01240c789d70be217f4339807f13aa030434f89951b1e2604699862500ea1fdc09581830302194405684d9008a078a03ac18f00ea01244ca869f00fe01445b3880b0ec201846ce80cd0605063e0c78b1713ad063e024818f041e32fa0c7c07f13aa26046c78049132a1a7c1be80510c1203044eb81ef0fee0dbc0048755108e063c1ab899110ae37743368aad0dca2b34385886d101107be02489950d3e01fc4ea89811b1e12e41be80c1143a047a0f1c8e911c21dec2c8407593ae01fc0048074831f1c943178631095104c64e988930f7207d455081ee80ff274c02480c100a201fc3048519060e180c1c0805d0eaa189416783891c7e01846e389d5114e275c555819517722c5a040c86d0e1501fe4e9804900a2276434f87550c4a288c4ca8609126a14641c48aad0e1e129403086790702371c4ea8857177204c44c08d8d06ae1b944c88c7313ca14944b9404993a2063c131804913a202044eb404993a2012400489d6809301443b9818f1c6e1a9431289d103c603044e9825505462cf41df89d5130225a42928a9110260844100830708f6012403f420193a624d43ca86bd10a213bc308404993a624d427b838d059201220c7c18f13a200244eb418f93b227544e98d8d00a22744060877305020e0404c87bf031e1dcc31289d513a6363449a89810d4a1d742798bc108622c4454885250a3a16f440982c9091d063e6028290808b060c1ec85251632235c0224049959a235402487610d9d040e0de818f0205043e04c810e83c335644ea89490d462e8427e8bb503c1040e6b68d5913aa2a84315810319e907ee112893e837b35642d28ac71ab22754550862b037a179a0f9c4df0cee29e40f941f99a9600820f9c4df05a907a62aa88210fb613bc0f441eb85f60e620a7cd5b029e2b2a0f3cd3f06c21a8a0e4c4df0a1d05c60e489d5018a27640b8862501fd07260f381c913ad079e68c89d503ce06040c18a6882e327644c0817083cf27640628003138a1a940dd4171818a27644c98e0702e1031e1d08ba2818b009406289d5018d06fe0f3801919dd04c6417882d18e5009e001801303d6000c01381be8033006409841ef974233b40f74027804e000a0e7c14b1ae62a845c68b23019e1ff40f081cf1bc20fd44eb41ef9ae62c8c28281e0839f) (ReplayFast.packedGroup 6 0x11c01989d281eb1d7c2ad40ef8cb2275a073c4f5088218fc29c403782d2008a013c48b1165003e00a8573004e27444d9803703a603bc5768a0913ae003c2fb88d701cd03be00a8e2313a900de00a802713a226cc2b98e2d00662754414849913ae11b409680ef13ae09c401389d1006e00541d380f5027e08e40a38e2301720e0404c810f045602542398acf0d5e0fdc1e640f5804e27444eb80151c46039a077c6f307e6388c4e8800f0172026417f80fa81cf04b400780ab09420ab469a40ab817214d468a4033804e274432c89d6804f0054028857313ae09c4013882b025a17dc01b86b1136638b4094800f01720e0404c84a114ea235c68a810f012a039c15685351ba604fc09282190155009e091802713ae00544ca8573017226cc57686b101de09840bd8bbf03aa075c4ea88290f3212e422785110f62107c20d8ad31642225407a8015136615cc59088bf112a25f44bc80470d622bb44ca830509422d6464280590222139411787d70fb2026c41f88430fca35ec01987e31286180443740f5938e03d408a851b020e0004090869081df15cc00a89b301dd048e00a89b3118200542b98db913a9041e09d8b5881df1ac43aa872e81cf15cc00a89b307622752013c01500e21ac42b989b30eaa1cba00ac9d7002a221407389d90ae6009c54189d10eaa087a00ac7b101ce27642b989d5008e225408381d303a227444eb83a10922120c00a845309e623043ab8769139226ac07788c10906274444a851b0a6e37744f48bed04ba0efc3c081a881df045430082930db200cc2dc8558802b374402880e713b2275c1d084910906118408381d118ae27440ed81dd03a62754006804701de0eb46f087b100e2320c5f88489188602ec5be80b90c0627ec07b8af1112e2a4c08c8be502a203d408a8ab718260052090cd9f09b21f943ec411582fe273207ac0b905fe0e0420b80f501ba14d41568c8481eb27f404d82930ec203d45ac82ad07a1041e54189d681df275408389d90ae6011c3ca88b901ce07444e889d704e20e8423080ef092227342a1847506660cbc20a8b271b55041e54189d681df27443ca88b90f620ec44338863135626c43fd87390e9a18946d040e7860e276206bc6cb13b1033e0b485dc814302644738d3480eb0734125405784c2061a00ccac7003100f63378acd0c8218fc57140159ab235b44498d09139a011c13e8ad31a3a03d42f38ac7037a20f4067400d80ae11b4012803d13b205a403889d7083a00341d08a0300ea305c5008a3508aa00544e8875516e501d601e89d905c2275a02bc03d13b2275c1708025007a27640b489d7074209d423e800d00e2015c0b98c1714022e5400a81d3134215cc2c9891c807b275c20e807500ae035c03a89b313aa015c076803d08da028409040d793a21d544d9899513ce1ac407740d1936631d4173808e812b056c0ac8c7a811f36340474075812a28b44eb875500e226cc20e8a030e51015e02b882913a9015e0738057041a01d441489d480eb276403889d5104e281c44387550129015e06889d91366035c02b89d10d62265425c882913a900fe3b0875d007d015e06b80d113aa00f64ec8381004a17dc08a89b3105203b424c8075020e1aec35c826b013202e415f8b4d00ae363446e823113a613142c78bef090604d419b8bd504120d44614803d0361015e4ec8829070200942fb8115136603b424c8075020e2d3413586cb07ae0edc09a820900ae2f6c091405780ae184a083c6bb0d72280401280b900ae0afc3c081070d960f5c1db81d9025e14d464b8462822b27644d98001022a275441484990d721aec365819b08a226840008a07169e0c1423e89d7057e0e8c14e87e70572274c10187c909a1066e00080250d4a1ae435d86cb033637ac091419b804a09ac02b8c6b13ad048e3db807713a504564ea89d9136620a403a40d781a22764236811513aa20a44c080a101a2276408a81208143275c01281410bee015c135841d01320e0405c89d913661d843ae8acb14521bc41e88b390c2607fc06c80d70142392c01240a1940202840cc8b330152120c22786d6824326cc5e7823e822b034442389d881df048405388dd169e2852068c0950c120c1c04a80ef01a228b469c859681df03bc32c89d681df0c1c0738c51090612441d089d681cf074c54189d681a31ac44ca8c50812b274423d81d11866275a044c173017e2baa03ac1d303a2126202bc38113ae01d401281d9005a0e8c1d28a3b15d6018420e814104d600e40cc80570c52102c51b81a30cf6204202bc07503b200b401289d707460e9451d8aeb00c206fc4e9841d028209ac01c8199074227644d983d7074e09c42598af30112338c04c86250cf624d429c866b0ec2182c0808229090611cc23f80571c8a2c9c0918975078902260ce89d480eb00944eb841d02820f2c077809513b2275c0f489b31ba61ae44ea8317083a363403a86cb070202641eb8089079e039c08a83370676120c46280d081df274c0df80891aaa000c2fb89d701de280446282ac81df275c20e840881a304847224089804a02544ec89d703d226cc6e986b903a6275418b80ed112a11b4135847d01a20a7c07780891166066c012826b012a27644d989d703d2275418b80ed1ba6074c44a846d08fa0224459829f083a0794500803b042a085c0908bab06fa)))) (q (q (ReplayFast.packedGroup 6 0x275401180b90229000e01189d5019e17741d381bb19ae01440c980b90702274c49a8d0b042a0c2c18487070fa606c43f980b70182049410b816f02be1494409815d0006018404488d713ad000e0ff85ff11ee1844188850911a20e4c00180f3043206342a28a910e42065210cc9d313aa060468585dd07a6084403c421793a627540c081351bd6274a10ac9d5019e0e044458022832b1c5c29c400393aa274c49a8191032a142c1668783067a1f143e1800283ff030405b89d3126a0bd40ff80f393aa03ca0ffc0510cce1c54335415d93aa0e044e98051126a13dc3ae89c30b7a184415c88f7066e199c438867d0429055e09a8dea801b00346c840a597e21894052415393a2316420241339c9e352a086c23b03fd03c607880ee802b01cc00a80b9099503265c689b9019203ba001c10d000502560a98133012903f64538e50819f033c01b80fc81df03bc0ae815681472254051421590f621d41e9868710e221e42f14091812227520e1c1dd038503166d180c480cb0e8403289d8841f0114350420d808a09fc4ec41d9808a0762104c60300e500a60918028840701144af89d88403011452141a7808a2cc2067c0cf0045042608481a683f3190c25241ef89de12520f6c0b9004905c65f8817081df03bc2634045808a008a077c5af01de15e2025c0ef0095029605289d8812302444ec41e581222762045c08b13b1002600489d880d701ac4ec405580aa276200ec01d13b1006e00d89d881eb03d44ec401581de0052068c0d113b106164ec89b30eaa1ac44ac80a70309023e04789d883bb26544ec409d813a27620e1c1c313b10576077815c83b70c8c4ec41d9848627620ebcd4113b1075667089d883a330944ec41bf9b9e276201ac03513b106f6077845c836f153c4ec41b1889227620d4c8cb13b1068e5f789d8833b2bf44ec419b8a8e27620cbcd9913b1064e5a089d8831f0d6c4ec418b86ae27620c3c0ef05e106066c689d882ff13fc4ec417b998a27620b9c0ef127105a658889d882b703bc3a24159943e27620a3c84713b104ee0778490826b1dcc4ec412f8f2e2762094c6a913b104964c489d8824723744ec412192f2276208ac4a713b1043e4be89d8820f263c4ec40ff929a276206ac6bb13b1032e41489d8818326a44ec40b7935e2762059ca8d13b102be46f89d8815b1ae44ec404b80962762052c4470165025e50084288123002401a408b801200d2040c6390ce1018e250835c8013275c04580630012274a031c06300d601f42bf88ca80fb022c0e5806b13ae032c012804500c60a0400489d300fa0e046e98c010bf614d44f08081143a0e8c156408b93a22e94035c0cb004a01ac2fb8bd9024d01ae03589d30116275c03180ef004a2744048876d09e6128a048c8470136032c3428381111628742e68b2f070227444ca87550c12377431280cb091e0014048406b8c4a018c4eb818f011637940658025008a011c342800915b60df44e88847143a26543aa860901361fdc5568479033e01ac03080050646283412880a480d7041c035408b8d6227444eb800913a601f66c6807c810317dc093407d8e3a318a031c9b300c622b438687250e3602b40f6868480c71c9438d807d13a602bc392871b0e1a2a344eb8063010201f44e98727167a1e2c1c0808b13a624d43b180c510562fcc134408b804a05ec065882b108e026c55281b30b990206012882b108e2c2411383d3159a0a6452f8d9516be2c2a031c07d13a603044eb893513661c9438d870d135226bc031849f03da02040ca87830f160e0471d80d5011613dc29c8611116e37cc385408b93661c34392871b03da0d6402e8005151a0242040c71b00fa274c49a8725093e2a343938b3d018236341e9808b0702030438d807d13a624d4392849f07a626cc386806303da1c9c59e8a8d01020d5438d807d13a624d4392849f07a626cc386806303da2a344a58bd90612049c04b40ad815a000a057c93517ba13bc24a89d110560092056c02513662eb2048c261008a2d045ec8309024e27445848a1100c20c8c506810b01b2094412388b2811724c44a24081956a095c2188b0901fe01841de407d93661c9438d8047004a01f40358383190e006c0408193032e022c4eb40819366011c64387250e362a344eb80811296253c50e8009064a1fdc6b440819366032c58a8025188e22b4048867713ae0e0c4d489af01021c6c546825700122c22040c3d30f0630b46f180808117123c0454097816e2742048c04700fa01ac4eb89b3190e0e0c01287250e3614e40308a1d1b8e1fdc5f089d080fb011c03e80248117032c20b849f0ce617fc21e87f70a7219bc1298061015e025c069808a80fb26cc06583d7015a06040c58685115a1c9438d870d151a259c4eb84d900120e9400987f713a20dec6e689950c1201f40cf406b808e03bc4eb800913a21db403589950d62128c2ab80c513662b6c50e83250fee0242083c9d7008e18942be84f10af627d4004802513ae27441be81b7111628743fb40558c4a1d7427b892f126a1d4c33487a90dfa24c41ab84f31b1a10c43658b11178214844ee86410c7e0f4c2aa87830f161f5444f8c1d103900764ea837d06b22c544e0825a8037007400d80b900a903ee03880fa81df009407780b9099503be07789d10eaa01c435889b301f715cc397403380e6) (q (ReplayFast.packedGroup 6 0x1963128bdd1a5e2e0a02ec15f02ea1604195405b96de011a02ac0b5172d013e58e80828097079c4ea403d8dce304c46c893c802b005432c89d68067054c011402d98862fc44e887551906071409987f8802b27440388073060e082401689d5002a0e04445402d805a0e844eb402d80e626dc01e89d500660c1c05f8d97115a18942b9820913a218243aa813b0906012c027866d005a2f2a025c3070096275a027c9d10eaa074c046821f1bba18fc320888917c500f603989b7007a00cc4ea403d80e201cc4db862506fa08244e88609060e1d544eb83a102e6013c0c38c9d01f60acc444887f0079013e4e883a102e6086c09d403f8eba18946e58009004a0154498803f0cf6190c04b812900022f0201bc05b141900763128c0702f210fc04e400d804a033c6858135153202e41858499001614ac00e88130f02099401b400b8c4a342c006873d031600940678a9906160e0c05c80a300161e0c28587a10d8a21b40f1400b86120a8c09a83d30b2a013c36283a711ae186c3f983d70f02002c024404f8c4a011c0c881f30256055403380488027004c2c7404993ae00942978adb13a20c24182819306fa025400d8c4700920edc0728e128093311c1b680b906ee274406181cd074a295411e8183016211cc06f822d06860d1c4804043886a173201cc795126a00e44e880af03022e74012806109ea035c0218c071056198c02440398c22275c1d380af03022e7401c404991561fe2021c3bf01722df46a58bf1179e229c455852300f21fe460c809b0ec2044408240398072301c01288a717b6024c45580d70a4601e42d48c1880732df45ce8d4b17e210744538bdb01260354291807910a206da018c031004a275c0a0841d04d6021c1e681e9019a06d433d80a90c4a00fc1e880b90702013a018c04308fa034401289d70282107413581810f2a24d45ce8553074e0e941cd806507721f4c51d81bf01e6043c2288085076e0f5c04480390c4a0efc03081990062069405b840b0e8e0b8c02480a300b9010e4eb841d0282009413589350086275c20e8b9d0aa639141d38408808703cc04383c7078a02141d388d7073605fc044803919ba010c0cc40d193ae107460840cd804a275c079841d028209ac0688025010a033450040d181d20662066c0d1004a02e45ec405d909a2f7c434854900ba123c222891f1b7501fe6e889d70ffa206406680ee802b274c312807f002a275a03fc0cb0302061200ac3a108ca274c3d888950c121d5449a8625002a03c40de8173059e12942418c9d0c8201fa086c93503dd00866b68019158e35cc6a281ab16460d3c66340199886008400c40fd8b4a0a12079c14104d62f2422b4087810e0432078c465060e056a076c14b15760a12064cd6d13a62cb409c8d730299020e5f28022807f13dc3ae8538804735b468e869b0206052c064400b8eba2f04107400380462754005800301960c2c1c0888a800727542968003001600344ea818b1a1617744e9803f010617bc5ed81d08107204c39e8625054627542ca86c903c6227c649405d8a9204f42778805039100fe4ea802302de05d405c803f0ec21d543ae89d1070202640808111006d00fe00585dd0ad6080201bc8ab01f9003605b875f0405002e01180370172132a001c023000600dc05c84ca80072754001830b0046032c1c0888a800f2314528400393aa342c0018007149e2fec10881470702064c6e083df07ca255a003c9d51a1600fc292881313a601744eb89d50a4a342c0018007004602e407680b7013607f4005800307361074501400b8016274c028893509ee2e7c2de88fb0c21002e041806100161d8408281110019020e4ea80cf13a6014449a861110a20c4428488d1072615143aa8a1080bb27540af816f0302177403c403f93a627540c08156801b229c60c400b808a177439f8732800f23e447887d28007001c0018633081210744eb400793aa04940018023019e02e44e98d0b00ba275409280ed018202dc4e9818100a224d4057800713ae107405789d50006008c06780b913a6102457a83d917b22802003c00709ee1d745e08b9f041a23bc1a58a6315de16dc2de8560800f275409280ed018202dc00389d5015e274c0c08d0b031a37aa003c051180e2df45b7800b038e37444eb80af008a275409280030046033c05c89d3030224d46f0800d1ab2320c4498d1d1ada335c1c08bd9032634242678983007e274c4498d1d008a320c0288c0716fa2dbc0058d09099e260c6b68dd113aa03b406080b7126a342c6ac8bfb010603cc292881310f221c443a815d06422f940fa8151171a26e4078802313a2001c45384e10d2d03ce4e980af13aa06046f5403f9afe1ee45c6803f0eaa31cc5088aad07b2018450081db0112283408583b7107a04dc4dc80ef02ce31745d08aa103ea2f94723822103f500fe6e88d5913a6224c68e8045190601446038b6f0016342426789830f722e344eb89d501da030405b8d0b13a20c845f281f515422e8462e881901de059c6f78df10106245c472840308020fac29583d1102600fc07984a480bb1f4c66b838100ba275407680c10302342c0ab8525102606040ab816f114e22ac27081d918321a5c3a7831d025d017602e88c50daa10220c6c05113a624d43ca850d13aa0e5435e885310c6219c54d87fa82bb01443aa8d4e824b) (ReplayFast.packedGroup 6 0x4c00789d7025a17dc01e8013001e275c0968011004100f651d8d9b1a6a1a142e681b30026009449d80dd0699009e0098025007a010431989e10e4a18bc39186310426275401280130162072c130804501e604dc4eb853d004d01060098025007a20ac37489d3092e004a01ec07d13a900be0078d90805b0e2427a80ca804335f4012401393aa004c004401b83d6009200cc9d3085a0bba009c019004a003c00d89d313ae2a641828309002500664ea801b13a6011c603805d16fa016c00c89d10162320c62b802d014a00f200dc05d16fa27440588c57003601446218021152603dc5f88741191e15bc2b589d713a21d5405881470cba24d4304810d01960b2a010c02513ae1d044e88c830032304c02e801b017202c40a38c8f0ade15ac074810d0196026c225802f0216014c0218104803727544e880b10eaa1fe42b5856f009e01b200cc9d7004a0174007804113a60e0c4ea801b13a202c40a3885700be1d5405c8a99016e0c1400c80130042021403783a71c8a115a010c025001e2a64182841d002609ac715808500de1bd44594019804a275462b805d16fa39340848c830082274c02d846f05da2f941f788831ab2347c1bf80ed001e36444e880b1028e02e405b8dd1171a311c4548e0b1a122a6402387550c12377402f862511b2301c1c180a50032012c5d0807f00420c9c33786730cee1fe42c38a6a80bf00944ea80470c4a27443aa80b90162051c05f8201016e34cc04b80e9019a02bc0fe83bf02b206846f68478808327540208003001e028a020c05f13aa010402789d101621d543fc856b00db18944e887550162051c304810d126a053406584a5033e24a43c1863b1b61017e02089d102c2057c0b28c72809f003c66b80248083017c0b5841d1ba21024012805d00be050420e826b037202e41c0804119a633fa020c025001e017402f8b5f11ae02145be8e4d188602ec4ea804713a219740a380b100820e9c5ad8d1d1126315c0848c831a12133c4c18de11ab23644036846d03e204ac636804e80db009402e805f16be235c1c080b91a5201b4037807b01ca27f203dc025001e30d2020c02502d610740a0826b06d20444020842901f206d415282df02260f2c1e2846d1a65017e4ea8c43008e320c02e8b7d1c9a02ec5f880f7023235641768be50d3600944e88755028e02c408689d50c4a011c68e8d5900ba003c6c887410ff22dcc6e885890ad615bc065802f022e3424449814d1bd62b1c39d8ced0bce017c0a54073804a003c66b405f804a003c1c080b9023e1a14072807a808706b4021405d93a21d5c05885670ff1003e00789d6806f049c012400f804a003c01b80d500be274c4ea80090ae602e423180611bbe005201bc9d5001218940398bc2801f2754004862500e62f0c01281d3006e02d405984830116017c4e9809f0716003c08789d500e60274066811d02ea0624312800900ba27442b98895020e1e0415f877b024a09c404a888f11ea23dc19b80c30e1e30a41888425068900de012808b00be274c1c5810f019a000406789d500121894039809d00ba27442b98e450bee02e400a8761171200dc07180db02ed027e06689d50f261dea045c08b13a9017e4ea8573014e009404f860500e618944ea8009013a01744e8805f077a0184049c009029a04cc049409f804a003c49a8625173e01cc4ea8009013a01744e8805f01ea15cc1de80610f62027c03989d5013a15cc060811d01fe0334078409f820e0094007870f0c4a2e7c04e807309f219e433580610779017e039862513aa002404e805d13a215cc04f87bb00bd027e039862513aa002404e805d13a215cc698809f01a9039e46c8c43190602941e440d1828a05f2067c0cf13a9003e00789d3008e2752007c00f004901ee03d8b7913f9029e0398128813f027406687ae80bf1d8414480e70e59017605880a700ba256404f40158e821894068400d802a24d402386250dd218243aa805f004a02e41c1822103b617844458359060a038406c83091b3a004c109800d1165028e00a8935008e189401289d103ba17843f786090eaa0e24167837d1bba1fac05c8e3b01462aaa045c015011500fe00a803e81230054048401d802a00720acc0150019002e00a800a809300540244039802a00e2018c0150061055e00a855280fb005403e89d88037005400d4155802a063a004c0150011053600a818081eb005407a414b802a073a057c015015d01ae00a806a829300540f240a5802a0292047c015011d051e00a81dc818f00540634131802a04c209ec01503c104ee00a81c2823f005408f89d8813f005404f40a7802a029a08ec015023904e600a81da826f00542514135802a075a099c01503a904be00a81d0825700547144035802a00d2094c0150351049600a81a2805300540144123802a0672090c0150fa5045600a819a822300540cb410f802a064a083c015031503fe00a849881f700540bd40f3802a05a2078c01502b103be00a891081d300540a340d7802a04d206ac01501ad034600a8128819b005409140cb802a387a060c015024102fe00a8d0a816f005408a40b5802a041a059c01501fd02c600a85e0815b005406a40a9802a2e7204ec0150195025e00a8932811b00544644087802a0302041c015016d01e600a80b280e700542974071802a02b2033c14913a9))) (q (q (ReplayFast.packedGroup 5 0x34d42e681b31395001e012800f13ae107400f80070702222a00fc9d71bc2006c012800f002e00bc001801300320004006800518b2183460384ad1c922f9408d8d590bee236401f8009003a02e466b815317b234240fa8ac7038203f45008131027a35b459680a902ae00c41e480391c8900163128079003e1d540a380050c120904133401f803e275c015c00f0026009405c8bd90bee04b469a8c8500b21a1406e834c803f003c006802f0002004c00c8025180e12b46c0801f0bee35b43aa89d71ba202e466b838117b2356401b8c83003a046444b8be503ea1ba4508814b16fa018401381c1044208940b880890075007e0068935003e003c0008025002602e41c08bd90ec602844eb4027801a004c012806109ee0ef200fc01f001a1fbc3aa8ad70152020c04385410f2a0014304813b0a3e129445a80c10e15007e00680a90eaa051c03c8083010e1e540028609005a14ec43086dd094a048445a836b0e15006e36d80128033310c001c0010005005e0008d1c801b274c000c00f000227540358034801702b42bb400180260094007800b140a0e0c00083e1188e039402a80208003004c012800b002e15ac2b7858713ae18944ea802b1156000400f82710036162c502828d0bee003400982810ec2074c10e80490e610036013814d004a004c1c180770c260abc0068019047900ae236812e804f004c012838300ea08141db80e31c25007e06b89d5017e04ba00dc00f004a03ac62340178026002c3b0828100290036012838306ca0d0400d400b801e009400980b901321bc40728c46800b27544eb8625000a10f401e847900c2007c21b842d001e00941c081ed06b2024409c80e1001e009400981ed06b20db41bb8609077a01dc0a78139044209ec06c80b9047a060c5188d3d08e6037c105834716d9001601280130bee18940a4800f004a004c01e801f06fa026404a80b900ee002c002811f0b9a0e3c3428375001a01040158e1301a6088406c80e118d500160128013001602e4002821d00d21bfc012800f0026009c07783a7007a03ec1be8609002e0a84159880700c60034337847d11520bac339863f0c821872020c013004a09c446b84a114aa08f45188074800b0094009802701de02bc01e80b100ae1cbc03b837d0c12001429c866f03420abc0798c38800b004c012802701de02bc01e80b100ae1cbc07d80b90c1219cc566863f0c82001459c8de5022205540d788a903ed002e01280b906fa069c08f85cd118a002a00fc0250026274c49a8609028e0b3c28c8389021a189403083d3094a0e0405c83bd000a1e2c33d81390426089429a813f003e267c0b1403d804a) (ReplayFast.packedGroup 4 0x2f9400880051ab207d45be89351ba204640a88b8d11b2000c6848d6d014a05c456380230382040c6f08d731742120403f806501922c8c1e482cf0bcd002601589d6800f00244ea400393aa0034009802513ae05346f78df10802100c0048005015602e41c080990a6a04e40808003126a01843b08831000d001600689d5001205340018005001d00464ea8009002a01c40088a850ec2000c00689d5004e024a00ac9d500222a140018157015200a404680af170d00464ea800d0c4a000c00a856f0266023a007c6250245002e05880031491001e0068625026637aa002c00d0eba13dc00584f3077e003449a86250c0a020408a400393aa275c01580010032000c00b800f004a00bc002800717e2122405d8e490012320c5f2813502a61b8408c8dd1180e039c67880d100ce2e3466b802f00023424596814300962e8403f8d59040d001e0098007179e320a003c01b00260094007802f0002006400289d7003e301c2568e491ab2374462c860d000e35fc6c08ac510d621ec5f2811b002205b458f80bd1bc234245478009003a00ca008c0010032006c007800518b218344eb801f180e12b47248be50236001c6c08d7f10f621ac5628021001e009400c8001005e275c6e8801105a6077c6f08009003a2a3c54980c6803f004c0128d9502d6)) (q (ReplayFast.packedGroup 2 0x9401789d51ba2001c6418009180e12b400e811900e6004444b8be502a22e340018d091ada24d41c080991ab207d4002800f001a1894304800b0eaa07e2007c153004607040818de11ae62e8424080c500fe0194044804d19ed001600b8013000200bc00c89d5001a01cc0038c830012301c256801d112e) (ReplayFast.packedGroup 0 0x32000400b8013001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x490000020000800a0002000000004000800089004000020000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x490000020000800a0002000000004000800089004000020000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x490000020000800a0002000000004000800089004000020000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 74, 84, 87, 91, 107, 122, 157, 173, 175, 187, 205, 228, 231, 234] 0x490000020000800a0002000000004000800089004000020000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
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
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j14.mp hpred)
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
