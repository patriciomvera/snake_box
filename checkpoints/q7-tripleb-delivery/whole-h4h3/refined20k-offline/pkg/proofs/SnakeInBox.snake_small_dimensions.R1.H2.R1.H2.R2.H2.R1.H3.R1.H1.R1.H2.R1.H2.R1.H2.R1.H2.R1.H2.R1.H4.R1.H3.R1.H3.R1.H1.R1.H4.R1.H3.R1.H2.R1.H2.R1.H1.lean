import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x15687c)) (leaf 0x1de2bc5382f)) (.fork (leaf 0x1ae17c2c857) (leaf 0x1b235c2c857))) (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1b634c6589b)) (.fork (leaf 0xf21d439865) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x19631c61883)) (.fork (leaf 0x1ca1d432845) (leaf 0x12581a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1e638c59873)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x1ba1742681d) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee39c63867)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1b635469893)) (.fork (leaf 0xfa1b43582d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x6a054)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x10c159) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1e639c728e3)) (.fork (leaf 0x1021e434839) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1d636c6588b)) (.fork (leaf 0xd219c32829) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1be2844f81f) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xd619431823) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1ee3646b897)) (.fork (leaf 0x1021c437869) (leaf 0x1308b0))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x14227c1081f)) (.fork (leaf 0x1762b45582b) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 61 0 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 46 [38, 14, 110] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(bitC h 43 0 5 (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x63e)) (leaf 0x1822c4578a9)) (.fork (leaf 0xb215c2a849) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xee1cc33857) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ce35c648c7)) (.fork (leaf 0xde19c31827) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1722644a889) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1722dc5a839)) (.fork (leaf 0xfe17c2b81f) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1de3ac6586b)) (.fork (leaf 0x15224444809) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1b235462895)) (.fork (leaf 0xfe1bc35867) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xc214426849) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15229c52889) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ea2e45a895)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1e63ac71863)) (.fork (leaf 0xf61cc2d83b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d61ec3686b) (leaf 0x12a824))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1822844f899) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xea1b434865) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fe3bc758af)) (.fork (leaf 0x14224446889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61ec3b873) (leaf 0x106e06262))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x20230440841)) (.fork (leaf 0x17a2c45682d) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(finish h)⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 90 [92, 74, 122] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x18ff1862e)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xf21dc39867) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1aa334648c5)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xbe16c2b84f) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1de3b4758e3)) (.fork (leaf 0x2022043c841) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e635c69893)) (.fork (leaf 0x1da1b43284d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xc214427849) (leaf 0x11620c05803)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1e62dc59893)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1e6394718a3)) (.fork (leaf 0xfe1ec3986b) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1da3746688d)) (.fork (leaf 0xe21a432849) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x112a23)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1c61cc33863) (leaf 0xcf597242))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1be35c4b857)) (.fork (leaf 0xf61d439853) (leaf 0x103e00260))) (.fork (.fork (leaf 0xea15429815) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1d62bc5582b) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(prev h 63 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e22c4568a9)) (.fork (leaf 0x1b21642b849) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1ee1dc33857) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d234464889)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xc758730c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x13623c45883) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xde19c2782f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xb615429813) (leaf 0xbe15c0f817)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0xc21742a81d) (leaf 0x11b806))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1d239c718a7)) (.fork (leaf 0x10a17b) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e234466851)) (.fork (leaf 0x1d61ec3582b) (leaf 0x12b826))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x7)) (.fork (leaf 0x1c629451883) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1ca1a432825) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x13625449883) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1be3746d89b)) (.fork (leaf 0x1e61cc29833) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xbe16c2784b)) (.fork (leaf 0x1de2c4578ab) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 88 [86, 84, 120] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x15787e)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0x1ae1642b817) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1ea1d439865) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1aa324628c3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16e27c4c897) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xc217c2d857) (leaf 0x11d80a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1d239c64869)) (.fork (leaf 0x2022043f841) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b635c698c3)) (.fork (leaf 0xe21b42682d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x2402803004003004)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1762dc598a3)) (.fork (leaf 0x1b61742d84b) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1d6394718c3)) (.fork (leaf 0xfa1ec3983b) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1da374668c5)) (.fork (leaf 0xf21a433849) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xd619c31843) (leaf 0xcd593242))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1da3ac6686d)) (.fork (leaf 0x15e2444788b) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1ae34c4b857)) (.fork (leaf 0xf61dc3a873) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xba15429845) (leaf 0xee19c1b827)) (.fork (leaf 0x1762bc5588b) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 62 0 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1822c457831)) (.fork (leaf 0xc21642b849) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xfe1dc33857) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1131c7)) (.fork (leaf 0x1ce1bc33847) (leaf 0x12789e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x17627c4d893) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x17a2ec5589b)) (.fork (leaf 0x10aa13) (leaf 0x11f88e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1922a444809) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xde1ac2782f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xae15429813) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1622a452889) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ea2d452895)) (.fork (leaf 0xba16c2a81d) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x10117b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1a233464851)) (.fork (leaf 0x1d61bc3584b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x2023fc70881)) (.fork (leaf 0x1822844f821) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xea1a432825) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x2023c4778ed)) (.fork (leaf 0x1a228448889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1b235464859)) (.fork (leaf 0x1e61ec39863) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xbe15c27847)) (.fork (leaf 0x1da2f45682d) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 93 [94, 85, 77] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 90 [82, 74, 122] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(bitC h 60 0 0 (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2b9)) (leaf 0x1822c4578ad)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf21dc33837) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x388390660c818a30842044)) (.fork (leaf 0x1ce1bc34867) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x10d197) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1822e45b8b5)) (.fork (leaf 0xfe17c2d81f) (leaf 0x11e88c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1da3ac6586b)) (.fork (leaf 0x14624c41803) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b2354698c5)) (.fork (leaf 0xe21bc3584f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x12222408809)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x17a2e45a8a5)) (.fork (leaf 0x1b616c2981b) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1e639c718c3)) (.fork (leaf 0xfe1ec3583b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1d21a432849) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x10ea1b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1822fc5d89f)) (.fork (leaf 0xda19431845) (leaf 0xd159b244))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1e23bc758e7)) (.fork (leaf 0x12223c46889) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1c23646b8d5)) (.fork (leaf 0xea1cc29833) (leaf 0x105603262))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xee1cc1b833)) (.fork (leaf 0x15a2ac5288d) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(start h 4 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0xc21642a819) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x2023846f8d1)) (.fork (leaf 0x1021e43b839) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1d636c668cb)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xce19431823) (leaf 0x120890))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1be3646b897)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1762b4558a3) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0x1ba1742a84d) (leaf 0xb956b236))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ee39c71867)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe21b43582d) (leaf 0xf15db256))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x5a034)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x2023045e8b9)) (.fork (leaf 0xda19422825) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1a62cc49883) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xbe16c2b853)) (.fork (leaf 0x1de2bc5582f) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1887092ac)) (leaf 0x1de2fc5782f)) (.fork (leaf 0xee1642b817) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1b634c4d85b)) (.fork (leaf 0xfa1d439855) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ca19422825) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x10815d) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1d239c728c9)) (.fork (leaf 0x2022043f879) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e6354698c3)) (.fork (leaf 0xe21b43284d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2102202402803004)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x16a2cc51833)) (.fork (leaf 0xf61742d853) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1ce394718a3)) (.fork (leaf 0xfa1ec3986b) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1da344668c5)) (.fork (leaf 0xe21a433849) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x13e26c4781f) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xe619431823) (leaf 0x121812))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x10f18d) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1b235c4b857)) (.fork (leaf 0x1021c437831) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x15a29416825)) (.fork (leaf 0x1762bc558a3) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 61 6 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 89 [90, 81, 25] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1622bc54831)) (.fork (leaf 0xb215c2a819) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1ee1dc39867) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ae31c61847)) (.fork (leaf 0xee1bc33827) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1b22e44c889) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1722d44c839)) (.fork (leaf 0xfe17c2781f) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1d638c6586b)) (.fork (leaf 0x15226444809) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ea3544a855)) (.fork (leaf 0xde1ac3382f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xae15429843) (leaf 0xda1341680d)) (.fork (leaf 0x1722a453889) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ea2f45a8a5)) (.fork (leaf 0xba16c2a84d) (leaf 0xb4561234))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1da39471865)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1c2344668c9)) (.fork (leaf 0x1d61b43582b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xde14427847) (leaf 0x2023fc778df)) (.fork (leaf 0x14227c4c821) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1ca1b434865) (leaf 0x123896))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1a224446889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1c23646a899)) (.fork (leaf 0x1e61dc39853) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xda19426845)) (.fork (leaf 0x1da2c45682d) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 90 [94, 82, 122] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2b5)) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x820c416829) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xf21dc39837) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1ca354668c5)) (.fork (leaf 0xde1a433847) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16e27c4b817) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xfe17c2d84f) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1da3ac718ab)) (.fork (leaf 0x14622c41803) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e636c69893)) (.fork (leaf 0x1da1b42682d) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x14620c11803)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1e62ec59893)) (.fork (leaf 0x1b616c2984b) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1d639c718c3)) (.fork (leaf 0xfe1ec3983b) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ba3344684d)) (.fork (leaf 0xf21a432849) (leaf 0x1298a2))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x2023e4748d9)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xe61ac31823) (leaf 0x122894))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x10e1ed)) (.fork (leaf 0x11018f) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1e61ec3a873) (leaf 0x131832))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1622bc1882f)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(start h 2 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x16e2d4598a3)) (.fork (leaf 0x1b21e42c857) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x2023846f8dd)) (.fork (leaf 0x106a0b) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b6334658c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1762cc4d83b)) (.fork (leaf 0xe619c32863) (leaf 0xc8589310))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x15626c45883) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1de1bc3382f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xe615429813) (leaf 0xee15c1b817)) (.fork (leaf 0x15e2b45588b) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xfa1742a84d) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1021f43d85d) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x4e01c)) (.fork (leaf 0x1662ac51883) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xea1b432825) (leaf 0x124898))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ea3cc69873)) (.fork (leaf 0x16626c49883) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ba36c6589b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb215c2a853)) (.fork (leaf 0x1de2c45782f) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x18bf102ae)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0x1ae15c29817) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfa1d432855) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1ca334628c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16e27c4b893) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xc217c2b81f) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f23a4728a9)) (.fork (leaf 0x2022043c871) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1b635c69893)) (.fork (leaf 0xfa1b43282d) (leaf 0x12d82a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xf617c2d84b) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1d639471863)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1da3346288d)) (.fork (leaf 0x1d21a433849) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xe619c31843) (leaf 0xce595242))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x15e27c4788b) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1be35c63897)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1762bc5582b) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 62 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1622bc48831)) (.fork (leaf 0x1b21842c857) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfe1dc2b837) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1b232462889)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ea3545a875)) (.fork (leaf 0x17627c4d88b) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x17a2ec4d83b)) (.fork (leaf 0x1021842e851) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x13623445883) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12f82e))) (.fork (.fork (leaf 0xb615429843) (leaf 0xba1540e815)) (.fork (leaf 0x1d22e454889) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0xfa1742d81d) (leaf 0xb6565234))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1da39452865)) (.fork (leaf 0x104a07) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1c234466851)) (.fork (leaf 0x1d61ac3182b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x5)) (.fork (leaf 0x14e29451883) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xd219422825) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x2023c4768b1)) (.fork (leaf 0x340580a012223846010) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1f23646a859)) (.fork (leaf 0x1e61ec39833) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xee19c2b847)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2bd)) (leaf 0x1e22c4578ad)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfe1dc39867) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ae324638c3)) (.fork (leaf 0xee1bc33863) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13225c4a889) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1722dc5a899)) (.fork (leaf 0xbe15c2781f) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1de3ac718cb)) (.fork (leaf 0x18628c41803) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xe21bc3382f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x15222414809)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0x1b616c2581b) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1e63ac718c3)) (.fork (leaf 0xf61cc3585b) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d61b435863) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x2023f47a8ed)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1822fc5b89f)) (.fork (leaf 0xea19431825) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x16224447889) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1e61d439833) (leaf 0x105e04406))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1722dc1c837)) (.fork (leaf 0x1da2c4568a5) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(start h 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1762d4598a3)) (.fork (leaf 0xf21642a819) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1021e43a859) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1d63346588b)) (.fork (leaf 0xf21a433865) (leaf 0x128820))) (.fork (.fork (leaf 0x10c14b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1be2844f88f) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xe61ac32863) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x19a2b44688b) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x108a0f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1762b45588b) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0x1ba1742a81d) (leaf 0xba56d236))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ce38c53867)) (.fork (leaf 0x1021fc3b86f) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1b6354698c3)) (.fork (leaf 0xda1ac3284d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x6604c)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ca1b432825) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1be36c6589b)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x133836))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xf61cc2d853)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 5 (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1568fc)) (leaf 0x17e2bc4782f)) (.fork (leaf 0x1ae1642b847) (leaf 0x20238440861))) (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1b634c6585b)) (.fork (leaf 0xfa1d439865) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1c634c61883)) (.fork (leaf 0x1ca1d432825) (leaf 0x12589a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1e634c59873)) (.fork (leaf 0x1aa2d44a815) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x17e2dc4b837)) (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ee39c53867)) (.fork (leaf 0x2022043f87d) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b635469853)) (.fork (leaf 0xda1ac2682d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x79072)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1b617c2e85b) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ce394718c3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1d636c6584b)) (.fork (leaf 0x1d21a433865) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xe619431843) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x10e18d) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ee3646b857)) (.fork (leaf 0x1021c437851) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xda19416825)) (.fork (leaf 0x1d62b45588b) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 61 1 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 91 [95, 75, 27] (by decide))⟩,⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e22c4578a9)) (.fork (leaf 0xf21642b855) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ba36c6685d)) (.fork (leaf 0xee1cc33837) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ce1bc33863) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1b22644a889) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1722d454839)) (.fork (leaf 0x1be17c2b81f) (leaf 0xc4581300))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1d638c658ab)) (.fork (leaf 0x19224444809) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ea3746a855)) (.fork (leaf 0xde1ac3384f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xba1340e80d)) (.fork (leaf 0x1622a453889) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17a2d452895)) (.fork (leaf 0xc21742d81d) (leaf 0x11a804))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1d2394718c5)) (.fork (leaf 0xf61ac2d83b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1d61b43584b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1c22844f899) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x17e2ec5789f)) (.fork (leaf 0xda1a432845) (leaf 0x123816))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1de3ac5786f)) (.fork (leaf 0x16224446889) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1c23646b8c9)) (.fork (leaf 0xee1cc29833) (leaf 0x107607262))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xba15426845)) (.fork (leaf 0x1da2c45688d) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2b3)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x820c417811) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xf21dc39857) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ca354648c5)) (.fork (leaf 0xee1bc34867) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xbe16c2b81f) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1da3ac718cb)) (.fork (leaf 0x12622c41803) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e636c698c3)) (.fork (leaf 0xfa1b42682d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xe214427849) (leaf 0x12620c09803)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e62ec598a3)) (.fork (leaf 0xf616c2984b) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1e63ac738e3)) (.fork (leaf 0xfe1ec3985b) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1da3746684d)) (.fork (leaf 0xe21a432829) (leaf 0x129822))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x2023e47b8d9)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x17a2d45683d)) (.fork (leaf 0xe61ac31843) (leaf 0x122814))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x10d18f) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ee35c63857)) (.fork (leaf 0xf61d439833) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1622b41882d)) (.fork (leaf 0x1d62ec558a3) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(start h 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xf21642b819) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1b627c4d81b) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1762cc5583b)) (.fork (leaf 0xd619c32863) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x15623c45883) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1de1bc3384f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xe615429843) (leaf 0x13e25c0f817)) (.fork (leaf 0x1762bc568ab) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0xc21742681d) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1d239c71867)) (.fork (leaf 0x1021f43d875) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1a233448851)) (.fork (leaf 0x1d61ac2582b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x87)) (.fork (leaf 0x1c629c51883) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xea1b432845) (leaf 0x124818))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1ea3cc71873)) (.fork (leaf 0x13625c49883) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ba36c6985b)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xde1ac2784b)) (.fork (leaf 0x1622bc5388f) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1578fe)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0xee15c29817) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xf21d432855) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1aa334628c3)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xc217c2b84f) (leaf 0x11d88a))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1d239c54869)) (.fork (leaf 0x2022043e841) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfa1b43284d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x640a813024043084)) (.fork (leaf 0x1111a5) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1762dc59893)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1d6394718a3)) (.fork (leaf 0xfa1ec3585b) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ba3346284d)) (.fork (leaf 0xf21a433829) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1be27c4b81f) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xd619c31823) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1e23b4668ad)) (.fork (leaf 0x15e27c4888f) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xee1d439833) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x620bc1682b)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 62 1 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e22c457891)) (.fork (leaf 0xc21642b819) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1c237c6d89f)) (.fork (leaf 0xfe1dc33837) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1a232462889)) (.fork (leaf 0x1ce1bc33827) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1b627c4d893) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1021842e859) (leaf 0xc658523e))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x11e23445883) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1de1bc3584f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xde13c1780f)) (.fork (leaf 0x1722c454889) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0xba16c2681d) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1da39462865)) (.fork (leaf 0x102a03) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1c234466891)) (.fork (leaf 0x1d61ec35863) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x2023e470881)) (.fork (leaf 0x1c22844f821) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1ca1d434865) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x2023c4778e9)) (.fork (leaf 0x1a22c448889) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1f23646a899)) (.fork (leaf 0x1e61ec39853) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xde19c27847)) (.fork (leaf 0x1da2b44682d) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2bb)) (leaf 0x1622bc56891)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf21dc2b837) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x10e1c5)) (.fork (leaf 0xee1a433827) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x114197) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xfe17c2b84f) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1da3ac5586b)) (.fork (leaf 0x18624c41803) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b235469895)) (.fork (leaf 0xe21bc3384f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1322240c809)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x17a2e45a895)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1e639c718a3)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1d21a432829) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x110a1f)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1822fc5b8af)) (.fork (leaf 0x1ca1b432863) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1e23bc758af)) (.fork (leaf 0x14224447889) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61d439853) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xf61cc1d833)) (.fork (leaf 0x1da2b4558a5) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(start h 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x16e2d459833)) (.fork (leaf 0x1b21642a849) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x2023846c8d1)) (.fork (leaf 0x1021e43a869) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1b63346588b)) (.fork (leaf 0xe21a433865) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x14227c4d897) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1c619c32863) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1e23b4758ad)) (.fork (leaf 0x19a2444688b) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1be3646b857)) (.fork (leaf 0x10716f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1722dc53897)) (.fork (leaf 0xfa1742a81d) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ce38c63867)) (.fork (leaf 0x1021fc3d86f) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1b435865) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x5d03a)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x202304588a1)) (.fork (leaf 0x1ca1b432845) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ee3cc71873)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1be36c6985b)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xee1cc2b853)) (.fork (leaf 0x1de2fc578a7) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 89 [90, 91, 25] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 91 [92, 83, 75] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x188f0a2ac)) (leaf 0x1de2bc4782f)) (.fork (leaf 0x1ae1dc2c857) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1b632c4d85b)) (.fork (leaf 0xea1cc32855) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x19a324628c3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x10e195) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x16e29c4b837)) (.fork (leaf 0x10915d) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1d239c728a9)) (.fork (leaf 0x2022043f861) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e635469893)) (.fork (leaf 0xe21b43282d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x610a212422843084)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e62d459893)) (.fork (leaf 0x1b61742d853) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1e63ac728e3)) (.fork (leaf 0xfa1ec3985b) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1da3446684d)) (.fork (leaf 0xe21a433829) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1be27c4b88f) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1822f45d8b5)) (.fork (leaf 0xe61ac33863) (leaf 0x121892))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1da3ac668ad)) (.fork (leaf 0x13e2444788b) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1ee35c69857)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xde19c17827)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 61 7 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(bitC h 45 0 4 (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1822c457891)) (.fork (leaf 0x1b21642b855) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x104131) (leaf 0x1ba3546685d)) (.fork (leaf 0xee1cc2b837) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0x1ce1dc37867) (leaf 0x12781e))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x17e2f45d89b)) (.fork (leaf 0x1be17c2781f) (leaf 0x11f80e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1d632c5586b)) (.fork (leaf 0x19226444809) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1bc3584f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1d22a453889) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ea2f45a895)) (.fork (leaf 0xfa1742d855) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ca38c62865)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e2344668c9)) (.fork (leaf 0x1d61ec3786b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14227c48821) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x17e2ec5783f)) (.fork (leaf 0xea1a432845) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xca15426845) (leaf 0x114a27)) (.fork (leaf 0x16228448889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1c23646a859)) (.fork (leaf 0x1e61dc39833) (leaf 0x132834))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xea1942a845)) (.fork (leaf 0x1da2b45282d) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 93 [94, 95, 77] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 90 [94, 74, 122] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x2b7)) (leaf 0x1622bc568a9)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf21dc33857) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1aa33462845)) (.fork (leaf 0xde1a433827) (leaf 0x12689c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xbe16c2781f) (leaf 0x11e80c))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1da3ac7186b)) (.fork (leaf 0x18622c41803) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1e636c69853)) (.fork (leaf 0xe21bc35867) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xc214427811) (leaf 0x18620c21803)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x17a2e45a8b3)) (.fork (leaf 0x1b61ec2d853) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1d639c718a3)) (.fork (leaf 0xfe1ec3585b) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1da3344684d)) (.fork (leaf 0xf21a432829) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1822fc5d8af)) (.fork (leaf 0xea1b432863) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1121ed)) (.fork (leaf 0x11318f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xea1cc31833) (leaf 0x1318b2))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1d62ec5582b) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(start h 3 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 90 [89, 92, 94] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x16e2d459893)) (.fork (leaf 0x1b21642b819) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x2023846f8d9)) (.fork (leaf 0x1021e43b859) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1d6334658c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1762ac4d83b)) (.fork (leaf 0xce19431843) (leaf 0x120810))) (.fork (.fork (leaf 0x10613f) (leaf 0x1e23b4758e5)) (.fork (leaf 0x19626c45883) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfe1bc2782f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x4207c0e81b)) (.fork (leaf 0x1d62bc568ab) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xba1542681d) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1de39c71867)) (.fork (leaf 0x1021f43a85d) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ae354698c3)) (.fork (leaf 0xe21b435865) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x4f01e)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x2023045f8b1)) (.fork (leaf 0x1ca1d436865) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1a626c49883) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ba36c6585b)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xea1cc2a853)) (.fork (leaf 0x15e2ac4782f) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x18c7112ae)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0x1ae1dc2b817) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1ea1d432855) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ca354628c3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ae27c4b893) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xc217c2781f) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1f23a472869)) (.fork (leaf 0x2022043c861) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e635c698c3)) (.fork (leaf 0xda1942682d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e62dc598a3)) (.fork (leaf 0x1b617c2d84b) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1e6394718c3)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1da3346284d)) (.fork (leaf 0x1d21a433829) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1be27c4781f) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1822f45a8ad)) (.fork (leaf 0xe619c31823) (leaf 0xced96242))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1da394668ad)) (.fork (leaf 0x15e27c4780f) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ee37c6b857)) (.fork (leaf 0xf61d439863) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 62 7 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e22c457831)) (.fork (leaf 0xf21642b849) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1be36c6b89f)) (.fork (leaf 0xee19c2b837) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b234464889)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1b627c4d88b) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x17e2ec5589b)) (.fork (leaf 0x1021842c851) (leaf 0xc758723e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x15623445883) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfe1bc3382f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0x1ba1742d81d) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x10817b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e234466891)) (.fork (leaf 0x1d61ec3584b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x85)) (.fork (leaf 0x16629451883) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x17e2dc5783f)) (.fork (leaf 0x1ca1a432845) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x103145) (leaf 0x2023c4748d1)) (.fork (leaf 0x12e25449883) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1b23544c859)) (.fork (leaf 0x1e61cc31833) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xa213c2684b)) (.fork (leaf 0x1622bc558a7) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2bf)) (leaf 0x1622bc56831)) (.fork (leaf 0xc21642b855) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xfe1dc39857) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ce324638c3)) (.fork (leaf 0xde19c31847) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1b22644b889) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1be17c2b84f) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1de3ac7186b)) (.fork (leaf 0x13224444809) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ba3646a895)) (.fork (leaf 0xe21bc2782f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x19222424809)) (.fork (leaf 0x16e2bc53827) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1e63ac718a3)) (.fork (leaf 0xf61cc3583b) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xf61b43584b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xca18c22825) (leaf 0xd259d338))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x1de3ac738af)) (.fork (leaf 0x1a224447889) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1b235c6a899)) (.fork (leaf 0xf61dc39863) (leaf 0x106605262))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1622b45282d) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(start h 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1762d459893)) (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1d639c728e3)) (.fork (leaf 0x1021e434859) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1d636c658c3)) (.fork (leaf 0xd219c32849) (leaf 0x1288a0))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x14227c4781f) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xd619431843) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1da3ac728cd)) (.fork (leaf 0x19a2b44888d) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1b235c63857)) (.fork (leaf 0x1021c43786d) (leaf 0x130830))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xf616c1d81b)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ee2e45b837)) (.fork (leaf 0xfa1742681d) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1021fc3783f) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xda1ac3282d) (leaf 0x12c828))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x6704e)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1c631461883)) (.fork (leaf 0xea19422825) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1e638c69873)) (.fork (leaf 0x16a25449815) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10c611266))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x1b23542c855)) (.fork (leaf 0x15e29c4782f) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 91 [92, 123, 27] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14fc168c537178e14c214dc3a705350b3e4ca8735141108e64ca8238805b00b45ba42cd926a0392165c993126a282a164cb7b11c2213445f42c7926e297455542c594ae295407242c186fa2dfa15dca3105750afe6e28dda853f12d414f425991d61c34428825884ab2ccc12a42bd84f62dea15dc8f516cd0ae67e481111f950ade5eb827a856b3cac2138f2c85671c545bb42b19dfe3c52157cf65021e3d9a155cfeb05550ab626385f284f309e47fa42ab84f23fca153c49f16fd0a8e59c8b2f171d0a7e30385fc853b2ce44748b668537181c2fb428787ea2f9c1fb42839f36150c7ce427d9fbe183c7f042799fde044c7f8426991d60962130c85510a6039212fc1d1160909665a0879d1115095e49c8a0c84a326441284255967a2e3a065c851109e0392064c0cb01922252129c7b7156909464c780e484972254620888c848f2024617880a848b2cc459d8b8e848714345f3850e848309f45bd423f84f22dea11ec53317da14d211dc84d1682222a11cc99301c908de49c8aac844f044c321422585062dea111c5f717050876191831d01c50816284851100ee14fc07341ff9686222a0fec10910861df43bb41fb9706210c0fccb1d160d07de084877d0f761dda0fac28317b609f20f8c4250842039a0f7cb1715a22d7a0eccb83162a2cbc0ea41d7963a2c841f841d596162e0a0e8ca5914b603920e5c4b50bfd072631186251121071e2f981c587820efc07141c387620eb407141c196ea11dc0dfc08701f906f61da83b301c506ee1c3838d01cd06d68089020826704cc73a41ad826639ca0d4c1331ce1069e0998e6e822f045c6c541a1822e36220c8c1171b0d063e08b8d84831b045c6c1411d823a35f20c5c11d1af5062608e8d78830f04746bb4185823a35d2090c1211abd060e0908d5c830304846ad417f824235620bdc1211aad05e60988cfc82d304c467d4167826233e20afc13119ed05660918cda825304a4665415782523322095c12b197904d60958cba823f32b409a811f193d055609a8c9a82a72dc40bc40a996e202a20a8c731118904fe1dd80e2827b2dfc2d1813b86060de209cce871d1204de1828b7e826739a40008e6a825b226444d889d113e03a44b5896f171d049e0438080824b297452f80e48243354c0848d54823b35c43cf8d72823735845e28d62823336340d38d8e822f35fc0868d808017002c69c8d26801704dc08d813119fe04bc678812d19c204a46688127023204740908125022e002c80f901d18c1002e0058c6e822f045c63e4125824a321a090c1211929047608e8ca48233046465a4127824e330a08dc131025e048c094812b1a2634546818cfd19da33bc6728cdd199632f4099811f0236327464f8c99191a030c6454133995a32a409941379a2e349209ac135191203d4645413582363232099c74316ed04c6679810b19e904be091812d19bd048e09781310246047c08d8caf196232a464e8c9f193232340608c8a826304ac65f412f82523332096c12d0256049c660412d8252333a095ccb7000632e2094ccc501f2331a093c119024632ca08cc11d0232328a08ec121023a324a090c12502423212092c125024e407480d8c5e824f002c6364125822e31ea091c119023e328208cc11d0232324208ec121023a320a090c1210246406c80c8c5c8247002c6354121822e31e208fc1190236323a08cc11d0232320208ec11d023e406480b8c5a823f002c634411d822e31da08dc11918fe046c08e90152026315a08ec00b18c9046e08b8c728233046408d9017202a316208dc00b18cd046663a811796e231c2005cb6d18c500260048c15001504560048c130015044e0048c11001504460048c0f0015043e0048c030015001e0048be1001500160028b9f000d04360028b9d000d042e0028b9b000d000e0028b99000d00060008b97000504260008b95000503e60008b93000503d60008b91000503a65b98b6f1715039e5b88b6d171103965b78b73170d038e5b68b7117090386574800a81bf23ec00540dd91f2002a067c7a5000d03363d0800681971dbc00140c98eda000a063c6b300050316357800281871ab400140c18d56000a05fc0070d52001205ec0070d4e001205dc0070d4a001205cc0070d42001205bc0030d3a000205ac0030d360002059c0030d320002058c0030d2e0002056c0030d2a0002055c0030d260002053c0090d1e002a052c0090d16002a050c0090d12002a04fc0090d0e002a04dc0090d0a002a04cc0090d06002a049c67d0011024618c8004811f0c54002408d85a2000203fc2c1001101f615d800880f7063c0024079831a001203bc18b000901d60c4800480e7061c0024071830a0012037c183000901b60c0800480d705fc002406982b20002033c157000101960a8800080c7030c00240618182001202fc0bf0009017605d800480b702e40024059816e001202bc0b500090156059800480a701e4000405180de0012026c06d0009012e0358004808f01a4002404580ce001201fc065000900e6031800480530184002402780be0012012c05d0009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xf52256cfd707a90ae67d982b887933ec415c433f9f5e0cfa1a6cfad067d06b67d581ac83533d5c0d441a79eaa069a157cf53055e0d347af42af855e3daa09cce85027106467418190831f3a040c741899cfa0622099ce4b0265061e724818682ff391c0bf415f9c86057a1abce1506ab37fc1a9cdeb06a337641a5cdc3031b36bc0c2c1191b3905ee6a1815482330d2408c818d030a35946a0817a823304646c843499a560d1e6828d18826b326409a41b5992e04d20bcc1b502f20d24803417982f2403a0dac1b5068e0d24802434782f2403215cc2b91f8e0d2c7de42b985723f4219fc33f1f8a0d2c7dd433f85723f3a0d6c1ad1f860d2c7dc41ad85723f320d4c1a9069a3d8a0d4c2af1edd069e0d3834d1ec1069e1578f6c8273069c0d481391d2506a61a98ea0834f0d4475741918322069c09c8e90834f0d4c74f419186a23ab20c7c18f032204e4747419186a63a720c7c3511d5506260c4818f02723a320c7c3531d3506261a88ea8826704cc0c483c91cb106261aa8e66830f06b40c383c91cad061e1aa8e6482ff06a40bf83c91ca905fe1aa8e6282bf069c0af83c91ca5057e1aa8e6082af055c0c8812b1ad206220abc1191b2905560aa818f030e05fc6b341558232364a09ac15f067e0d1c0ab813502aa0d5a255ca510f02210c21f41c7970618840e344a796f606941b444a596f6238c1d944a396362c841738510894318841c9449f956216cc5bf433b80020cea0adc109097205840ad437d96360df214dcb83074e181c14d8bdb0bf9127614d8b8289332b7c57182df0a6d0bb62a082ec85a7000416d84b705a5125e07c80870752020224ac109035605cc0ad400980122d9a15dc00905750a76004829c89272e0c58d8a4f160d123e41282191a7e34f43b283cb028a2dd2246c41717da106215ec05700c2105213fca0b1846284a0c9cb7b057a2f3c13f410d821a15040b6820902c6064a244cb830bfa2f6c2fb44878bf62e0a242c5f31705120e2fe8b82890321c45bc447990de2de2239c0011209044e0898b5688df045433c410182022dd222fc8bf16f5116645d8b7a82a71e7c0a940a9856602a2229c00105a51146084815a821f043c258444d821a1eba222c0f9010103ee07d8b74820b04145ba40fd81fa2dd207fc0ff16e9040e0818b74805703d4015431b800a0c6a221c10d0325110608885c6887f04243bb42c3800e0b0a1bdc37b16fd10f608a8b5e87070e0c5bf437986f22dfa21dcb0b170510e60048b66886f2c145c1443591822dea219cb0d170510c65848b82885f2c1c5c1442d8bea2e0a215c27f16f50a061408b7a83eb07d45bd442981f21bea207c75d16ed10363a98b7688171d6c5bb44098eae2dda203c8bd16f5100e45c8b7a8303002434041679136092a095c18102ce352468b8b771a4e34b468d812b080334043998d0282cf059c69343ff865e0cd407143fb8c5e05dc0ac43ed9412311450743e99b7e207c6e043e78982038a1eecadf07b72ac46238aa886af0d5c655416782ce34c213ec27d1fc90f5613e8fe2868f0d1c66b433f867e339a1e9cfbf0b663f021e8c5ad0b362e321c7cedb071e3b721e7ce111142384a1e6c9430662282a1e5c82d044203a400280e68793393c1b68e4c8787387c7088bdd1c250eee47188b8876b00041d2833a87671cc445c4393860614da1c0cb17162a2e3a1bfc6ff16ea11a407e437d96420b9c2844375970609545c78b15161107fe38981fe86e716a40cd857486e31af44ad436f8f761f0c072436d91e62dda1b4cb7b05160af213dcb7b051609ec1b3c2350466038a1b2c7130ea50d6e3ce880886b30dfc5bf41698fa61f5407241598b620c5a098c0f50d7104be3e787c701c901a6034808d01c5048e4c0897d01c9048655f8a4d064d0476211841f1719046e76d839f1db9045e5068c491411002e08d8359022e04740948d6f024205a40ac800b024604bc0988d4f1aa2345c1ad8d011a7a334c0758b7486b7336c677835b1a0634fc672873b16ed0d6e67e8ceb19f634446908d271a6905660ac8d0b1a2e347a0b4cd1702d2348469b800b1aa10d6608c8d98823736ac6d483590236366a1acc1291ad6062c0d081838232365a094c18306b2059c69b812902d2348a1accd4d02ce34c469341678252345c68f412b823e341a094c11f02b2343208fc16706b20d6c094812b06ae047a1adc34719b10d6619f8ce886af2ddc65486cf194d0d5672d80071cb90d4e74a80051d2d0d4675189431d490d367ac82a71eb50d2e7da8ac91f6d0d268008115200505e68048009201505a60ac8d1102f20cfc0978cec82b305a41a4834702b10d2619f8cea868f334c66a808b16e904666c6811916f61f5c6c7434596f22c6c3c3886c86872e0c065834184722c1219fcce30566339211dc79d11be08ea19ecb83163620e4585433b85fa0cbc169432b896a150c29840cd96f2033c066886e86530274073413f876e04fa193caab186e2aca192c5f917050c665c18b3f14a62c1218bc3030a590c560d2858303bd0c4e5248a4b01c90c464668b75007603fa187c53f0a82039a186c0d101aa038a185c4d509a6038a184cb7f054e0e0a183c96912e603a2182c607097a17fa179c4bb15510bbe55f893715550bb60b1824285d3065c0fa42e38fca07845e681da85bf0c0c5bf42d785f6)) (q (ReplayFast.packedGroup 6 0x6ae0d581af01c50eee1dd8b7a8e372dec1408bbf044906de0db81b901c51c661538a2f16fe0c0c2084717851606940ee471591c61f2c462410382062e840804711930a261c072470f874607c4143470b970621345a184368e0f2dec0cf83688e0b2d043ce88928e0711a414346919e0a0ad4348470185420a021c5ca4708650e261c4838b17191bfe50d8a0a8df73b1c5bf8ee91dd61be61c78ecf1d623aea37bc279095a0aac37146f5911a30e444546f38cc2100a378c8e110961a32377c83b16f118ee563863a8ddb12441d184108dd70a9c1bc46e9957e2aca25dc8c916f1002e37284bb001608446d6400b82ae002a373cf7109a23dca372cd6102ca358a1e9c3d316fd04d609a8b748ca32dd432846e39ffe05e2370c72b0e1a10a236fc05700aa040236ecb831682294c0ea46db834a1b662d185748daf1cbc36685be8dab2dd406a828b005e03f2369c3e91b351b4618180c38b4614b2021c1a3018500b6021802d00551b2e5c18621053d1b267638ece8b6b16d42d28aac836706c40d98aaa8b2308242c846c5944611a413f46c396ee1cac386840e8d831a0c2e280e68d7f0acc38984148d732d045298b0e8d6f039409786b28d6b0a9c517841a8d671cbc36681308d63241c48f84728d5f11a423040db81b6036450546ad8606124420d46ab8e561cbc07242c581ca0b143cd81f68d53291c58746a79706262c35240c3805e00aa060c0c301821032352cb83168610c2351cb430c62106a2fcc7090bf10106016804100551a862d2857484a72b1c129469f85ba17ce17f8452819b2de406685f28d3b0c3c11e4083812e020a240c8a109011a6e03d80e6872b0e540734095812a020a0a5c14b061d1a667c78f9e8d2f05b42a0823c8d2b189430b8538844f189430582268d27183423746919e1a1a3e78f8f3089032de423c8c2509011a36386888a823f345c08f41b58112156209ac1b5007a04d2345cebb1d9d1a260cb86808d0f040407e82bd007e039a342c101007e03f2341c089084a0a1a108cdbf04223702340c0e70ab200d40f2467f8a622fac29a467d9f023e3a33dc6310c4210c233ccde91be119de76d811b06c20c3c29b4675805e0792339c03d03c9033e44880cf111519c63c881668cdf185c29e85308cdb0ccc19680e28cd708a411580e28cd32dec14581970481199e6df88251b8119967c682830a463e4c7d086328caf39dc1758e788ca33d3423e8f4e8c4b14f4312464b851e0a245c64641913219022e9c89b0ba5190e04580fc828b34fc69e81450296039a320c89f171d18fe7918f348107020c222463d9e6a3d122ccc04f0b3118ee1b78aaa8c732b7c1ad46379f0a3e4c7d046358e262dda319c52b069a09e4256818305560682315cae10871189629d8b8c8c3b2274074461985522e3230ac333065a0d9a309cac70f6e2b7c55646118f621ed407246099be238122fecac712b917ee2b2837e8bf32274448442b96f608fc5e6842a8bef1aec09845f58f2217ce44d88928bdb15fc1b945eb8e1e10a22f1c7d106d117865bd8289053207d206bc0d301ae038a2efc0e50b8204c22edc6210c6210da2e9c7951125092e29684110f3e0acc12545d195722aca2e5c8c90b931ecc46245c796ea00d40a580fe8b57181c2d541e583be2f0c0f245c585ca10841fc414f856610320a6c14f029a2e322e1c7cd034a100a2e0c7c90f8a03922dfc6bd026116f625c84b701c5134653084d1170516ee46487bf118916e63078607086116be0458b748b57183c21743e7897e0f9a2d3c5710ab2022414345a185661c3c20a459d85b2114a2ccc02f01ae066401545978602114a14fc29f170516460b181e28b0b2e0c31384850aef08c411780e28ae70b742294571841208340f84569832e0674201456585160a5422f417182e211422afc4cf099a038a2adc1db179607722acc209041a039a2abc4c50aab181c2ff455385420a2c0cb82848aa31ca4214454f928228222a6cb7b0f66232421a41ef8a7a185c29b41159442045446881ee820b2dd40828bad01fd152e31781750a591526073830f02d614ca2a3cb75028a15160448100895f3adc76541899d6e3b420afc15f031112a670b8e2c8797385c71943c99bda38021abcded1c0d06160c28dda823304646db43559b3e36da1a9c1191b610d466cf8db086970d241ab8e2e869306f41aa8e18837b06341a98e02831b06341a88dee831b06141a58ddc830b05ec0c68dc682f704640c28db2824f03e400981bd024d04660bd81191b41020607c80d1010e08ac0404347904a08641e5415596f61f24471872d117102be25480ae823f047c6968155069235120bdc11f02f60d1c697427d879209f215cc2b9095d14ae1e484ae8a533e5c7d345279f323e92291cf971f49147e7bd8f888a333d240d445179e4e3ce228acf011e29141676b8eec8a073b6477645019db23bba27ec1391d8504ce71c813289cf38ec09944db9c1e388a26ace0d1c45134e7078e24898337946fd400b8016374a25dc00b1ba1047e25d811f1a1112ee6828d1c82f33fe40bc41a19fee05e20c5cff91ff9060e7fb8ffc825304a46dd4157825236e2005c129001636f2095c1571b4504a625d81830342062c09581291ad912ee0ab8da68963055c6d241799ff605e213ccfed04f109f67ee827c895f3f6c13e43d59fb2) (ReplayFast.packedGroup 6 0x21562de830f048521260458429108e2de2422c7cb11c6203241fc06d00d6078a0dac3f907ea0b840da407186061284038852c907b00d4110876e90771814237483196ea00d408244ab8f2e12aa417c2a70d6a18dc3c546fb82ee14e231bc41b00b61042232c6210c6210ea230c46507461182319c23902121dca28acebb1daa1bec2808efd0a2a3c4428b8f2309623cd429187b90c6e18ca37dced50df507e65c1897f03f120b601d87168f03292c3c046799c3e0f0c1e78678905723ac3ce889690531aac3ba411b9db63b7408d8394904f210436440c38186168c412c0710a6d208e03b851086b71b341ad48218f3e030a40ac9411029207e49c8a1b04fd205e55c8adb15691e0e421884701c90c1e76d83071db911363c1889b102e113240ec9390dfd206e56489391555206641c86b8902b1cbc3f54813875610da408c60f0c0e10ea0c8ce3f052a38f2094c1910252203c6da412982523732407cdbf1b822f546d6480b9de63bc41d547658eca1d9c07445cd8c1e173421d475588d21d52402c46108c711b42318b8c837f2dd407180d7037d0bd617a8452900724ec2fb472d927228fc56f8abf15691ca6394872d01c91ffe107820b17191ff60ac85b106061fee602852e8ff3366c1aa8dc91b9608446d683508feb2dec06c828b056f2dec15b82408fe72d1c21c46a9968220e458d86a88ba72d0441c85d30c3a224a3f8c733047228223f7c12f10111b3e3678b7686b723ac1ad47ed9f3e0cfa3f5c98b145e28223f4c2a7145e07c424644db91c2100a269c4db09a638447098e0917ba37f2185c65f061612123f3c7a90c0e12223d9c3ab07460fb239ccb83085e310421946578e521cb4092440196ee349c200811e83533b6c76e8970808b14340f181dd008a0c3a0c7c1a90e7105fe0bf818e82af055c6e641918252373a09cc1910cae04e4762472783223b022d9c1911d7d16be7a38726897716cc5bf4295852a2dd21a2c4bb0b5e0d12189c3130f651ed605880ab12821e4a129cadf14a6094a39fcb830dde1cfa3b9c3ff01c60f9c3b9474190821efc46481508d3f25d437e8740875b0cb41d6869e80132b8400446d78f6a1b5a1c5c38b17051f9656f8b7f060616cc29645e38f96178a3f1c83f0dfa15422b9c4b7060215ca093c00d024d02ce05b80b28fc326343a044bf897e0e9416e833a847f08fc5bd404381aa010a1aac34906a91f7e1b688e103e91f761d18491060610622a2c54516e91f6e1d186ac8fb3007c00c81f08faf250449f80e48f9b2cfc21947c3963a10c23e0cb4308611ef626484cb01c51eee420842e8c7b18f47c247b99e8a1c9a0fdcb8314be07ea0d7c1af0057013c01547b381ca04bc3cb88350f011ebe5c18979163a20e435247ad8b7a1a7c07147ab81b2041a3c0c781087d1d7641c875c8f53130c26280e2858b15542ab84c301c502ce05980ad106a0b12258c4b10e710e661cc87a517191e9e0bd8185057e08446d647259e620abe3928f41055d0f3650d83cc8e47008400f814516e918f63918f230c7a1c9a3d2cedb073a3b721cccedd1db60e645bf439d873a2dfa166c93b0599121e5c1842d17f6121a3d1c8911852223a3d0c54102de19fa3cac19f0346038a081c10316e91e4e56f812f15511e3e312814302920c3a3c6caff04fd1e2e04780e68f1337f41e787879c0a386a29ac5a50a662fb429a46378e4618da3c2c3ff06be014c246477f806a08340f3477b824a24fc239400991ea00223bcc989131a03923bbc7310ee90f0e71083c31bfa3812140c3a70c4e0c1211fc281177208fa3bac98b145e0fb2160cb7f06b22fa4160477385fa0e942b946ff92fe1bfa3b8c0e3061a00aa3b7c28b03bd011e023804d01f51db610d821f17191d8e3918f84887b232c566843c8a6b169429a47378e6e1cd4072476185ca1d623afca2314360fd23aecb43161d1d6e20b8be908291d661fc8bad07e51d5e17280e68eab288c505408b81162dd23a9c583007607723a8c1730a591d3e49184728e9b248c492852c8e97086c10f811c8e9324e4129454d8a9a2dea3a3c73116ed1d16025803f03c11d0e3988b768a9b237c2a647338e662dda3a0c72b0bd51cfe5a0843680bb03f402e80fe8d5f0e8c06c84910d5d1cf66df8dc104320884073440b83ba01cc0ef440996ee102460e840a8e771e7c3ce85308dcf0e94180859c8dc7024407346c991c6172a332c0a3092d19467c685230a5609e47c98fa1069a12b415586e28a3f068c0ee425f97062d0412f4519823e349a1e9c3ef17ea0fc20d3c3d30ca21b9c76a85010562145c28c851f0cca3e147bc81a71e8a3cd47918f111dfa1b2477546e587a61992319c3d30c6509f61e9827c8963194428c41ad87a606b2157c651055d0d2637284b082bf195c0af418f8cae063a09ac6e5026a0d2471941918cae064227ec65709f9055e372815682571b940954119826a1b9408c41298dca04a20dec6e5026a06f21a9c1350dca0d4a1a5c6e5026a0d2a0c2c6e5026a06120bdc6e5026a05ea08fc6e5026a047a0c6c6e5026a063470344c180161302295c3d30a550ae61e982b8867f0f4c19f434d87a60d3239cc6e70a3d1c9e32881a6835319447a581a88e4b1b9c7bb47238dce3de2390c17508a11c7e3958995141105565bd815511c61f2c072872908051c760ee804503c5))) (q (q (ReplayFast.packedGroup 6 0x3ac69e8401069204a46f084c11a4e3cf44138d9b0ff203b40b087a71bbe3ac424a872103ba37cc6fb881d12721ddc6d68dfd1592138c2bf83c30f12134c7828f190f962aac5568fa909ce38dc15a808905ca294c25d8b7f09fa061c6f3873d1f1a12842d981351fa605fc28a41c7861a0b720aec48709e613fc5bc85bb03b901be06880d50b7a036413782770e6601bc0ae80d90e6620720aecb830c421d12037c0d900de034406a85bd01d62ddc137827704b609cc39982dd05ce2f9c186848716f20574420893902120bac56484f908a21c843cf87cb0e2a232c46380fb0afe00f41638aad12b61adc56d8a1904aa1bc20aecb7f090e209c2438841127205840ad815d0a1e1c7428d81f10d821f2c38a83ab0f660e9c46588c710b628c4515881706e901be13780d504ee034427a80d916ee1ccc139825b04ce349c20080eb07de0c345bf888f116a22f44058301000216f40e382831efa34f41a481291bc2130479e806f075625fc4ca898b0d0617cc19d83f11e0a05a478c8b791bce250c10e8fa90c1e181c15a88411bea3ac47e984d30e823e344138d9b0ff21ae427084e900891ae66ef86b91be218bc1e18dfd0f12139c1e78e3709fa061c68b85b30f4e236c28a46b98cfe0b4429b879f0976238c55488090d9a0492037c3010b7a071c03785bd038e2072037c3d30846183420f842516f2183c419867b116e03ec01a81f1061e1ae433f853700de0b0c1e848db8792233e1e5817e8e83294c45c8a7f15511b26367880889eb2de406880d50b7a09bc13b88db0e6609cc12d827704de036406880d516ee03ac1f786c90b7a1d0440e83d309ea11440b588cf03e11b262de8841084a1b2446b48db9706121c30348d782c20112467c03501f51d062de8b83090e181a1f7c0d101aa16f45bb80d904de096c13987330e820fbc399827701b2034406a85bd04de24e427d43ef850e0fbc46783a707562de41868b83108216e42d5863116fe216e420810906062974413816102b60774390879f11be00f438a8939141203bc15988950d6e216c37040ed807603b227dc81d1706188427d47418e82236c3a084e11592034406a85bd07ee2dfc181884d116e16e431885370afe12ec49c88d691b72e0c30348d78f962ab2467c3a5050d1d0606880d50b7a036413782770e66121c1f7881c8bcb2b2455543fd97062c6c3dd40eb81aa0344137827701d62e0c310855f090a0e9a077c2a7145e104a076c1610b1e0772075c5e50f9603645bb88e307fa03bc07680eb01aa0344133827704b609cc39988cf0b7a1d0418083a50d6a0a1c2b98943022d1d061868b790e8207940b0807f03ba2b242c68939155a2dfc25d849903021e3a467cb7711c603643e58733117e2314317863107fa03bc075826f04e620741438b7907560e9433d88cf06190fde1d5897f07ed234e55f8a47155517963e585e486172e0c31083a7061523465298adf1569179606a80d104de17945c1862106160e9a3a2c93909f517965bf8b7711c61ccc42688c50bca015c06c874507fa03bc0758b7916ee1ddc15988e3109a231418184ab11a20eac11c86cd081a0a9c35a862117062fb4317863108320acc448885d086225fc14348d186062ddc1f688d30c422342469cb1b148e10ba468c3a70d691d1606a80d104e62de425f88c90afe1d122f2c84d16fe0c0c5bb88e307fa03bc07580d90e6623441538a2f091a104c1d585e50c6218bc21880d501a209bc1398b79119e1dca468c9391412045c1d58286919f2174449879f02b523360b081dc91830c0420a43fd87fa2ddc3998b790b77238441985ba8303126c0c044fb8dfe0e9c24244f789ee13ec1f843fd919a18c431088bf119e23341fe88c0919f1f0c5bc48cd81da0354068825b04e6233235cc06d0a62213435c415d82d6057422848cd80c216f40f2804b0842230e0f280e7081601b42bf8ac90f961f9449c8aac918309bc12d827300c203bc07584211186108403080ed0c520794306807f0096230408e48c391860fc23e1cb8312fe1f0a461c0ed03ca0b74025830d01ce01b40ad48c1842e039a45fc621109a2e0a45ecfe70c623fa2260c8b51bc213021e1ce0b078522ee3cf8631150619fa45ccb8314a610ea45bc6071706183c2d58c55086105c60b08170916b37543778dd691672e0c1dc8627110922c676d89691db922165c18885090922be02580e690e73e3c7988872915b1d8c7c948a9970612f4453cb830c4e1272452c7cb07b9227e23b889e895312a40af48a381460ea4040489f806e0d723b5c419176a106a3b4cd3f1a7a1dac3b48b8e8c5728c4315447381ca1de423948998a32223e68087331a05048e50d812304fd22362d98ed2911324dc49e80e4910b301c19246d792761b5a441cadf147e2aba3a8c55f06061d4228fc02f0a3d220658e88390cf5032e065867a90ff00f401d896090f7039c172820490f3013441847578eae07c4073830f063521de0bf8e1b1c6121be31b886e90eb0e940714873855e3e02438c41117ea104a437c30f0e7510ce219843690db058c2a0850680bf0fc402f83f8832305d40ad417f832205fa0afc19102bd061e0c8818689cf06442734133832204ca435c607096a14423a2c86301c605843a247718cda1dc2434cb43107210da219cc3d0865218e071816110a9215e317809d0829) (ReplayFast.packedGroup 6 0x5c2034cb83077222cc2c2823100d11bae5c1822d0cc222121d9c8e107651b965bd830d06d11b8e5bd80d906d11b4e39980d908051b263ff81e48d8f00bc07146bb943624e4505448d8746047424646b98746047420d4651828e1e3a247c25b04ee123c6df463d860600b4021886f0d9118e6092861d825e0f6a300c54109e517de71a81868b8b102c0dd427984f20d422d0c0510f15165e6e481348ac72ab46278aa88aaf067c0c84347868e3702189c31309f31bf427c451b9dca06f228ccb83163a211c217451580761dba281c7331039018e02c80630eb513fe50d827e89f700f401d895a89f320dc37044f784b637ca1eac25b07910ca61d181f10651071e76d8edd035225b45c741ad835a0f540e344179dca06f478643298836105c17b832882ff38c40bf44f584b637cc70244f3883618dc37144c185fa114a256ca3f0dd112562d18b7e82e308bc0b84451963a2062203ca1b12722852200c8e3077630ec20343d7871e3ac21e5c835106e03921dacb83163a1eea1a9c93915690d2e3cb843e868b237c462430b9b5a0c2a19dc7c70f2e1e0218dcb830c42165c1b384848617099c18543018a461d8c180406f867e01ba185c25b0da609da180cf931f023e847c787ed00dd0b3e3cf80dc858b058438b42bf82ca078a158c4ad038d0aae3008603171909e6447851884ef22d444787a684e722f4328426f90160ac208cc88f0231099e4478352830b223c45a818482f7223c0bd411f911e047a12dc8b5057d063645a888f0319002e45a800b1bc637ea10cc8bd04f1071e45e82aa837b202c77d415f916a378209ac8b51bbd03ae4058efc81bb238c36687ee819b226c30e40cb82c21142037c8bd05721bda032c93901aa0344137813506161f2c5bf813500de291c06e80f116f221041a28abf019a032c068827704e62ad42bf86d90e2e0ffc03287e481bb057c06e884116f103760668b7f026a032c03780eb01b20344137827704b609cc39980fb037a0ffc3e58109007a1ccc06c8b77019601bc55f80cd148e1fac5bf81350b460c0c55a81c7054e28ac43882b311c61c54359872d102e1f9411c854b0f3e282c44a888b144203720e3c10916ee03643998a09059e264c35b41bd96ee13ec55f86d9037a291c3f585a306061bac1848025038e030c3e588d0838f20bc1d583a707fa2de20dec7b309ed057e06680d916ee1ccc3f58b7f026a168c065830300de096c13980f7144611dc13f8a0d075626544c982a7157e1ad431b816908420f5c0af80e7076a0c340848239037a158c0e3837b0d9e00a42df81de838f0e7c028895d0d7a077a0dec2a7061200e409e40dd81ba09520d3c3a71025057e39680c2819b01bc52380cd16f104d60658b7f00de09bc13b87cb157e0c9c5568883148e12ec5c1848709d61282066c6310c420cf2065c0d501a216f2037cb7f01b2034406a806f0e6609cc12d827704ce09bc0758d3d1efa03dc68b8a230b7a2ddc49c827f141a0eac5188a2b08ee11ec23886cb1d620b2c4ca8169019602b44298a5f0c6618ec5558aa915922ae45bc81dd02ca1c5421f88c70f3e0e0423287e48197223c45a8b770b7a24e427d83ab0d9626540b48ec7145e3c6415a82a71e0a0c0c2008349025237842608d271e7a08e40658b770dae1dcc2bf88cc81973ea436b8d9b0ff207945bc87a71bbe21046f98df70786134c27384fd0196238c09a86b70d9a12ec35d8aad108a0334564883d043218dc4178756826b238c365884103ca3b1c5178f19056a0a9c18186cd1006033431b8181083610843a588c2819b202c45e82830c62188431785f50bf23f4c3c480e90c7238dc45881870a0a16cc1588ed30a2e3ba42588efd0ca23c4431e40cb8ae21ad430b86290ffd01be06880d50b7a09bc13b8495111e22d445e880b026a03640378d1701a203542de82831efa03ac69e8401069204a46f084c11a4e2ddc79e826f04ee096c13987330196207449c87771e0a3c6415a808916f2379c6fa84d3104e366c3fc80ed11ae05843d38ddf1d622b242bf87211be63ea46fe83c30f120c9c1e783c909ce38dc52983cb09fa061c7c6817f0b6614547e98621074e155a065c13501b201bc68b80f101a203542de80eb1a7a10046938b7704de09dc12d82730e660c3406586e7043a2dfa065c8b5111e22f44058301011616f47be8349025237842608f3d1d6220743bb8f051e320ad404483a516f2379c22988411bea134c4138d9b0ff207943d38ddf1be20f0c1ab84e709fa057c5bc8841074a0c0400085590ae217143078607019a1f543e981690472032c19d40cd8a7e00145bc88411272033431781770df614c42d28740819b238436e82d70c62119433d85f9019a297c0e3823882bf36b447187cb037a18c4310862f0bf23f4c6fe8789068e0f3c1e48e371b820d2c1e5818716fe057c0bf85b30ee63af47d483ef034d06f645a888f101622f43e58dad03ca366c15a8f190b7a3df41628fd3037a108429f831b08360d7c5bf41bd91861cf402881bd1db6387471b81870b66140c158851709622dfc76387731da63ea47748efd1e223c8c79a87b90ec60fbc37244959706121c30343ef94a60f7219dc5a10851071e074815d8d8e17da09ac1c716f222d444788bd10161ccc139825b04ee09bc06a8b7701a216f403780f101b2057468b82831efa)) (q (ReplayFast.packedGroup 6 0x1d462c186da8e9f15fc36d47358c82259c09647098e62101a2ddc30f05f214da1cfc4910092013c09f84f2872b0e7c1ca450990461422203c8e1080d0ede39885ba80fb0edc03e4699870e1a62380c26f0a2d186614c86188d3f1904449469985ee0e0a33acb83108207e231ecb83109a1f021b8c93b06e1187e517873107d916a67c682830d310c260898b8e80e3188403841c58c421b42007c2a70b52003c09e41818c3e0602007c04f00921884181800f00e20c240e2863c8be737c43c3817e8bb323841b241d183a21d3a274c621001d11660b685410cfd0d5e6f38df106ae2de221ac459184210d224ace1b030d111e2688aa8878f1c4c4484313970621345a088b88557006c00c801d0d01071e0e38007073106d632f897f17050316062895a80fb0cb42604045836a01144198b78808b0aac03e89750c4212ec5bf85a3036a1f2c1898b79096a237c1e3897f17d6260c11b8939157e2b245618ab916ee1294398827504ba122408b82a714621c645158637056619040228891112a13a445d43c7940a1bca189c07d0626260c36543c580a61042189c97f00f90aae03e897f1705042e08d810b060d06d603e81b512fe12d45bd8621053506d603e897f170503760bf80a79be21e2203ec4950e0212ec1e380dd16ea0aac33a8ac900fa24e425d851310a22de434f8b7680fb0f142f98b7b046a2dd406c828b062611b425a83c516fe01f45bd83c50bb21c245bf407d8b5a06d430a851106ce1e54053802f00fa111c3c780fe8be712d42f947098c2a029a21cca2d169223b421c41b5865a06d2380c0dd0f5e2de233ac49505562b243e583768aab2b24289cab3155a1f3c09243c7903e2dda06ec0dd0b462dfa12dc7091129060e5bb8d2704b505e60c1817886ef24e455642ab8556286c49c827f16ed0aae39a8313078a2dfc1558b7b0c2a115428942ab855612d40da8b7b01b20a2c1e384470f2a1b8c38085d9005e00b402e82048557144c053c4b5036a166c2d68b7b01b211b411a83670f2a010c03e83770556029c4024513896a21ac289855480fb2dec06c828b04821c0403e86748e6b125406e8b7704db1cc4136470196f60d9c37141fb807607ea37ec21501cd055647181548dd72dec0d287f48dd31c9c76946d3852620ea189c49506250d5e1ab846a8343102c073415f82be068235dc78902fd1ade69f87651a7910b6605842c8d43047c1a8468f9dd203aa2f9c3b90be5191e5bd81970e010c4e25d8b791272158c37487cf14920c4c5bb46439a7e053469e45f38c421212255c7350e6e170425543c5878a1f2c2f9866116f220cc1d98b768be70f1435d873116ed13f65178731141d0d1e1a38dbe878b2dec3308a1b127209fc5bb41f58f2a07d20dac3c50be5004e23b81b4801f004c007875089cf02c405a877a8273139c09c4133826604e210cc4e709f9062e09984fc830708640c5415f8432060a075c0eb1e21055e0ab815e825304a40af41879c6e061a09acdcb026918f6517882e8c571f9c5c145af8fae1ada1d9c3b316f510062008b7a8ae71cc4413441d884a18bc1d18491013a0c0c20e44f98966066c2bf86a089c3260427c4171898a05c2236c64708d90cee41a833a890f23d431543ad896e0eb2229c3a50ae508fe69f8d3d047e0512178c2f108a511e60cc819501c5101e41988c4876b386c46742e392c2311c4ac42cf8c0e121a136ca2f080d088650d893914250556366880881bf2d2c38988eb0f3a1bd206ec7a7074603742d88b7e81bb03741818b7e81bb037c13684bb0f962dd449c8aad0f4e2ddc49c8b7f16f22e0c42083b50cae297452f81550516019456487cb163a10c452984d10cf612ec248863708220acc3f1812501ba1b341678131108a0c3c01e822105c6059443e847908d2190a18dc68f0b5d09b606f8b7910662ddc13685b116fd0a7e27084e903c3078c5d081e084db2de406f87a716ea1fb4401829f0dfa238c49c84bb04da0f6c3698657024a15943668131007a190c234426d81be1e9c5ba87ed10062dfc25a84bb09220ee4310848511c61b4c252826d0c2a18f418d429f877212d43108b7909760a7c37583db0cae100411685548dd70a7c1dc86210dd6129214fc8e3077224e43108b790df60a7c58e8aad07b6049457d86570d9a04c40ae85f50bf225444a680e9136627a43ed8b7e8ff31fe409a48038f96037a3f6c7a70fda198425247ed8f96037a0decee703790b3e25d85b1059e19fa188cb7500760c4407f828b08691e9e06f86bb0f4d1eee5c1812507691e9e3988b7685571894155448f89a212d41da40ed8516067c07643458f960d12235c3cf1c3507ee235835c81bf123c5bc84bb16fe16c43d383a316fe2e0c3d38491060620e40fc8a5d03f624e458e8431167a220420882b316ee13e435588eb025e18e42038aad0d9a28ac5618ab9101a0dd406f840e8f4f207c5bb478b8516065c16b86808f0306ec1ae448f8f022dfc1dc86210d5a2dec33083b90c4212d45ba848f0c2a1aba247c5ff07c50aae155851084b7096c2478dc08f0324e450d827f16ed14462888bc30a151d0626888a489b705a426d446d8b1a180c236829308dd1c86131840289b720cc39484da8df71c343f146f78cc210bc58e8b828b0b0334449448f9b36123a11fc0050ec908c65bd823f03ea03541b34171832a) (q (ReplayFast.packedGroup 6 0x69415b4341894a2dea111cdad07d22352059c325181a088a014cb411072294c0598340804b009401481de86170c2c1e441818b6e06021a9c7c706a5164e3e5872c8a030a34324859310750b562808ec71da5008e16a802286a322641a848d789c613b40f044a58f961292011c023003a1e1a46acdb50b2d060e1a88d170305234608e87588b93237c2e448cf810e1112466c2f716fd00860108023003a181c3e64647845a191a461ca5311490a4608e81f10522051c41847c181fe01743e0445f96f6238422f44e98b6213a245fcb830c4212d414d42df85be1ad245ec8eb0e261bd245dce091c3d10b65c183af0c0e0eb421648b9807213ca45bcb830c420e9c2444825927220922afcb8316f62dd406880d50c422e0c2af829b16f511363c8844c8d972e0c1d386ca86cb2ddc47583648dfb10843a586fc916b122c20f876a9167235446242cb9446283c1658995059908be1d1822e86f31b3c4a18303092216c41bc488f813a1a62378cabf06a5167645f8464855b0ab45c1424f918e223a0f1c6310f3e093c378407985fa167203ac07500f2078a21bc43717050bc616a82f08bcb13442ae85e4915722ac1ed48b196fe3b1c08d8504915f28346258a0a90a321445c1432989220ca22e6c6310b990c26213830891370e9c44142cf859e2e0a0e5c607039517ae52f812504a217aa2e8c60f0c0e174203ec2dd00f901960328b74911f23640a848838c0e1b021fac08907e91dbe0738559006a1dba009c01303bd22063cf85348c2318441a543d38c1e0b9c1e9444b8896288c13f42cd8d560b34506487d96ea006400e80350f8220c2260c5a3098e128216dc2db0981072e31081ca855b1884156486f82e608f2018c0d5006200aa435c655030111be555871f0249027e050809f07a20602053cb791bce029a147c28f08dd14360b084b90a192146523885090b711a4387424186da237c12040cb8466032a429c3a7085d214658d85d0909b0bb434d442d97060d9c216484587fe0dca3f6c73116ed1f9e104816303cd199633280e2857f10fc0fe82be8d3b12cc34e445d8c4612d43d0436996f61e541b44437967e117461e8436867b2e0c523833c885b2e0c21683248f9b12d434dc0e7061e1a6a39ac79f02ee222a383c0f101ee0fc2370c57f05d91b4e30786070fe91ade0b1820903c11516181854a827b151409e4699803e00641d581f10eb502f605e80bb0d6e2dda2efc0e50d9a177a182c5710609055e0ab8dbf025204ac6cd8bd31b8116fe5c1841b0c621f9a0e8c8e10fd9061616685be80570044015417f830a05fa05ac0b503a111ae198846a8ca31a645bf45d98bb22dda2fdc47b0da517465c1843b189a10ba169c31d05a50f061e0823501a2020a149c2930e6916664ca86e089cf0ccc2cc4435886a2dea242c99309cd11763e68b82889f008c00f873c853b28c456e829c88932b642e840fd807a03f2130c55903c108be0f8876a8103143c32881e280d301a41988b7e80d3116c22e806901022dec5bf832d066619b4335870716e905d619683330cd60cb433687950321028e56387b7155902365238824810301a422d8455011a02045c18627090a08bc3368b7e810302343e58069089e112422a845d12860fbc3178b7f065a1e84181866d014604240ba84bb06c219fc1bb83db15922b1c52e873702c22ddc471808111c61cdc3e5898b04da28bc5ba8a150d061d5c4a880350d6616bc13085eb0bf62de2040c4f3010221045bc40a38cda0cc43e583330b7a0fbc2a54081918a100c14a87950e3901a60518455002a116c0068069010221045bc40a396f62dd4451408d88b611540468b7f066616f4034808110822de2040c0a30f962ddc252808116e900e61c1803906f10d0e5c18b4106850ff652383fc8f5b049407a87ac80df3e7c7e9806e907b14dc5e485328dd72dec33186ea839f05040e7478f897a17b234dc2e50a21194638e869a8a8b0cc45bf41418f1e19440a0830e839f20c42a2830e839b073c0e680fc848712cc31282428e9f12cc33183310e9d20de234808707e120d616a82f4905f10ec19e860f10f509b64ba826c85b30b6455643f5884a0fd228ac5830a29209e153849107d9168602f85a107f10bfe5c1898b0c7a314438542d385fe0b4a09ecb7f092204f2412cabf064d208e2cb83e90ff114b6412852c8dc3214437041d5970620e45a081d48b772b7c5298748831b16ec073417f831a05fa240c08b09022de240cca2b171d1e264bf82e50f1115c62b88b788b232dec3e584a48ae3197c5bd884116ee1f2c25240138ae2004a0cdc19b0b211aa611c86a88e6b11ec34942d998a62aaa162c57f0589050e16c8142825b1cd44b2812c8287087426040fb96ea0224238814301f519e65ba847700b90ba65bd828b05d106ae071821d005706ac01543f3927228345ba80890ebd07d66f88e0b0cf1016e5bd828b03e9015602a805b07e516fe07286ab0b7d192e5ba864b02092036367813c8b2315fc2c8480b95922b1c0f1480989222016181863688d7250c469418d91320d246da85971be606342358b7890072b0455547f5970608e421747ed906615a23f3c84d086d1f8e1d583a304fd1f060f2840b115d0c665c1898b06311e9e377884106d11e261d584210eb11e1e0f887588ef716f416846938b1a1a4a184c3810611) (ReplayFast.packedGroup 6 0x5ba111c1350446366a0b7c16f0a5d0f2e6d683ca888b03ac7638ece86b30d645f8837a87d300c407140db87d202145bc8445045a2e0c5bb873114a6036a222c74316ee2de445483e90442021452980da87fb059428f40db92720a7442087cb0e2a20ec46388cb01b50fa61888b74810b2dd404241b9837200b2042c44507d20c0c25983fd010a0c3c2d18545097e228c18681b7005a1dca222c5a3096615141f483ff16ea228a1f4cb7716f61cc43e5840116f108861168280810b1074259862f060614c400c81f1010a02745bb80ef04420fa2042cb77083a12cc31783030a6200640f884bf013a1b443cf85a30a8a03bc04280e307fe0fa40da857f127228243988b7b036e15d449c844b16ea022436a43e98966127445f86ef0b21021604e80ef001a02141d488e9050e288c1f48a0f09fa1ccc5bd822b08890fa64c589c713922e0c1f4849c8947197c25e857486db0c5442643538dde0db4390413586a6165c09a880f06a1127e1088596890b124400e82f7045d11d65158a1914290a8e1c082a3087510f610883d486530834104832888670e8c36043fd8b4620f20aac7c902a90fa6377857706ce2dec46f888a85932dec39882c887a7143c5f2850a844325fc110411f823e165c09a880f0d410f2e4648db5026a088c6cd86a085230a445ba411991920462075ceeb01d50f263938ed485ab16cc16a415782ae37d21c3c1571bed002e0ab800a825304a46fa437d825237da1abc129001509de13b83c886ab09dc6f9435391320d521a4c8990691047e08f8354857f210c15f4205864208120d5c49f03550b2e23482ca8323065c3b7413b978e2dfc09d81730cd9050e3ca819081430f2c2574015802a050a04fc0a10df9026604c809e86471ca42ef43158afe206a0fec7b103f90c4619888da85b725fc22842d393160fa2140c28111510ade3238b7a84bb262c44741fb963a0f4a0ecc31d05b5072e1d381ca83ab2c9c21e40cb898a032a018c323006106d64c5869882b70ff45c140b5832a056a058c0b10169061e2198b82830711d428041378e1a212c2a841338ef2187a07dca4103a9036e398884103b2036c14e881881b72e3c053ca1904ad01e638886f680e72dfc18f813a800f001c5bd88410a9a001c7138d9b025604a40058de71bea134c09985f703ea22643fc403392a60c9a003cd27023e001c5bb8349025223e46f38df50efa04e42fb81871c52029c2b987f8800f2dfc49c818308ee00cc01d828b00e6349c08f8349025200cc3fc8df711f60a2c01d8477000e2ddc0d28583062a102c03c80651c5204cc2fb8de703e901e615b87a711c61f2c1884073864e254c076807301b60c341d582d280e7209449c82e7064e165403988e716e901ce02e821d06ba0e1c0dd87c105da068c2de4033800e24e40c18b77120215cc3a4825306420adc25d80d501a21ef437385450619001e0c18b7701f62ddc2b7856b000e0eac4518b7f00f204dc084800711460eac2b5856f0306349c08f8349025201e41868073006638a46d68db5104623ec6fb81330bee379c0fa4137847203d436b80ed01c503ee5bf890101da0a2c01d8939064e254c2ca847705ce03ec49c83271202165422d83ad01b211dc076828b00760b9c0fd83870f82068c0df40fb84fe0eac4bf88a30d060874229835d00ef1e542e2400796ee06d42b5856f0ac2159c32f864d0cb2198c49c818304fe25544a98a19094a001c49c866316ee09fc4a5856b0ace0004242813700ee0c3407682530a9501de23b856b0ac2197c0c1803b0516017441c842f06fa058c12e8b7e800f1e0c217860f1636128c1be807706ae1f1c1a9881715c22dfc1c082050a7a14ec003803b051603ec5c6435785ce11dc3558b7f07da0a9c1e986510112233407341b58cc606d440f425d88ee0c842c1803b03760b9c1ae40738cbe2f445bb88410ae6238c12e86750a2a1d4c01d807308ee2dfc18887c90f8a08e421783d301120b9c46c43118642160c18881a180ba012c0d08780856f0a2c15b418396fe294c2688d27023e0d24094800b16ee0fec6d68de71b6a37d441184d303ea04e42fb81871c520d5c2b98d9b030524063db8ac711ff24e455548fd81f20492464c11f069122ee0bb87fc8efb37f41e788ba8b93232441985c90ef923ee0058df709a51f9e2c787e6874b0e9403c48f99bfa002c26a84d3079e37a46fa48f7875a035a47aca530f6910d614a828b086922ce3ff81e082b705cc0ad410196ea11f4080477d8e622dda05bc4210ec102d605b825101690b861d3878683430b842c181a0862f188418b46119066231c45945ff970604940fc42818ae20a022fec8890bf912be072877d0c2102ce0598571098e17fa0dec1bd1d8e12ba479c5b1027523be475879703fd06ae5558943027500ce0718033035523b6043870291d3025c20a48e7807607020e2c4c703890cde19b84528a6305bc2a08530832319ac0c880e291cb1ef436848db8cc61aba46cc57d064220b401d81630f010816173857d0966142410288cd8376227a201c73300ca100a41dcad915722ad20fec79703f9106e0f880e7119a106a1ebcec716fe0b5428283d70b651dae33680388d670c34015c0e307fe00bc015425f8472097a09dcb7f092204ea2dbc34b01c90f1e5a183c6894b1f3c4a086b287d30eac210876a856f))))) (q (q (q (ReplayFast.packedGroup 6 0x137c26c826082cf124418f846082bb2ddc419834082770274212875a82630acc3764005800a294c452400596fe120c002407d89ce01f40b885770b29039623483a30652083410485cd07ea0d4a002c005076e2dda03cc4b910dd00160028a53114900165bf8b7502ba059c5bb828b032e0c0c2d8813b10820aac03c83a308d21a0c49c830f000a134452f8a5d0cae0b4411e80e503c605a2002cb7f02ba12440b3813b16ea2ddc03c83a308d224e4145819705562104002868306e61b042e6841a80f32dd4145819700ca139c18185b110822c741bc83bd00f2134452f8a5d0cae04940f7869702d224f409883ed01ca00f431481e50592017203cc84109ce2c741de83790516065c155806509220c0c2d8854b08ca1a8c40484110ffa0c3c3cf816d090a0b443bd8689085e014c047898507060dec0b4894303d608042f281e5050a0afc01e827300f10b26107820b08c509ce394813082cf2ddc470815d16ea059c23483a316fe139c2d88841075a1a0c1e2884116fe2ddc5ba815d0746100c248830307660b243e987d5033a0a5411c82ab0bb616fc0f8816d0ff9059e0ae836d16ed05765bb873111c2349c5ba846d0516065c5bf80651e7a3b1c2d88d9b0256345c09a837d0efa0f3c6fe835709aa04ec4208fa91e320a0c155848f1e0a0ad449c80a709b63df40b384d114be297434b83a11d6208640ae869716ee1cc44708b75051621043ea81690472144438686c310921d5408085470a7d0576384824f1196039439183551c0a12541eb888d04de145c258815d058211f43c6415d9fa609cc3b187b91e6a3c8c34781a902ba042a0b3cb7f16ea16c45bb873108da0a2c0cb82ab091e136c05389390276210400283730e12093c47f81f111962ae412a881102ce117c1d382de88bf10ec409838114620fca0aec2550be9039634b828b032e0aac470830f0f1608f431881e308be0574072453f8ece1e2c318845e82cf2044145819705561f343448813016d00165ba89390516065c1558b770e622384032830310821f4c3ea82390da6176c41387550ffa21c43cf816d02e60acc36f81670d121b042078005098a1d9401780fe89b724e44208b1b148e234c3e987d50fea08e43aa82c0891f25fc40f4485896a1282236c84106822dda22fc6970516065c155830f0d1208f4002879f0b090ef61de813f0cf605cc3fe44558756214a1e2c4d10cae0f1434b81d10aca03e434080e30a7e21ba201c3ad16ea139c24883030b6213a425a846d0c4201c425088f701c61f6c438853b00a60a4432981ca878b297c52e84da87432dd40cb828b055611dc01d86790b1e1f9c0f287c110f61e2c17d860b0c1a18a43ab83a10ffd08fe7028355047e13da1bcc9870df50db642083c5076504ee09d8a5311490d4e24280e6802700ec00941ab8b4e079209dc36d02760de4403858280e72dfc2d8807282770db41a98b7710821f2c09d8197076504ee5ba843508d20e8c34186cf05560c3c0d584d106f20dcc42d808716fe04ec2d8823c835711a41d1868305560c3c0d58ac90d6e1a04360885b05f61734043877b05a200bc26e855a87db20243c5435390822ddc5ba86cf06da1f2c21a8b1d12fe19ec24782d707660d4c3448b7f0aa6115440443c58faa06744208b1d12fe19ec247873116ea238427085650f760aac1dc8b7f101216c418784a086db2ddc2b987cb06da294c1ee424f9082093a053ca2b014d0db65bb83c5132a0db4366812486db21045bb83c5132626540b487090766201c45542df83e21cc431084b50c0e0db416f83f2878b2ddc398884116fe23840e887cb02a2184446583c50e6220721e2cb750aca16c4155893907da1b145188a2b05820dd455c880715590dce35b8ac90bca16d434b435388b22dfa160c4b500e2226a079c0f303c9056e0078b8302b6291c4c9899502d2201c37841d59706210442841819442075209ec73108bd003e007859282672dfc31083b90aa612442748303078a19b2063c3a703e21d6a007cb770e62072c3778b7511c215945bf85b3098e06040078b770b661b3c06387d3027a04ca0c0c3b306a6100c2bf8372801f16cc2638b7f0b62072c3778b7516ee1cc4470856512721b3c31083a7027a01c427487f707660d4c2018235005606041b983ff0b0215e4007883505820a4450688790eb6288c36f80e684b7227412d45b392722afc3fb8807155908fe227823e8b2b035c33245918e8e209a2a9c8f316fd0de61bc8b7e8a2308e450540cb8f3e032a0dec1bd1e19127e6da849e8a0f182c2834017845a01942a94015874e005c261801486630cc432e878e8123024428845838f7e2b1c556406180c20a1a2bac459031915b623b80870ad903ae37480ea87933aec1e444838c5e22ea03ec4c300f9111631084b509050f261e484448adf23b407143f985ce181c1fc456d85ce181c1f84373832e197c14283730acf08d411983fe8ac338a40328e268aa313443e8856d15511536564857f064d152e4bf8b0e81d71a3c37c80ea86bb0b9c1ae440196f61cc420045158afe1ada287c5a50d39142e25a82d6897b1df46f481f4860b0e9c25e8305093914063078b1b116d06de11a81b683133af40c444fd88ee07ea262c3a910e912be56e87f284ef09dc1ea8723068d0bd607181c305e9112e31088048237046c5bf416f8a82) (ReplayFast.packedGroup 6 0x2bec52f8af30d8a1aac15f88270092040c1bd82890532084c00b80468267188402083051201040e29d8625023a122c1cb810e8083188425a804116fe05643cf8103000a2dec5ed862115fe2ddc52e8a5f0d562bec2f88939045a08d411980e114121c6415988eb0de901060028b7b16ee010427084b504661bbc3108b7f0b620c0c0ac8071090a1e7c0fb87d7143605a44bf8b1d0eba04cc13f4169800a2dec5ed86ca80831edc25a8607000a2dec11a823317b62dfc2d880711272121456388ff03660ffc25f87730db20c34020811189c60b82081c00516f62f6c36540e18cda1aba06bcfa90699034e39986ab0fbe1e6c37a40b596f61984371409591aa17ca048c8dd11e22e3a03ec72f0a9d0186403818480bf190c088876880432054092401789020b0a007c4b105590016007800504da2dda007c00f0966008400784d11149003e010800501c2003c5bf800516ee02d400b83310c3e26344c485c10801003e0028b77145e1cc401080e10c0e0e9c007807d00be003c00282af16fe008407083a7016a11a4069806080fb10941f9405f816a001401080e1001e2ddc3988a2f074e181c03e819902e2181c234805f05ba15dc06b809508f101f621283f2801f003c1578005004203843038b7712720e9c048807d0c3e26344c4816905b22b240818b77032e06e2081c6b7032206e203ec005004203845bf807d016903865c18841063102d6010800501be2dda048c2e501210086157800516ee1cc401084d1096612d460284b9096e2e0c4c58841085e061c05a8b170c6205dc5bf85b10a5e24e43bb847505f21b142738103032a039c2ac817b02c613640f0819d0aa2093c47f80e1048900865bf83fb0041040e47b81c300c100865bb82af16fe24e4002802113161b142d88731016a040c1604021855e003c5c180210c0e2dfc49c800516ee1cc441988e10e2609cc0e882b900ca0ac41d388af0912288c0e488a1021a018434042b983722dda158cb8309ce198421640b590822d0c47087130e1618f44488a5d14be218442e80b50faa17aa081c73104e6074415540618112018408142af876e2dda108c21111a903ce10880f282bf14a40af42ad8c7e148c3dc8271115a05e47d082ac82bf09c47d0815f055b0d3410442a38ec6149a14ec35709a9002e00584d4850b002c26942719fa614aa113cfd3057108267e982b083d7022c21440cf843a033a04dc09b044d01ae2a083d300d619fa014c029170502962228b82813f029404f409981360262065c64d019507563228284837308245bd41b1866a06e2018c31d07490036006803081d703ac5bf4135826a0d520cac4e7006a065415587cb0869065623487d1032a10d40df417b89a216f42e883b1106d056e2d8857482330b940f5409181221d82079c1190b2d034e06984e7075e11a40b886070f52035c33682f105ba1c1c02f83f10ab203ca007c83316ee1cc40028a2f001e075447087cb0de6056c1b241018b1e0d7205ac729080d003e002800f12721f2c2b180b4801f001417f883311be2ddc51787310e26187c4c4898d05de197c007840c816b2ddc51788070169005e32f8016816b2ddc39885d8805708cc05a4005800a12cc01540cf874a0fa2015c2df019e22fc0028939005614044198b75148e119422a8b7f05161fb42bf85a50d2e22fc0d8831106061bfc16884eb09e213bc3bf8786819f164c015c2df000a00ac06d8b7e819715ec306847b051d020e28486c0805717240028b75059e020c16f81b1019613e42d28293065224e414582ab0a2a0ab46cd812b079e21040328b7711c20bcc1d081351d620df43be8b7f1bfa04ac1ab84d50432345c09a88e1050616947c6828b1e7a1fb415a8f0500ca3df478c84bf00560cd41b38de71fa637c4702849505aa09bc28b84b104e20224693817b087a0ed41e48ebb1e463cd43dc8301055e1a4406787e3098a040403c8067028218a43fe40cf860607c43418a23141a3b1c15387e91d9e1a8c159851b019e042a138c303066a12fc2d281f10afe1a74431875702e60ea43c240cb855a2d041948005010624e416f81b116ea14543f6857f059e21045bb88e102ba0a8c3e58a53053a0984384883b0782232c3208b7f1126032c42240838626001415682df04e206c45ba851505160aac420806516ee23845bf802b816a169425f802b0752125c04182b3031a1a74318873486270014156832916ee15c43f6893902ba0a8e42087cb14a60c4c14e824f10762c5c1514329800a15fc16782df0362198c1d18b750a2a11a414586830556216c043833709f20ce4431431f86ce072a179cd3f1a7a1c8c29f42cf855a0b3c2478b76859f001416f874f16fd0ab615683b716ed0ab65ba800505be2e0c32f81b10a2a15fc16782df000a1fb45c1865f16fe17b41978335079a0d9c1d582ac859f098416783c1046621145bf42ef8b820eea16fc20916ed0b260b98158857f16e436286c0850b16042fd4273906623842b24005800a0edc5bb426185160e9c30380b70d1108263e5840082bb28ac50c8a0c822f0a9c2488116827b2924177400596ee238441987310ad22dfc0028b8302ba188425a84590a1616c42428303074e22fc303813d16ea100c14a82ab0d0208042794133873e04ca100c1f1054e0fca0aec15d000a24e45c187cb15be0bcc310829a83d7)) (q (ReplayFast.packedGroup 6 0x2ddc18185b1170620e40cb804703de2404024808912720c9c561800516f62ddc47580131706240421288390516065c31886290bb617340d38487132a264c3ac875f0d061874175847b08e220043ff889303ca04b443f40498ffa0b440b981ed003a235c14f83ab00aa06d2023c939084a00145bd828b032e004c5c184b709720c3400e83ab132a264c341863b08f611c402386170c5217343ff875909b2137c0f04047857a23a4082802f0b79010630c82c2803b022436281830d05006e5bf83030b62004c5c18839000a2dec145808f1272006c31887fd02da00742688a5d14be2be40ad878b16ee012436286ab104e0dec4388047056607ac09286d6803b2dfc00d8939008218c43fe816d02e60c0c0098b83107200145bd828b032e007416b875709660e4402784b308420c0c1d5899513261e24351863b0c16183426b84dd093622ca027c5ab016e1314017890103da0792020cb7f003618c43fe816d02e61e7c047830300262e0c41c800516f60a2c0cb80e70d0200d40fb800516f62ddc49c828b00262e0c48086d7097e01043b98239061a13140bd401b80260cf45bf83030b622e0c41c800516f60a2c0cb801b09a2297452f869703de013c00e82d70d361d5c314860d0b720e444ca82390ffe2ddc36b86730b5d013e5bf85b10036134434b804f000a2dec145819700262e0c34080e716ee00d4050857f00821dfc0b087730dae23f2050cb8314be297435580a7022a24e441c88eb090e028c4008adb0d3d006e49c8013170620e40028b7b0516065c0c38811132a264c3c485590142006c0b6850f030902863408b770dae0282027cb7f00262e0c41c800516f60a2c0cb80d908d2139c3a783a31272013c1d18491075a139c23483030b6218c435187fd084205cc0b680e301ce021c01a80490322041a027c33d009e13442de843b030e03e404381d7132618ec08c4191809a0d62027c5b10d2e013a0c2c163021b202c193408f96fe004c5c1883910a22d0c0c2810d09a2297452f804f127200ac5bb404f8606013c047836300921d5a047c3ad09ce11a42d8800516f60a2c0cb8359011e083401a8397073601343d5808701c605cc0b08533040e1dfc29e858d0c31023e18780e70d3614cc04785b902e60eac2b7410d821a228431a87a2830b004c05a41838daa13120bdc6c5010e1a1a037c2a300dd003e78c82b5001d05de5c18b4304a2061a056c4dd0865029658e88391682152a030c993132a18cc05680608107004c1d5847705ce0294190857d02e2020a052c0131706294c05281090f6a08e20b8c38d113d020e5c18a5310722d0419e8811010500360448013170620e40028b7b001a11dc27e86830cf60b24262415f948e200a0accf811f4216a4113833f041205e2069cfa902bd013e2d886970606124423480d30072154c18780e710b6013c03c82e5010e0bd205acb83168602d2070c2fb0ead034e1d18682816b02d45c1400996760022067cac711120c9a05ac98b030d02960098b83000a2dec5bf80cf010e13f441c86dc80bb2e0c4c58a53086d00ae35587ea801f145c0074017841205e2009c4b5127200145bd80170cc22f6c0098b77143609fc4bf86210939008e399805c802f004c0118005002e2dec14582b716ee065c4bf881f01b21f7c41c83b905b602d42f382ab16fe1ff4248815b0f3e07fc2254023800a2dec01183bf014a00ac18640a5800a005c5bd828b0046065c1df823104f600bc0f981e48047029430340139272008c0028b7b0026035406887a8802700145bd81590046173c324865516fe005c0cb85e100260e9c145819701a6234408c84d901c10566011800516f6056406a80d10f510566002801716f60a2c5bf8023032e17841748193055208d42eb8013074e0a4c06987a911a200bc26c84df0ab5038626f83c10a3e1ea2069c2ab074e167c2c3820f0d6e060c0f2888305c2110401e8a2305d60e741714023800a2dec00b8b7f0b620c0c01186210516065c15586070056056418682dd05c1008e0028b7b01a6198417482a1117e20e401140d3800a2dec17482a116fe0a2c0c986ef046608d4070802396fe0c0c2d8800516f6188401183a7002e0a2c0cb8b770556181c45f8b4102b209840f882bf0d7e264c06986b507e505660b685410a71008e49c84b5000a2dec0b886610c420e9c00b828b032e2ddc5bf84e90b620c0c03884a102f617540ac8733061a1fac011817682b305c40bd85d516fe16c425080710c4205640028b7b17b6005c1458197044a07a40c1c2ab11ae0b820bdc00516fe2dec0b88bdb0abe18845bd81590516065c101822482e300145bd819702e205ec2f784cf099a1b920bdc1cb000a005c5bf84e902e22dec2d884a100e218840ac830305160e9c0cb8b77046a1774070817b0e660c343ba802302ed05ee002820305d105de15584f30402039a0b8c00516f622fa009c3a70516065c0c18013069e162446841698c060a3a020c0d5066a06ba00bc4b5008216ec00b413391e228c42574041800a2dec310829a802f005c5bb813312fe00145bd80410cc2207a020c017026601040028b7b02d203642814169800a2dec14581928267001445f8b7a802f12d400b41038c9218141924017874e01043108b77000a2dec0e5849d0caa19245bf85b1060601c42428141107224e40998aff14ba) (q (ReplayFast.packedGroup 6 0x46626183bf03b1005e45682a30232035c00b41359d8e1a2a074c5ad054a21aa066c0cd01d21e4444b404995be0122099c34904220072096c3cb1192127a06bcfa101ad04a67d481ac82333ea413841179f5209f2086c1350785040e27b83c281fb03f45ba40d18cbe034207dc10317050166327805881ef08a42ab40099466002204fc425013d03ce570843881a3131c06840f183760402072c5a1020100365c18b1d10720032070c9870a3103461908750819f163c176404b8f2a00b201fc04b007d03162bf84b30db502060b1808081430cd405083fe814b3c6415a863e8143019c472409b948e209204bc62f013a109442b80ef0f6502465c181250169023e12f8b8281072e0c47a8b4107de294c3e38239030d01e61b5801880e707f4067402b9f1a0a0c291802a80df2e0c41c8b1b06761fd2031c93904ae1f8c35a406197062c6c07d405988ce0a3434940559e320ad418d404f8e5a1f3c354403f807e0792024c4bb0ff61f92023c84f11dd01063e58ab915b60dda015cf7d0506056200ec3490445006607080e680272e0c4c98492801f2e0c4c58868801b2e0c5a1800e800b00340098b8316fe00145298482800b004c5c1800512fe2c7439c400596fe00340098b83000a294c241400596fe00340028b7b00322ddc150828b032e004c5c188a3013a007411280d500560eac0da80470d0618b430d847108f603dc364402b801a2dfc241801317062d040c3401d801a00645bf800516f62ddc45184831272004c5c18229003a00ac4ca89930f2500665bf800d00262e0c00c8a530905006600c8b7f127200145bd800d0516065c0098b8300820354068873316ee1dd42418049132a264c023804f03361e4a027c2ab07561ccc34081f105ee0b943c482d3116a182c30682a70936095c3ff8a2303ca03c41fb4049801a2dfc0098b8309062d040c340479326265449c8ac70c760dbc0308ab480832dfc49c800516f60034150828b032e004c5c18225045208ac241802b008226544c9879280832dfc0028b7b0026003414581970542089439f8482805712fc359401f81c61314460401980262e0c41c801914a607e40028b7b001a0a8414581970e362dfc273866b05fa12440098b830032294c37588390b7624e402e82ab01ca08bc0b1810c803704bc1f74019801a120c5bf400f92f210c2006c013170600345a08a53107200145bd828b014a10ec0c388130c1e264c49c800f0032022421286830ebe1d6417582dd0036007c07b830d021205841a1855b1592031418a401f802600345bf8b8314a602940078019011220e45a088130876183c212875f0eb20bac00d868308f611c40028b7b16ee017458b81970b620c0c02084b30056082c107801f0cd219643ff861700c6026a015c13312722dec14581e510fe1e74475802a8083004c0068b8314a62d0449c8187132626543c9402b825a224a00fc2a90c3207a434a401b958e0dc4014401980262e0c0068a53014a24e441c8b41102610ec30780b7000a2dec14581970032004c5c1800d1272094a00cc6890a9a1ada007cb7f00262e0c0068a53014a24e45a081871326265441c88130876183c05b800516f60a2c0cb803b08ee13f40d58087010618ec1f380f5005100365bf8013001a1ebc5c18839001e07e452e8a5f16ee138435585ff0fae045c40e80f5000a2dec3fe816d09a20c0c16880131706297c0b985b1027e0e7c31b878b0d7a286c1ac8073072a17f2007c013001a2e0c41c86310f8500360028b7b16fe006c00f8b7700320c0c2d8828b00262e0c49c804709a2291c52e8a5f03de1aac0208629001e3ea42bf80cb001a0eac11c868301ea11c416587ff0fd2015c04b80590ee605841218299058500360028b7b16fe006c00c801f0112216c49c80131706011c52f8b7714ba1aac020800f1f52032c314802b1e32291c7be83030b6213440f78f3d05061c8c15a8ec71e0a3e3441c83cf1bfa38a433d800d14122c5458b8eb11a2e28c40e383491bce0a746938129031603cc3be85051be217dc13786bb0a2e03ac75d84b10c7e3b3c3dc851b115a3c347d08f1f10e601ba020c00516f62ddc212830300262e0c3fe8173003a0eac34186b50595003e0028b7b16fe006c00f8b7700262e0c0238a5d0032022442d8a5f0d5624e40158a471efa0c0c2d884d103de3cf41418ec71e0a3e341e78dfd051638a4314804907561a0c23b847b08e20b2c75887ff0fd2015c02c8d2711920a740c5800f0f4a01041cc400f8a0a09bc007868f111a17dc3be8de702510126318801b0032007c044885b16fe00145bb80131706011c52e8a5f0d56029c49c802b148e3df42688f3d05063b1c7828f8d10720f3c6fe8e290cf6003458a8b171d620d246f3829d0252062c3be85f707ae2234137800f0d1e06a408580910be9011e5bf801b127200145bd8b7700262e0c02384bf00922dfc18185b1008e12cc0f7800516f6032c2bf801b0032007c044885b12722ddc2128013170620e414581970c6218a42ed84650b9a069c4ca899309fa1d643af868305d611c43ff804f05d612cc2bf8939000a2dec145819700262e0c563837109f608e40f381f709da2202027c8d703ca078403c8535005e13ec0b287730f3e2a6c21f80970fd20b32024c7fd02e6007435980970369011e009801b016a2dfc49c800516f6) (ReplayFast.packedGroup 6 0x1fc41b4887d0bd202040634011874e181c05b828b0c4e08b4451862b093a221407d801101aa00bc28f865500b6079420584df052e039c10f88d0803f004c030801312722b7c25682210005004e5bf802b1272000c3178f8d11463ac479e80051b5a0c0c5bb8d2711d60f2c0968165117e026c41c81831efa3c141418d1700c6366c14580f70d42013c00f807112720c0c5bb809b00c603dc00f88a30c5e013c145822d0c0e004c3e681cb1c52158404c40139b5a349c1e5816503160c0c5bb809b1a2e0a0c49c81831e0a3df4096862f1f1a0ad478c8f3d074e181c22e813b016e046c0a2873d04ce040c2fb82d50e0212c429180131b3605fc1e480a500ad01c60388e290ac21f2c020873102a2093c0ae88cb04aa121c5c783810c820dd421d83ab132a264c2688a5f024a16bc366803d020a02745bb88eb110e1cec0a5840e813b1fbc44b84990d7e150c213811280e3062c76382b51e32046c45887010962005c3dc80a50d1e22342fb810300e2043204cc83104ea00fa00fcb770c5e0974362801e809f0a2c3d0816309a2013c2de401f8c5e228c04e8089084a1b5400f4071817a0d1a031c9390c5e1edc56380a30dae004c024846f17ea093407740578f7222b406b811702f204a47cf867d0e4a3c7c20b8ec70d15004e49c862f0f6e2b1c05186d70092004c237402b96fe02140014013849a1c62001cb7f1272000c3e5801315be00ac00187cb00261cb40328833127222fc259825314a62d0411d854d034e2044159828b0e860694370887d03e221ec5bb87e907e500ae4618083088e188414d40139d6200140018303002600ac7be88bf050601047c68dad079e37f40058d170266007425e82191066237c3e58939056a3c6479e8b771a4e0edc3988709049e05740c18d9b119609547828351090e17e405d8641092a224c3d182d50f3e1c0425880570c8209541d386210d7e0cac1844057802e1ee405283c9076a379c13b402b80820c0c032883311be1f2c49c833b0302234c2b1813d02422e0c45b84bb15c21cdc3108071062e0d143cf829516ee0e9c0ae8641112a0acc35f80c707b20f84342401380060194002802b000620cc3e589390302004c26380050cbe188400187cb12722ddc3988709052a075402b8b770e62131c2d180710cbe13040e28621074e0c0c0328233046a098c050815301321b6c45c817d0af20a9c0578291141a105451186df0151015e3a280b280272e0c19e8013148e12ac40b861104aa029c5bb402b917e015c45f8065005602cc4bf859080af2ddc25985a3060620cc46f87cb12720edc3988709049e05740c185c3052a15fc370887d03e2015c0f8893903061cc4153871f141a1ecc51186c1050e1a0c3078be7010e063418780190a1a16741af87ac80af018c3188487017e042c04487cb0e120a544198a5d14be015c1d5867b0d8a219c07e81370645015e39884190d06015c511810501561442085c59d102e0e0205fc631096620cc34e882f0f3e078c54f81550249018e0f88303031a104c0b98062815700f4252404f8a9a147a015c5a3097e12cc1d386210896197c038818d03620c7a001ce2912722ddc001833b117e026c41c8a4703062c6c22a8465005602cc00987f501561aac2d780f50dae00f4027818909ca13c438b404f834a0a2c2b5855d0992132c3de871703be0c343728087039a014c511871904ad00ae19d804e80073ac40028dad079e37f4005818b1a4e04b41e584bd0bee0b545bb8939056a3c6479e8f7d117e0a0c0c18f050e0212c4001808f1f1a04440028b77117e000c0478dad1a4e04b41e584bd0bee0f3c6fe8eb1017e12cc0028eb1060622fc0478f8d1efa3cf415a8dad079e37f4005818b025a0f2c25e85f705aa3c6449c81831e0a1c04258883902163b1c446868f014a1ee4456802b0e4a3c7c20b868b10ee379c30440bf9a2e36b46938d9b0d423e347be8f3d056a002c0c582d51e322ddc49c88bf03063c1438084b1079602ec43b83c9014a1ee4456802b0e4a3c7c09f84a91bce02fa088c0170f7202941e488771bce1822047c83915be294c5a0817b04b21b740c3808f10be264c1ad85b680073df479e82b51d6200146d683cf1bfa002c0c58d27025a0f2c25e85f705aa3c645bb8939117e060c7828701096220e41418621096a044425a8621074e22fc41c830311d624e43ce85bb14a609a412c854d05661afc17688710846107c0f8849b0006174c08f801b13261ac2088cf8d0a4602cc68b80c31b361a8405d8877079202943dc88ad01ae045c0bc81291f3e19f43928f1f027e12a46f380be818724e436b80a312021f940928afb0f3e0612059c607096a18841d383030cbe13042d184bf0166030c18f8235036e028406a84a3005a044208fc03505160694065876d03c9033601e82c50ee502fe6d686a1061602f413b40bb823e199c27a40b9817e02ec05c88eb019906262d18392830b23ac346410b8b4623ac0c28307021617e431880c2830b17d422686310a8614da093c42b06d20924093418392fe13fa0bdc8eb0e09047e693811f047e2dda0b9ca230dbd00a601487b715be0d6a047c7c70f9e023a055cb830156211c3fa416d96720aea0b2c387050904ce0998386825b04b41c3415b89a2294c5c1822d114d05665298993132a280c3c940e181c22e0a09fc1890379)))) (q (q (ReplayFast.packedGroup 6 0xa45bb8b83000e0eac00a800112fe11a45bf8993000a265409786af08d61a0c043828708421cf47be8dad001e0f3c6fe800b01b2059c758818b06220fbc15a8f051e3220e414588eb002e24047638d9b025623541c3877d0bee0b544468701003a18c42fc83071bce1a3c30480a510ee063c345801a803b003c0028dad1706001c1d58015000225fc2348b7f1326265409786af08d61a0c043828708421cf418880d90516005c4808d9b025623541c3877d0bee3b1c30e88eb07de0c0c41c83cf1bfa0124693879f0d42096c183801c805319b42de879506d20424033823916ee0084181866f05160364120805908d216bc366803d018210242e3810505660c3c0a686ed012608f2003c00716fe00043a7804116ee1f2c5c18839049e1cc43848475119609542438374800f2ddc5bf8015000a003c000831101060c0c5c1808d0d5e0cb419983a308d238a42488839079e37f414580d91b5a001c007800511d62dfc00a80010622020c1818b83011a11a441c83cf1bfa0a2c06c8dad01f2021c00b89010bb63b1c6cd86ed0256014c69385e3025a1a84554877d009217dc3cf825b060e07e400e400786d219b42de80671bce055c3be85f71a4e001c0fc87c309c21a8c1f28016800f000406c8b7f02ce3ac40028dad0016062c16a82b51e323c1438083a308d21a0c181866f00b23df43578b830796182443b83c9014a063c003813f095200a4318867b0c52121c58b8b1500be345c18540298cee04d420b40218b3614ec11e401d81b2059c758800b03160b547be82b5074611a478c8f050d060a1c210873d11aa13d443b80eb0d161c04052818f0037105c003401794ba297c07e85ae802b2e0c007800116fe262c41c86a5016a297452f874f16ee004e0798b17107223ac35583c708ea19044308adb15721f84289400f96fe0024000400780aa0c44003400980d21aba003cf8d1efa0a0c45680d280072d0c41c871301710006000847700062dfc01d828b000e22fc00188df0011001e076858f00ca19e40e0821d08a601dc0804003800622fc003897f08a1001e00088bf0006001c2dd801516fd000e5bf8003117e00040038b77002a25fc40f4003917e2ddc001897f103d000e49c8001000e2dfc08c86210f6e12d400788bf02be005c00180a300260c32001c2e70c0e12d4310806b05c200dc23b83a707f2108c20f802b01d2000c29d81410c95005e5bb88390185004e25d8544801f2dfc00380d10001001e5bb88bf000e25fc40f400780422dfc45f800108ee0a2c01d809b0036134401880cf002622fc00d8a530506297452f86ab1f1a00840028b7f01363df449c8dad0002003c6f38157056a3c141c78f191c52001c79e80a31d8e12ec00e850503ea1c042fb84b1002e1ee405280eb01ba0c0c04b80f70051004e076830d0cf20704009401b804222fc0028b7f01363df449c8dad0002003c6f38157056a11dc782838f1e3238a40038f3d12020c9c7638d9b01da255c4a985050256129413f87e30e0226544c982390d0612c400d86390f063e3425d8283002e1ee405280291bfa1df41e788eb0f2e17dc12d80eb068e0252014c303007611dc451862f02de004a011cf8d0506005a010c0010afa2dfc23b84bf004600045bf88bf0dae00a45528020805300145bf800108ee1b5c19088bf005e00145bf8029010900be047883911d612cc181802114be2a7c09282390e3e1664153808b101a07ec123867b1041008e076882d051600ec0d2830d02c6013a010c1fd107211dc3fa86d300de07ec0448204801f22fc4c5802310721a940078b771072008447587e110c20f1a011c00116fe22fc0118b77127228bc38f8939131609fc0108032804722fc0008477051600ec011858f05ce01744c583210b46032c06284b3034a05c432c802f003e2c6c318838a80472ddc0118774809f077c19081a101fd00be17381010376058c0f3821500f6141c1c4402b88fe162c3248168802b163c01d828b01da181c1738477074e00542b68795043a079420580e480270874078401180ea110a001c9391202028c26884988003000c45f80010eee2dda004c8410b961d0a000c003000201740008003117e262c00483ef1272294c3e3832716ee20a413f894901610026004822d0501002600180130003000c45f898b005e22fc41c8003117e00440158b771272262c13f87750e5600841938b7f12922ae45108a190e661b140048a2f00fa188c11684b505162d0c47587130c82225c3cf87970cfe20a423980010e9a049c2d68649039d00be5bb8775145e01f439580908057004449c8003117e262c41c80f316ee1dd413f88eb0e56286451083c70042190455c8326803f1e840c64011917e000c4c58b770eea28bc03e87330e5602440088b7e8027037c5bb40118cbe03142b384a68007004c0088003003e230c06d8b7e803f2e0c11682210e82229a008cb770022004c0418b7f0006004c0ad893900222e0c2dd854d1146007c14581090f8e210c3cc843f07fa1dca00fc01300222e0c2dd80031146007c0ad82391682061a00fc0f5019a1292008cb7f074e007c30380030442004c0ad83dd0f8e24e43da8123016e184c145832715862b243e884490c4e08b4451813b002208e413f8a1915be05b41938ac90f6a181c41c8b410c820c0c41582b30e1a21c43c982a70002) (ReplayFast.packedGroup 5 0xe1c043877d0e0604e400b84051a4e1a842278dad1b3604ac46a84f502c63c64145852f107e01b413a81db1bce38a401d83d510ee0f5c75884a907921c0409f80a50011007e21981f10b9a1f6a00bc1630516196c32780d9119e09ac4058215042e123200acb7700022dfc001849106060a2c06c801508b600d443c802f020900560008b7f000619845c1866308d20e8c49c808d0d06007c4758839002a18c41818013075a0a2c06c830f047a1e7c0c286f505661f7421081f10a920bb42a6812501ea038c0438016805f009c1c2402d825623541c3877d079e37f424a827909e9008e000800316fe1244181845b007100560008b7f0036000c3308b8308d212441d18683003e004c14583030cb6193c29685370d5a092c0c6853b028204743a588a1006a005416140138026008c25d800100061984331893909a2111c3e787c702ed004e5bb802300020e8c23480030cc2198c5bf8683002600ae1d6830301b218bc45181430a6205d43ca8043005a01e2011c02316ed00a607181610e3a218a011c001000619843318b7f1272006c01184d10a9a0084009402380020e8c23480030cc22e0c5bf86830516196c32780d9003e2d0c45e879f047a0504418830e80430eb4234828b0606036431788a3028605bc0ba87950a3e00b4056401f875a036431780f71146050c00f866d0095006e00080030cc61edc563801b097608da00dc00300021984331801b00462dfc18184d1170612443db8ac7163a20e4006845708b625fc11b80390cf6180424c401b96ee2b1c00080030cc611a45bf8491074624e419386611706028c00d86830f6e0b1c181802080472e0c070807280372b1c20e893901460c9c25d84d10035008641c8a5f09a22b8456d84bb08b61b5c35581150072049411c8475061e1c3432084990c621e8a00dc491060618bc45185450ed6007a009cb83131624e40238839016a1a9c52e8012802b09940f2400f8cc225fc5c14009831e015401140078002000c33087c28007000c003800116fe185435740078396000e0038009170600045bf830316ee20e447580030bea19c43188130801300045bf8008800f2dfc000800712861aba003cb83001e0054003801b16ee00045bf87cb00b2237c41c8a050b9623144ca899313f60c0c248828b01b20084084819f02c208e42d786cd007a04140f281dd029e01fc2c386ed0c521232010cb7f00021abc196833308d21f2c41c88df06060a2c06c866d037e021c01e801706460d2c43288590b3a04c4064401d8cde00845c6401b9c522e0c00383ab00022dfc00a80d912fe27ec4c98995140a04bc23486af06220fbc199832d0d06)) (q (ReplayFast.packedGroup 4 0xe8c49c808d000a2c74181800709a2153441c854b00221a8a003c001000619842348b7f000a0a2c06c800d000e1f6436f87dc800f00045bf80030cc22e0c41c8303000a0c3c29b8631000d00461f183df10da07c2004c001000619843d7800596ee00140098b7f0002000c23483ad00360a2c32d864f001200d400a819f034606fa004cb7f000a166c25d801300020e8c2348003092224e4341801b05160c0c32d864f061e0024268851d0a4215442a686ad0d7207c404f81630021002600080030cc22e0c331846916fe12441d18939011a1a0c187800509760eb400d828b060620e400b800116fe006c00186611706198c23483a3127202343418005005620e425d83ad051603640b182ed1592144c55680f90e1a1f44004867f0c621e8c450844303a60dfc2cc40178d361c3c0f880190c1e021c351836b06c210c43ca8043005226542aa4015892200fc0f2874b043601443ed810f0c2e0f42005c03508d20a2c06c854d07b61f4401f871d004a041c0b080870ee10026036816b0d8e0792002c0230002000c3308b8316fe11a400a84d11072004c00f800116fe006c001866117060014331846909220e8c49c808d002a13442a680211b5a0f3c6fe800b064e301400986831efa0ad47828d9b02560a2c181844f02c62354016851f10aa) (q (ReplayFast.packedGroup 3 0x24e41d68007006a002425d800b09a2004c022800d07be0fac3ed81070a4a051c0a4801c8013001c01a8b7f000211a4248828b0606036400484b9007219b40438107004e01341bd4009800e00d400080030cc22e0c2348b7f09220e8c0028b1d05160c0c32d864f01b220e400486310d4614dc1f28141020d00260078430800f001c00080030cc22e0c3318b7f074624e40468005002a134428e854d001200443564015800e12ec00080030cc22e0c331846916fe24e40468005163a006c14580d90026011441c800d17ce0f7c3ee87db0cf6261c2898ac90dbe2132009c41d0055001e00080030cc22e0c3318b7f0922) (ReplayFast.packedGroup 1 0x2de45ba800116f61f2c2008b768003000400186610cc62e0c0028a53168205640c34005800a006c145800116fe0c0c00186610cb6193c33180d908d2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000800080060000080800010000000000000a000a000000010200040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000800080060000080800010000000000000a000a000000010200040000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000800080060000080800010000000000000a000a000000010200040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 45, 52, 85, 87, 101, 103, 156, 175, 183, 205, 206, 219, 235, 250] 0x4000800080060000080800010000000000000a000a000000010200040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j7.mp hpred)
