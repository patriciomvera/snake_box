import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1616bb296)) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1aa1d42a815) (leaf 0x11620c05803))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ee35c63857)) (.fork (leaf 0x1ea1d432855) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b6334658c3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x18bf102ae)) (leaf 0x1822f45d8b5)) (.fork (leaf 0xf617c2d81b) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ce394718a3)) (.fork (leaf 0x18628c41803) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1c2344678c9)) (.fork (leaf 0xfa1b43282d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x15a2944682d) (leaf 0x14267d4f8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x172ede2a0)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfa1ec3585b) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xe21a432829) (leaf 0x122814))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1de33c5786f)) (.fork (leaf 0x1722a453889) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1aa324628c3)) (.fork (leaf 0xbe16c2b81f) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x10413f) (leaf 0x1ee39c63867)) (.fork (leaf 0x16626c49883) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1aa34c62855)) (.fork (leaf 0xf61dc39853) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1468dc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 50 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(inc h 62 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 55 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1686c9590)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0xee1642b817) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1f23646a859)) (.fork (leaf 0xfe1dc2b837) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x19a32c4684d)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1161ed)) (.fork (leaf 0x1111a5) (leaf 0x13e8cc))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x17e2ec5789f)) (.fork (leaf 0xc21742a81d) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ca38c52865)) (.fork (leaf 0x15e2444788b) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ae35469853)) (.fork (leaf 0xfe1bc3384f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1f23dc738b7)) (.fork (leaf 0x17e2c45782f) (leaf 0x148689510)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17e6f52a6)) (leaf 0x1f22e45b839)) (.fork (leaf 0xc21642a849) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1021fc3783f) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1de33c6388f)) (.fork (leaf 0x1d61bc3582b) (leaf 0x124818))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ae33c648c7)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1de3b47586b)) (.fork (leaf 0x13225c4a889) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1be3646b857)) (.fork (leaf 0xf21d439865) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x85)) (.fork (leaf 0x1622bc48831) (leaf 0x157ea8290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 52 5 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 58 7 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1646c1298)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xbe1642b853) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1dc39867) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1b633c6588b)) (.fork (leaf 0xde1a433847) (leaf 0xc4581300))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x2bd)) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1d639c718a3)) (.fork (leaf 0x13623445883) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1a233464851)) (.fork (leaf 0xe21bc3382f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x145683504)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1776e75cc)) (leaf 0x1722dc5a839)) (.fork (leaf 0xc21642b849) (leaf 0xda19426845))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x10817b) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1be3446788f)) (.fork (leaf 0xf61b43584b) (leaf 0x123816))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1ee3d479873)) (.fork (leaf 0x1d62b4558a3) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ca354668c5)) (.fork (leaf 0x1be17c2781f) (leaf 0x11a804))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1f23a473869)) (.fork (leaf 0x1aa2d44a815) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1aa3144a855)) (.fork (leaf 0x1e61ec39833) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1e22c4578ad) (leaf 0x15369f28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 51 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(start h 6 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(prev h 56 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x16c6d129c)) (leaf 0x16e2cc4b837)) (.fork (leaf 0x1ae15c29817) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1021e43a859) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1da3346288d)) (.fork (leaf 0xd219c32829) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1de3ac738af)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x12223c46889) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1021c434831) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1857032aa)) (leaf 0x17e2ec5589b)) (.fork (leaf 0xf61742d84b) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023846f8dd)) (.fork (leaf 0x2022043c841) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe21b43582d) (leaf 0x12589a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1da2b45582d) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1a232463889)) (.fork (leaf 0x1ca1a432845) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x17627c4d88b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee35c69857)) (.fork (leaf 0x1ea1d439865) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x6a054)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(inc h 53 6 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 60 7 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 45 [46, 37, 61] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1626bd296)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12222408809))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf21dc39837) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1d63346588b)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x2b5)) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1b616c2981b) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1e6394718c3)) (.fork (leaf 0x15226444809) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e234467851)) (.fork (leaf 0xe21bc35867) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1da2f45682d) (leaf 0x144681286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1518f2)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xb215c2a849) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf61cc3585b) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1a233c6588f)) (.fork (leaf 0x1d21a432829) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2023c4768b1)) (.fork (leaf 0x1762bc568ab) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x19a31461845)) (.fork (leaf 0xbe15c2781f) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ba35462855)) (.fork (leaf 0x1e61dc39853) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023f4768dd)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x150e9a28c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 50 7 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(start h 2 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1696cb594)) (leaf 0x17a2d44a835)) (.fork (leaf 0x1ae17c2b853) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ba3446688d)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1e23bc738af)) (.fork (leaf 0x16e2bc548a7) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x17e2dc5789f)) (.fork (leaf 0xfa1742a81d) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ea3b472865)) (.fork (leaf 0x19e27c4788b) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b635469853)) (.fork (leaf 0x108a0f) (leaf 0x128820))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14968b514)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x181efc2a8)) (leaf 0x17e2f45d89b)) (.fork (leaf 0xf21642a819) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x2022043e879) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1d61ac2582b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1e634c59873)) (.fork (leaf 0x1d62ec558a3) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1ca1b434865) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1b22644a889) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1b235c4b857)) (.fork (leaf 0xfa1d439855) (leaf 0x12c828))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x5602c)) (.fork (leaf 0x1622b454831) (leaf 0x15aeae292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(prev h 52 7 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 59 7 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x165ec4298)) (leaf 0x16a2cc4a835)) (.fork (leaf 0xbe1642b847) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1c23646a859)) (.fork (leaf 0xee1cc33837) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1d636c6588b)) (.fork (leaf 0xd219c23827) (leaf 0xc658523e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1da394668ad)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1822fc5b8af)) (.fork (leaf 0xba16c2a81d) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1e63ac718a3)) (.fork (leaf 0x19a2b44688b) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1de1bc35867) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1f23dc798e7)) (.fork (leaf 0x17e2c4578a7) (leaf 0x146685508)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x17aeee2a4)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1b21642b849) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1021f43a83d) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1de33c6584f)) (.fork (leaf 0xf61bc3584b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1d62b45588b) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x19e324638c3)) (.fork (leaf 0x1021842e851) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f23a4728a9)) (.fork (leaf 0x16e27c4b893) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x2023f478881)) (.fork (leaf 0x1622bc54831) (leaf 0x1488e0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 51 7 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 57 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x16fed829e)) (leaf 0x1ee2dc4b837)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1021e42c839) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1da3344684d)) (.fork (leaf 0xf21a433849) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1c631c61883)) (.fork (leaf 0xc217c2b81f) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1de39c71867)) (.fork (leaf 0x1a22c448889) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1e635c69893)) (.fork (leaf 0x1e61dc3a873) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x112a23)) (.fork (leaf 0x1de2fc5782f) (leaf 0x14ce92522)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1887092ac)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xbe16c2984b) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x14622c41803) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1c2344678cd)) (.fork (leaf 0xfa1b43584d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1f23d4798d5)) (.fork (leaf 0x17a2c45682d) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x19e334658c3)) (.fork (leaf 0x1ca1b432825) (leaf 0x11d88a))) (.fork (.fork (leaf 0x103145) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee37c6b897)) (.fork (leaf 0xfa1d432855) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x2402803004003004)) (.fork (leaf 0x1762d4598a3) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 54 6 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 61 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x161ebc296)) (leaf 0x1762dc598a3)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ee35c4b857)) (.fork (leaf 0xf21dc39867) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1d636c668cb)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x11e80c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1c629c51883) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x18ff1862e)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1b616c2984b) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1d6394718c3)) (.fork (leaf 0x15224444809) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1a233c64851)) (.fork (leaf 0x1da1b43284d) (leaf 0x12689c))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1da2f45688d) (leaf 0x142e7e4fa)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x173ee02a0)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfe1ec3985b) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xf21a432829) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023c4778d1)) (.fork (leaf 0x1722c454889) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1aa334628c3)) (.fork (leaf 0xfe17c2d81f) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x16a2644a893) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x1e61ec3b873) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x10ea1b)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14fe9828c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 50 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(prev h 63 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 55 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x168eca592)) (leaf 0x1ea2f45a8a5)) (.fork (leaf 0x1ae1642b817) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1be3746d89b)) (.fork (leaf 0x1ee1dc33857) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1da344668c5)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x120810))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1e23bc758cf)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x17e2ec5783f)) (.fork (leaf 0xba1542681d) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x19e2bc4888f) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xde19c2782f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1de2c45782f) (leaf 0x148e8a512)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1548f8)) (leaf 0x1722d454839)) (.fork (leaf 0xf21642a849) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x2022043f879) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1de37c6784f)) (.fork (leaf 0x1d61ec3584b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1e638c69873)) (.fork (leaf 0x1d62bc5588b) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1ce35c648c7)) (.fork (leaf 0xda1a432845) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1b22644b889) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1ee3646b897)) (.fork (leaf 0xf21d439835) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x87)) (.fork (leaf 0x1822c4568a9) (leaf 0x159eac292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(prev h 52 6 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1656c3298)) (leaf 0x16a2cc52895)) (.fork (leaf 0xb215c29817) (leaf 0xda1341680d))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1b235c4c859)) (.fork (leaf 0xfe1dc39837) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1d633c6584b)) (.fork (leaf 0x1ce1bc34867) (leaf 0x11f80e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1ca29451825) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x63e)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xba16c2a84d) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1e639c718a3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e234466891)) (.fork (leaf 0xde1ac3384f) (leaf 0x12789e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x145e84506)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1528f4)) (leaf 0x1822e45b899)) (.fork (leaf 0x1b21842c857) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x1021f43d85d) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1de3446788f)) (.fork (leaf 0x1d61ec3686b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1d62ec568ab) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0x1021842f851) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1e23a4728a9)) (.fork (leaf 0x16e27c4c897) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x2023fc78881)) (.fork (leaf 0x1822c4578a9) (leaf 0x1546a128e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 51 6 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 82 [81, 114, 18] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(finish h)⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x14f8ee)) (leaf 0x1ee2fc5b897)) (.fork (leaf 0xee15c23817) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1021e434859) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1da3746684d)) (.fork (leaf 0xe21a433849) (leaf 0x121892))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x19631461883)) (.fork (leaf 0xc217c2d857) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1a224447889) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1b635c69853)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1de2bc5382f) (leaf 0x14c691520)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x15687c)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023846f8d1)) (.fork (leaf 0x20220430841) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xda1ac3284d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x17a2c45688d) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1b232462889)) (.fork (leaf 0xda19422825) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xf21d432835) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xb215422815) (leaf 0x2102202402803004)) (.fork (leaf 0x16e2d459893) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(pinD h 61 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x14c868)) (leaf 0x1e62dc598a3)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x15222414809))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf21dc33837) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1d633c658c3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1da3ac6686d)) (.fork (leaf 0x16a2a4528a3) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x2b9)) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1b616c2581b) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1922a444809) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1c2344668c9)) (.fork (leaf 0xe21bc3582f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x144e82502)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x176ee65ca)) (leaf 0x1722dc5a899)) (.fork (leaf 0xb215c2a819) (leaf 0x20230440841))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x10317b) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1de344678c7)) (.fork (leaf 0xde1b43582b) (leaf 0xd259d338))) (.fork (.fork (leaf 0xba13425845) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1d62bc568ab) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ca31461845)) (.fork (leaf 0x1be17c2b81f) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1d239c728a9)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ba3544a855)) (.fork (leaf 0xf61cc29833) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1822c4578ad) (leaf 0x1478de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(start h 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(prev h 56 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x14e8ec)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1ae15c29847) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1be36c6989b)) (.fork (leaf 0x1021e43b839) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1da3446688d)) (.fork (leaf 0xf21a433865) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x2023045e8b1)) (.fork (leaf 0xfa1742681d) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1da39452865)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1e635469893)) (.fork (leaf 0x1021c436851) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17e2bc5388f) (leaf 0x149e8c516)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1558fa)) (leaf 0x17a2ec5589b)) (.fork (leaf 0x1b617c2e85b) (leaf 0x20238440861))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1be35c6789f)) (.fork (leaf 0x2022043c871) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xe21b435865) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1d62ec5582b) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ce35c638c3)) (.fork (leaf 0xea1a432825) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1d638c5586b)) (.fork (leaf 0x17627c4d893) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1ae34c63897)) (.fork (leaf 0xea1cc32855) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x5d03a)) (.fork (leaf 0x1e22c456891) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(pinD h 53 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x14d86a)) (leaf 0x17a2e45a895)) (.fork (leaf 0xb215c23817) (leaf 0xba1540e815))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1b235464859)) (.fork (leaf 0xfe1dc33857) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1da374668cb)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xc758723e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1ca2b452825) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xfa1742d81d) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ea39471865)) (.fork (leaf 0x19a2b44888d) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1f23dc798b7)) (.fork (leaf 0x17e2c45788f) (leaf 0x1448d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1538f6)) (leaf 0x1f22e45b899)) (.fork (leaf 0x1b21e42c857) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1021fc3d85f) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1be33c6388f)) (.fork (leaf 0x1d61ec3786b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1d62bc558a3) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ce324638c3)) (.fork (leaf 0x1021842c821) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1d239464869)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x2023c460881)) (.fork (leaf 0x1822c457831) (leaf 0x156ea6290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x150870)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfa1ec3986b) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1d21a433829) (leaf 0xced96242))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1de39c678af)) (.fork (leaf 0x15229c52889) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xbe16c2b84f) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee3bc73867)) (.fork (leaf 0x13625c49883) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1e636c69893)) (.fork (leaf 0x1e61ec3a873) (leaf 0x129822))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x15787e)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xf617c2d84b) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1e639c728e3)) (.fork (leaf 0x14624c41803) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1a233c66891)) (.fork (leaf 0xda1ac2682d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x17a2b45288d) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1d633c668cb)) (.fork (leaf 0x1ca1d432845) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1e23b4758cd)) (.fork (leaf 0x17e27c4b81f) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1be35c4b857)) (.fork (leaf 0xfa1d42a835) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14b8e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 55 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(pinD h 62 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1616bb574)) (leaf 0x1e62d459893)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12620c09803))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1ea1d432835) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1d6334658c3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1da3ac728cd)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x18c7112ae)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1e63ac728e3)) (.fork (leaf 0x13224444809) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1e2344678c9)) (.fork (leaf 0xda1942682d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1da2b45282d) (leaf 0x142e7e284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1736df2a0)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xf21a432849) (leaf 0x122894))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023c4778ed)) (.fork (leaf 0x1622a452889) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ca324628c3)) (.fork (leaf 0xbe16c2781f) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x10813f) (leaf 0x1ee39c53867)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xf61dc39833) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xb615429843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14f69728c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 50 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(inc h 62 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 55 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x168eca29a)) (leaf 0x17a2d452895)) (.fork (leaf 0x1ae1dc2c857) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1b23544c859)) (.fork (leaf 0xee19c2b837) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ba344668c5)) (.fork (leaf 0x398370680ce18823026) (leaf 0xc8589310))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1e23bc758e7)) (.fork (leaf 0x15e2a4538a3) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xc21742681d) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ea3a472865)) (.fork (leaf 0x19e27c4888f) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1b6354698c3)) (.fork (leaf 0xfe1bc3382f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1622bc4782f) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x154878)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xc21642a819) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1de37c6788f)) (.fork (leaf 0xf61ac2582b) (leaf 0x124898))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1e638c698b3)) (.fork (leaf 0x1762bc5582b) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1ce33c648c7)) (.fork (leaf 0xea1b434865) (leaf 0xb8569236))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1722644b889) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1b235c63857)) (.fork (leaf 0xf21d439855) (leaf 0xf15db256))) (.fork (.fork (leaf 0xba15429845) (leaf 0x7)) (.fork (leaf 0x1e22c457831) (leaf 0x149862)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 52 6 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x164ec2298)) (leaf 0x1e62ec59893)) (.fork (leaf 0xb215c29847) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1dc39857) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1d633c6588b)) (.fork (leaf 0xde1a433827) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x2bf)) (leaf 0x1121bd)) (.fork (leaf 0xc21742d81d) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1e639c718c3)) (.fork (leaf 0x13623c45883) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c234466891)) (.fork (leaf 0xfe1bc35867) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x145e84286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x152874)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xc21642b819) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ba3546685d)) (.fork (leaf 0x1021f43d875) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1be3446784f)) (.fork (leaf 0xf61b43582b) (leaf 0x123896))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1762b45588b) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1aa33462845)) (.fork (leaf 0x1021842f859) (leaf 0xb4561234))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1d239c64869)) (.fork (leaf 0x16e2644b893) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1e61cc29833) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1622bc56831) (leaf 0x153ea028e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 51 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(start h 7 (by decide))⟩,(bitC h 29 1 2 (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x16ced229c)) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x1ae17c2b847) (leaf 0xda19416825))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1021e43a839) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1da3746688d)) (.fork (leaf 0x1d21a433865) (leaf 0x121812))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x18e31461883)) (.fork (leaf 0x10615d) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1d239c718a7)) (.fork (leaf 0x16224447889) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x1b635c69893)) (.fork (leaf 0x1021c428831) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x15e29c4782f) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x185703604)) (leaf 0x1762cc5589b)) (.fork (leaf 0x1b61742d84b) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2023846f8d9)) (.fork (leaf 0x20220438841) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfa1b435865) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x17a2c4568a5) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1a232462889)) (.fork (leaf 0x1ca1a432825) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1b627c4d88b) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ae34c4b857)) (.fork (leaf 0xea1cc2a835) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x79072)) (.fork (leaf 0x16e2d4598a3) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(inc h 53 7 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(prev h 60 7 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1626bd578)) (leaf 0x1762dc59833)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1322240c809))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21dc33857) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1b633c658c3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1da3ac668ad)) (.fork (leaf 0x15a2a4528a3) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x2b7)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e6394718a3)) (.fork (leaf 0x19226444809) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1a233c48851)) (.fork (leaf 0xe21bc3584f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1da2b44682d) (leaf 0x144e82286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x176ee62a2)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xf21642b855) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1be344678c7)) (.fork (leaf 0xf61bc3686b) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15e2b45588b) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ca354628c3)) (.fork (leaf 0xfe17c2b81f) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1d239c728c9)) (.fork (leaf 0x1aa25449815) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3746a855)) (.fork (leaf 0x1e61dc39833) (leaf 0x12a824))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023f4768bd)) (.fork (leaf 0x1622bc568a9) (leaf 0x14785e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 50 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(start h 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 56 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x14e86c)) (leaf 0x1ea2f45a835)) (.fork (leaf 0xae14c23817) (leaf 0xba16c0e81b))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x106a0b) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ba3446684d)) (.fork (leaf 0xe21a433865) (leaf 0xca58d240))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1e23bc678af)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1ba1742a81d) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1da39462865)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e6354698c3)) (.fork (leaf 0x1021c437869) (leaf 0x1288a0))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1de2bc5582f) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x15587a)) (leaf 0x17a2ec5989b)) (.fork (leaf 0xf617c2e85b) (leaf 0x1b235c2c857))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x2022043e841) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1d62ec5588b) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x19e31c61847)) (.fork (leaf 0xea1a432845) (leaf 0xba56d236))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1d638c6586b)) (.fork (leaf 0x1b22e44c889) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1ee35c698c7)) (.fork (leaf 0xfa1d439835) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xea15429815) (leaf 0x5b036)) (.fork (leaf 0x1822c456891) (leaf 0x15b6af292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x165ec4586)) (leaf 0x17a2e45a8a5)) (.fork (leaf 0x1ae17c2c857) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1f23646a8c9)) (.fork (leaf 0xee1cc2b837) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1d636c6584b)) (.fork (leaf 0x1ce1bc33847) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xba16c2681d) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1da39471865)) (.fork (leaf 0x19a2344580d) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ae354698c3)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1622bc5388f) (leaf 0x144858)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x153876)) (leaf 0x1722dc54839)) (.fork (leaf 0xf21642b819) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1de37c678c7)) (.fork (leaf 0xf61bc3582b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1762bc558a3) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ae324638c3)) (.fork (leaf 0x1021842c851) (leaf 0xb6565234))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f23a472869)) (.fork (leaf 0x1ae27c4b893) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12b826))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x2023e478881)) (.fork (leaf 0x1822c457891) (leaf 0x1566a5290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(prev h 51 7 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1706d929e)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xf21a433829) (leaf 0xce595242))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1fe3bc738af)) (.fork (leaf 0x10d1a7) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1c632c61883)) (.fork (leaf 0xc217c2781f) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ce38c53867)) (.fork (leaf 0x12e25449883) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1e636c698c3)) (.fork (leaf 0xf61d439853) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xae15429843) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x188f0a2ac)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1b617c2d853) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1d639c728e3)) (.fork (leaf 0x18622c41803) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e2344678cd)) (.fork (leaf 0xfa1b43582d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1da2c45688d) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1b633c668cb)) (.fork (leaf 0xea19422825) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x105145) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfa1d432835) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x640a813024043084)) (.fork (leaf 0x1762d459893) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 54 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 61 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x161ebc576)) (leaf 0x1762dc59893)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x820c416811) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf21dc39857) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1b63346588b)) (.fork (leaf 0x390360680ca18822024) (leaf 0x11e88c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1c62cc51883) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x2b3)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1b61ec2d853) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1d6394718a3)) (.fork (leaf 0x19224444809) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c234467851)) (.fork (leaf 0xfa1b42682d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x17a2b44682d) (leaf 0x1438d6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x151872)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xc21642b855) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfe1ec3585b) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1d21a432849) (leaf 0xd159b244))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023c4768d1)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ca334628c3)) (.fork (leaf 0xfe17c2b84f) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1aa2644a893) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ba35462895)) (.fork (leaf 0xee1cc29833) (leaf 0xeadce252))) (.fork (.fork (leaf 0xb615429813) (leaf 0x2023f47a8ed)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x15069928c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 50 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(start h 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 56 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1696cb29a)) (leaf 0x17a2d452835)) (.fork (leaf 0xbe15c29847) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1ee1dc33837) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1da374688cd)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x120890))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1ba1742a84d) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x15e27c4788b) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b635469893)) (.fork (leaf 0x1de1bc3382f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17e2bc5588f) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1816fb2a8)) (leaf 0x1722d44c839)) (.fork (leaf 0x1b21642a849) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1be36c6789f)) (.fork (leaf 0x2022043f841) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1be33c4784f)) (.fork (leaf 0x1d61ec3582b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1e638c59873)) (.fork (leaf 0x1d62bc5582b) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1ae33c638c3)) (.fork (leaf 0xda1a432825) (leaf 0xb956b236))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1722644a889) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ee3646b857)) (.fork (leaf 0xfa1d439865) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x4e01c)) (.fork (leaf 0x1e22c4568a9) (leaf 0x15a6ad292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 52 7 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩,⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(inc h 59 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1656c3584)) (leaf 0x1ea2d4598a5)) (.fork (leaf 0x1ae1642b853) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1c23646a899)) (.fork (leaf 0xee1cc33857) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1d636c658c3)) (.fork (leaf 0xee1a433847) (leaf 0x11f88e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16a2b4548a5) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1822fc5d8af)) (.fork (leaf 0xfa1742d855) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1e63ac718c3)) (.fork (leaf 0x19a2444688b) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1a233448851)) (.fork (leaf 0xde1ac3382f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1ea3545a875)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x146685286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x17a6ed2a4)) (leaf 0x1822e45b839)) (.fork (leaf 0xf21642b849) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1151dd)) (.fork (leaf 0x1021f43d83d) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1de3446784f)) (.fork (leaf 0x1d61b43582b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1762b45582b) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1151c5)) (.fork (leaf 0x1021842e859) (leaf 0xb5563234))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1e23a472869)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x2023fc60881)) (.fork (leaf 0x1e22c4578a9) (leaf 0x148860)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(prev h 51 6 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨(up h 43 [44, 41, 107] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 57 6 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x16f6d729e)) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x1ae15c23817) (leaf 0xea1941a825))) (.fork (.fork (leaf 0x720d412815) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1021e434839) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ba3344684d)) (.fork (leaf 0xe21a433829) (leaf 0xcd593242))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1de3ac678af)) (.fork (leaf 0x16e2bc53827) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1c631461883)) (.fork (leaf 0xc217c2d81f) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1a224446889) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1e635c698c3)) (.fork (leaf 0xee1d439833) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1568fc)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1b61742d81b) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x2023846e8d1)) (.fork (leaf 0x12622c41803) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1a233c668c9)) (.fork (leaf 0xda1ac3282d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1da2f4588ad) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b234464889)) (.fork (leaf 0x1ca1b432845) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1be35c63897)) (.fork (leaf 0xf21d42a835) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x610a212422843084)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 54 5 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(pinD h 61 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x14c8e8)) (leaf 0x1e62dc59893)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x19222424809))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21dc2b837) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1d636c678cb)) (.fork (leaf 0xee1bc34867) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1da3ac5686d)) (.fork (leaf 0x16a2b4528a3) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x2bb)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1d639c718c3)) (.fork (leaf 0x11e23445883) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e2344668c9)) (.fork (leaf 0xe21bc3384f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x145683286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1776e72a2)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1b21642b855) (leaf 0xba15426845))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ba36c6685d)) (.fork (leaf 0x104a07) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1de37c688cf)) (.fork (leaf 0x1d61bc3686b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1762b4558a3) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1aa334648c5)) (.fork (leaf 0xfe17c2781f) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1e23a473869)) (.fork (leaf 0x1aa2644a815) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea35462855)) (.fork (leaf 0x1e61ec39853) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1622bc56891) (leaf 0x152e9e28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(start h 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(inc h 56 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 74 [76, 106, 10] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x16bed029c)) (leaf 0x16e2cc53837)) (.fork (leaf 0x1ae1dc2b853) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1be36c6589b)) (.fork (leaf 0x1021e43a869) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1da3446684d)) (.fork (leaf 0xd219c32849) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x2023045c8b1)) (.fork (leaf 0x1ba1742681d) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ea39462865)) (.fork (leaf 0x19e2bc4780f) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1b635c698c3)) (.fork (leaf 0x1021c434851) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1de2fc578a7) (leaf 0x14585a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x184f022aa)) (leaf 0x17e2ec5989b)) (.fork (leaf 0x1b61742d853) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x116a2b)) (.fork (leaf 0x2022043c861) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xe21b43584d) (leaf 0x12581a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1da2f4568ab) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ce35c678c7)) (.fork (leaf 0xd219422825) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xca15426845) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1b627c4d893) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ae34c63857)) (.fork (leaf 0xea1cc32835) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x6604c)) (.fork (leaf 0x1622b448831) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 53 5 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 46 [38, 14, 110] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 60 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1686c929a)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0x1ae1642b847) (leaf 0xea1541a815))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1dc33837) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ba3346584d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xc758730c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x10e1ed)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1ba1742d81d) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ca38c62865)) (.fork (leaf 0x19a2b44680d) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ae35469893)) (.fork (leaf 0xde1ac2782f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1de2fc588af) (leaf 0x148689288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17def42a6)) (leaf 0x1722dc4c839)) (.fork (leaf 0x1b21642b819) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1021fc3d83f) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1be33c6384f)) (.fork (leaf 0x1d61bc3584b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1762bc5588b) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x19231c61847)) (.fork (leaf 0x10218428821) (leaf 0x11b806))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1d239454869)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xb215429845) (leaf 0x5)) (.fork (leaf 0x1e22c457891) (leaf 0x1576a7290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 52 5 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 58 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 99 [100, 97, 35] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1508f0)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfa1ec3985b) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe21a432849) (leaf 0xcf597242))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1622a453889) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x19a324628c3)) (.fork (leaf 0xfe17c2d857) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0x1de39c63867)) (.fork (leaf 0x1a625c49883) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1ba35469855)) (.fork (leaf 0x1e61d439853) (leaf 0x1298a2))) (.fork (.fork (leaf 0xae15429813) (leaf 0x2023e47b8d9)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1578fe)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1b617c2d84b) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ce394718c3)) (.fork (leaf 0x18624c41803) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1a233c66851)) (.fork (leaf 0xe21b43282d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1da2f4568a5) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x19e3346588b)) (.fork (leaf 0x1ca19422825) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1be27c4b81f) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ee35c63897)) (.fork (leaf 0xea1942a835) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762d459833) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 55 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(pinD h 62 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f445ff4339a01a14cc8074337a0a6180482a433592e631ec4b84333842a177a198d06303a64192197c91d124e25b2196c2c916d50cae39a883a85d3241451d42678302099c174432991f60bfa193c74d15f10c965338a3a864725e44bd8bfe86432e6c5d38bfe863f239c4b4431d8a0e314c284431b83d62be218cc17f0b2e07c218bc96b195625a218ac185058d0c062918c590a490bfe4d88a5f147d0bf6450887885f72fac5d6883a85f326ec0cc42f796161d34179cb3705e323f457942ef8bb22fca175c5030a16021c29781ac85d32fac5d7883a85cf06dc387870885c705fc28e42e197e60b6e5c28b6c85af1cc43de42d5836e1c3c3a8870885a7113422481ac85a3002459c8ba517a50b3e5f98b7b17320b2a166c96d195225c2165cb7117e50b265498a9503310b1e4be8977035d0b1652c8a6117fd0b0e5248a4317fd0b061ed83dd032d0afe5f58619015e09a215cc12b025a06b2158c3d707aa065a139cbeb04e630f413742af87960f240cb422f933208ba14ed085212907fe0ff8ee0853707fc76f429183fe3b72146c1ff1db5046608c8df4850b04646f94281823237c213ac1191bdd099608c8dec83af075c6f3426383ae3792130c1d71bc509760eb8de084b7075c6ef41df83be372212cc1df1b8d095e0ef8dc484a7077c6e1424783be3702122c2291ad5090e1148d68848308a46b3423f8452359211ec1fd1a9108861108d388477088469b4223844634aa115c2231a5107b668d822b03da343211cc22b1a1108de5f0871e846b28e46588a3c846702d4264811c846326c4117ca5f146d08b63e38c7b0f8908961e88196842f1f2c38b879483ff3b540008ed680670474019812283df024c04441eb952e2a640cc41e38776112417f844083bf36f40db8dbe83af376c6ee81818e6e06045f5414b9b9630d46e641199bd206fc6f5410982123652005c00b1b4a36540a5800b044e08a46d281191ab635ac6be800b1b4e36146c7414b9ade30b46b841199b2a35446128d52801708b408c82291ada089c6af82251a9e088469f814b03be078c0f581ef03ae002c8499091199d002e0058cdc83af075c67541ef83fe33d20f5c1ef1a05078e0f58d1283bf077c691414b842e34c208cc229044e07f411082231b02360c6b78d711ad6356c6ae8d511a9634e4695811903da078c6858d0d1a0e33ec0a58cf88233346c08c8d14845b36146c9422b845633dc0d88cf88457078c67d42299ac206e46b1422783fa08946a641fd844e08a40fe81ed03c6347468f8d171a1634346838cfb029233e2114c2231a59089e1108d3a844b089411182171a5d08961108d3c844734940018d26844334cc0d98d34842f077c0fe8d2083bf07ac0ef8d1083d707bc0f58d0083df07fc0f78cf283ff07fc10b9091211e333210bc00b19b507fe0eb8ce883fb077c0f68d0e83bf07ac0ef8cfe83d707bc0f58cf083df07bc0fe908f211a332a0fec00b19b107be0eb8ce683db077c0f18cfc83bf07ac0ef8cee83d707ac0f6908d211633220f6c00b19ad07ae0eb8ce483c7077c67681e303d642248438cc483d7002c66941e383ae33820efc1df03c6422c8448cc683c7002c66a41df99c6075e5f18cde80172f7c6684009801231d400541d5801231cc00541d3801231c400541d1801231bc00541c1801231b40054007801231340054005800a303c00341bf800a303400341b9800a302c0034003800a302400340018002301c00141b78002301400141b38002300c00141b18002300400141af97ca2f845fd41ad97c62f7c5fc419997c22f945fb419797be2f8c5fa419580162f74004419380162f6c004419180162f64004418f80162f5c004418d80162f54004418b94ee002a0c4c8f3000d061e457800a830b1d1400341838e86001a0b9c73f000d05c6382800282db1b8c003415b8d7e000a0a9c6bd0005054635c8006829f1ad4003414d8d66001a0a5c6910005052634780028287000c3408000827b000c33f80008277000c33e80008273000c33d8000826f000c33c8000826b000c33b80008253002433a800a82370024339800a822f0024335800a822b0024333800a822718dc00441118c6a0022087c62d001104362d7800881eb136c00440f389b20022076c4d50011039e193800481cb0c8c00240db86420012065c31f0009032618e8004818f0c6c00240c586320012061c3150009030616a8000817f0b4c00040bd859e000205dc2cb001102e61638008814f0b1400440a183320012047c197000902360ca8004810f064c002408583220012041c18f000902060c6800480ff062c002407b8312001203cc187000901de0a8800080eb0534000407382960002038c0cb000901be063800480db0314002406b81860012034c0c10009019e05f800480cb02f4002405381760012027c0b9000901360438000809701ec002404780f20012022c0770009010e0398004807f01c4002403d80de001201ac06d000900ce0358004806301a4002402f80660002016c031000100ae0178000805300b4000402780560002012c0290001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x9d412e82531ba108ae2188dfc813f08fc211809f047608ac11c84588b6f01245f345b595161c4c28943b5876a2faa1eec1b3015e0f720aac1b7035205e40aa45b38002242c47488bc811306cc04880888b632fb4450847c88f3185c23c441d800210722d7c1b702be05522d6c1b3019e02bc04445ab88fa2fb22d4cbf30bda17721a7c34f17e50de60db83788b4306cc1ee43a98a620ea2004c00917a5166e5d58baf17620b8c5f5435380120d4a2ccc00917a5085e10b8be88b1f2fcc5c18a8916d914d62c781d10a6a0e742da4587887e316422045858886308c21e41c99472320c51f419b837e14c40ba81f302ca066a0e3cbe9038e30c40e4458397e6176c63485d886df0dbc09240cd837203322bec5db17e515e62ea8bf28aeb17745f9456f90862faa2b4c83f17d515764208bea8ab71e5c5f4454d800222f20eac1d50cb503fe07f8be68a9721ec5f6453f90ee2fb2168ca6505a10b6600082d88a7b25145f7453992862fba270c1b702a907060e084e08a6706cc044410382062f9a07dc0fb17cd03f607e8be6820304045f34037836200da28dc1bf033514660e885b4839b07345f44517838e2fa203ec00300f9070e0e18be88a2b07245f441cb83962fa2289c1b70e1109b61368bea84df09bc5f5426b84d62faa138c27117d514463ca8be88a1f1e3c5f4450d927a2fba27fc1d5179913f64a08bee89f72dc45f944f980122f4a27bcb6b17e513ce43e8bec89e32dbc5f944ef96da2fca275c5d717e513a60d986c289cf21d45f642578012198a120c5350a722ff2024c04917de1a7c5f4422384ae088c6d98dab1b5204cc5f3422384822f9c6c28d89044635bc06a8d7087133e6c1c48f9c89cb2fb443b8c9510f507160e28be889bf0d041a3819689bb2fcc5d683fe89b7188c0bf822889b328dc6568a3c89af0adc02e811c863338ac3e98e2c8097012c01e831889ab06c447f86ab0d29134e59884d195ea32bc577445988b2346219bc33720b1131e19b9056848309046cf409f813e3512211c4231aa912fe0d281a7044912de5f580b5056e09a225ac93f17dd12ce73e88511cfd12c67cd8a111f3912be23084cd0e02047a256c91b068628e2253c7e1041a06bc252c0050359128e75d84611d71127e7458e8d1cfa39fc7388c4b1cd1126e7a4897f1e95125605b80b3091320ec5f540f997ce03ec61480f88903228443a447d8dea21d223cc3110a4d11c60bf852488330b1c20c81ae88d705f444d8bea88d32dfc5bd8bfe88cb167c0d0856a88c7242434c893c88c322945f6435786ae2fca22ec7350f79090e0b583ac847b1da43b58198845316941f6422783621a520fec7650eba06620efc52d0639075e5f5872d109620fa0a5c9a71346066208cc1211846049a084c44b088e2ff2083cf49074e3d2a06fca3b196a28da005c14b08ba04640eb82211bb2077c121823d001607f411382291b7236a46dd8d6f1b0a041c6b78da91a82037c5f341079a9235740848d6f1b52041c6a841099ad635646b48d7f1b1e04246d0423d847a35e46c28d8c848736141218d8f1b46002c6dd445d8862380a0a5ce171c2a1174702814b1c0d11761108dd504c60a1412cc4311c01088612c845d0482368c11082431b2111766db82411b3a36546da8dab185e36a2120c2211b0a3632111c1ed1ae908860f6823d1af507b6120845d08c20884111845903d9118604f8d4688bb108c6ab44599a2a1abc68b40079d8e001c76444579e06001478244559e22246c78944519f9a13347e5444fa0560eac8164437a0ea075483b4245a0fa002483f4243847a35fc1228423044e356a11ec243086e027c11e44378846356204fcd4117ce027c6a144319bee2fb43b68df8885f3bdc1898ef484d309a45f5442d85f206644858a3688532fac39a889b1085108e6a880b71aa50bee5f5873511360bea210c2e50a191076184834105b110664678944882f213442582c6882b2bd46598af0882725fc5f744118a6614820b9c7bd02e61f02200c20d03850ffe5f98b6b196e2dc2112c3cd04490ff65788c9715ed0fd65f98bab151a2daa1f7c439018a10fa1f6c3110a390fae5428a8703310fa63c88be887cf1d5c5f643e58422084c0cb43e197d206845f4816303e6072a1efc17d04d10f76109808887b715dc28143d98a0a0f4e297853103590f1e2b8857b17f90f0e4c88997035d0ede2f685de876b09a4137807f076709ec0d643b1813a03ea1d7cb0312062bc21d6c24d183609421d5cb0d17dd0ea60b2831c873714c40b2850887330c1c29783978a4e30ec290434f877a0d3a1caca5b14ca2ffa199c61b06650e4e4de86f7146d0e3e03d81ac85f326f417c403980722f9a1c6c90103310e2e5f6889d10f50e2650a8a13035d0e1646485ff08090e0e42e8bfe87032a44547819886ff38c4723437d9cfa09fc73f43798e221c221bbd03d03a240fa1bacf9b089e3e721b9c2b7024d0dc61de85d886df3084090436d9eda3e0a1b5c74d166e23f457943699fae07047ec4367966e2be21aed05f06b90d962f785d886c721145f5436191c606ba1afc8fb14750cc6198906886bb0cc4833435b974a2e645ff43598bda17721abc5dd188e17521aac84b10890d4e5d288a717a50d465f4879103061e3a1a7c5ed0bb10cae5db832a869b1024629840a867b2cdc579433b8f9a)) (q (ReplayFast.packedGroup 6 0x1c5c10b8c770ab5022e052808a8ee315b45fe4009974e00223b7c7cb035d1db619c90148ecb0274385475fa002404a3acc1750a620c023abce7d10b639fa2fcc5f903a91d4636583968e8f3dec3a2cf8f1f4507b66c281ec853b012407d409f853a012404f474383720b1a3a0cf291e791cfe71587e91c591cf657684ee8e7703fc01f80fa8e730264226834c83f738ac0fd8e2c88bf3e6c22f8f9c8e6f2fa40d6866900821ad2369c1eb0da5189e313861909e11cb62908c570a491cae7f890008e43025c1e9471f96160eac3808be88e3b02dc244414d88ba1cd40a647198c4a185c27847159ca6396a388cbeb0e5215bc0c287c48e1705a412547098bde177a34ec97d0d391c1e09283ef05711c1654b86f08e0739f442f8e7e8e0305a428440099666002237fcb0b15e11bce186851c8de323142a646ed868a0cfc0cb46eb81520332374c96d194e25ba1b5cb0b06d51b9e77182f51dc91b9617281968dc73efc2558fc08d9714b436546e18e6a2cc422e814d829a1f12368c8490da110660d78419119e1b6e63b85388d732fac42586b88dab144c0cc46d383321c3428946d1909e2ffa33bcf931f4d05460a8814f0f8d022e045853280c3018433b46cf858e06bc47089728d9b23bc597897288cf119c0d646cb8a562ff2363c84d035d1b1672d8e708d3b2fbc34e8b0b0d8712d465184fc8b2314ac2c885248d83213436b855c8d7f2fac394884b0add1af62f984ea88cb15dc232458b8b1615aa25bcbeb0c4605fc25b46838d062faa06bc0d701b2065a35dc1990d36089a35cc72d0add1ade442874910fd19f62f6867c8d6b2fa428b8c3303991ace176844908191ac62ff834d0aee0e6c16946a997e6186c1ab465b858e216432d46a78ec6139a350c4e71922152a34fc21b0432198234dc75f0eb6066234bc1a5032d1a5626080d309211a4e3a9874f03311a4634c82268d1f00ec1d845a182ba05ec27043d187a2035c2d0468d8ec22cdc577468b8e9e0de21aacbeb0e5a0d52344c1af058e238c4b94687918e1532342c8850eaa21fa20cc41917dd1a0e36a884d06c632342ae467994fe19e2300c6010bda13c2340cacb159a06ba33fc8c70b6519f630084ee8cf71d545828af88cf3232c2d943b197ce0a8c1d84677807603640cf80368ceb0c3416c435986b22fca339c89d17d515e65f9861b0af219c610f821d032d19be5f382a3012203ea336c2e505b105e60bc84e08cd7070c61f81c48cd307cc0fb81ac8ccf027420246658eaa2c2c20a45a1816602442d0466397e62e0454184ee8cc30d241a581968cbf2f9c024865701f6027232eca891516066232dc32310a60b1a32cca8911ce153232bca4f17dd19567d383748ca72fb43a4888509e519465f6875f0df2139a327c52d0c16149a326cbe70206307407e464b8c4605f428e463b813203fa31ccfef20050a067f28fc3050118de7cf8fb08c6b3ddc7c546339e9e3d92318cf251e7108ee7928f3e83ff08ec0ff462f9d063a62316ce831d3d18ae21b8e6c8c53395c73646219cae39ca217c42f1c8d091e1238e228c2b382c71144a7848e387222bce0b1c39115622784571d09113e21b84551cdd10de21b844f1cb110de21784371c9110c600088e912e6249445e442f84ca10c47194265848e099470f41ef8366004c15781ee848f096c1238e0c88471f6410284a686ef1d6c54081b70e621c4c3844267816e1184133422b97721c820f6c1ed1b3208ac2178db084b707b412d84231b350cde1bb833688b3116419b460fa0164062306d009203118267f58ffa8bef3fac7fc45f19f760a422f5cf991f59178e7cb8fac8bbb3e647d545db9f2e3eaa2eccf6d1f09175e7a28f5a8bab3d1c7ad45c79e8e3d722e1c2751e61001e75280068b833a9c00345bf9cf63a3a2ddce791d1d16e673d8e90850b393c731400b801638fa131c00b1c7907b613181ed1aed098e6b98d8a848b41b41224259a0da41c2110c2211c4d08e61108e24801708840058e28844708e470742218b7209641428263044608846eb45b98472384a263c2391c2109168378244866341841984337a09e0cda251d04b098d0dde814837688b3409c1bb429ba04a0a6a228d02305350a467e48290851b3f1c14643699f8a0da42288fd086d30da47ee42759de209d2130ceef04c10976776825c83ff3ba40ff40079d6e001a129ceb504a508fe759823e84773abc11d44579cd6115672a844f9c8a10de71784319c3609961238e0884b736bc1154247885e10c4132825b1b9e36b41234431886237ea217cd97084735cc6c3409f9a0e027a14ecd05013d091614e8245086e41ea122c24521050a7614e8423086e41e2211c24521010dde1bb903b089e40ca1bbc37720890a6e14d9039089e40c214dc37720850a4614884511fa90a461b48fe0851b0a342288fd2851b0da47ef4281850211447e7428186d23f6a13ac275050210bc780428188ae3c3a13ac4551e3909861308275085e3bfa13ac4571e19098622a8f1a84bb0974130842f1df9098622b8f0a84bb115478c41ff83fe09742178efa84bb115c78441ff88aa3c5a003c1ff000e128c7624007800e3b4a129c29b04a6128c7614253800e3b4211fc291047e128c760423f800e3b3a11dc28d0476128c75f423b800e3b3211cc2390502088c6e98260847310c46ff422b8456) (q (ReplayFast.packedGroup 6 0x2fb42de85c50b9e0a9c41886f90dee06641f3882c90d72ebc5ba483786261612416c90b0a9a239c475858487cf1be40db86f703322f9c17a888910cd0a9e1538be6871f10fc62a843c854f058443a887f105a06dc43e82f900e617142e885cf054e16f42e8886b07ce01ec29f816f01390a9e5f481a509c22dd441b84430186139415385770396010c1c748758c9221f403985bd0b9e22240db82f910ea08d2444c40d183a101a43fc1b70c9221f417c84cd09b22fba416c64910fa01cc2de85d10b9e20b40db82f9046a291c5f7482d91123074203882d17060bb403d887e91130274204482d97da1df45f4882d09c921fe5f481a50aee057c18e84e1010206b402182a709c921f609c813517da17442de887d17d21a4c29f887e90e704e409a887317d921fe5f38263105921f60d2815d09c22fb4235865090f7195c51c4879816a10fa43bc05906dd21d65238bee907f20fc5f64873910a1a4c29f4871970a2dd2437cbad16e921ae2708bed08d61a82433c8c517dd21960bd851c90c7015c0d64861816e02d417d485382c2092a420c8ed0a9910b65c18b74814f08c452f8911085901ce05388410b7a17142e88072905b22140b0816e84db2fac1388c2104d91bee37d883b0ff51df60ae820b8546092a103c1610a0501ee5f6888509c901de103820b021101d6482877c80e701d45f3807b00ee01cc416407597da214c0d2807517d21d8c0ac865309e62234125485382c213822a9cb0b15f101ee03b807317da05bc44288890086072c03d82d282df0aac125415988c2226c42940a790822fb431e86430b7a17142e885530aee2fa40b784e10896219408d88610d421bec37a8be71032056405382b301722fac41c824e82b32fb408c874909e622340ac88630c9921962b6810890c700c4169486188c2226c429c85317d5210e5f684610d4105be03988610aee2fa40b782d317da22145f3856d10852186126824b017615b408442fd8e920bf242ec657148e101242cc6f90dee0e3242bc9010a9920e641c8bec82df2fb40b7883917d5214e05a826890931bec41d8102908b1d242884843821205142728bed0df61bd4084884317da00c432680bb014e194c44d8beb043a186c05a826e908704642308652908302745f3483f9136194241bcbaf106d20f65d58b74907704b45f348399136194a41bc80517d520d65f3888511122fa402080fc906705ac28a4517910a222428b40538242014c08e482d905a1382418c6f905f120be2c5803307de06b2416cbed08d61d84279482b975a13da2c5c12b0156048a106c56d0b1508167158e2d040a08340d648298992208e05a8438838b07140418516903b092c042824e903304bc0988bfc902f039c0d646b791421ada40ac06f00d20922196cbf3175a0cb2409c499095628fc47d8bee84b704cc12d480f8bde085a201c80f0805204604e87f30bfe203e6308404901b17cc20247d794ce1bd451b47d18cae13342368a3e85fb1bd417e46e385ea1f5c2a645f1965625ec37444c78dc617c2140cfe30dc60a021b4c6e306d111563e884c683ff1b9c0ff425d8dce097204fc7d1013e115474f42618dce09822e1c6e70b8508e63e8823884471f441114247813e1f4412342218fa20882315c7d1013e18aa227c7d1013e113a253c09f0fa2129a3e6c09f0fa2115474c442f8fa2027c21742658fa2027c132425b8fa2027c12d41ed8fa2027c0f644378fa2027c21b8e72850b002c14244598f9a116219bc7cd066d0a6e3e6829a88a31f3422846099fc618222fbcfe30bed0a36371828c85231b8c7de829090173f8c7f348099fc63fa230fc61f0b26131415d864704ad201e5f3812d0082040a402c17d09c11bbe37789bd146d200e0cb822510030c3421c4043838a010c0e5448189022fb23ffc37d1d151ff64338865035d1fee0808c1101fd1bc647486f08ff3034c09147f787720b4c1a647f58d5a2cf44b4445b9cfa0a6473f445388a6116c5fe47f3813a17fc20147f197e62ebc27b47ed97d62eb439a856e8fd712641a647479ee60dd43a347e997d6188c0bf826a8fcf2fb41c5889d192221d23f2c09f0fa2099418c837e8fc7297c52047df948e28e23eecbe701fa306c08047658bfe1d923edcf3d1e3e3ca23e5c33109460d743e547d791f223fc0cc47c7897a0ee421c4263813a2f9a005c7d104c61f5c70c87d50f8e002a3ebc23900151f560fd8e048fa3372c0b58dcc8f9b2cdc81a409f813e2f9a371cbe70dc51f2e83982448f8f088c11047c580a6013c07f47c397e62eb454682ca8f830c6470347bf8622165428e47a797d200ec2bb81690389015602a8039006d1e7e5f9861706b1169e2d3859715e51e7625084a917f91e6e39c86b303591e660b982c68f2f2eb45468b748f2b169c2cb8af68f270c1c22485848f2322fc46e854c826736ac0998da88f1f126424842d583320e0439982d481df03dc07784048d831b045f5478d80be1e0a3bbca8316e90c3e16c8777061e1e2e59b89688f0700ec01b478197e62ebc278477f8b2e15aa38fcb030e3d1df658583268ef72bb427b477997de2c3425a4723966e1ab44b44189896a062428646d3833207f439186d28eef0c2c16c477587a60c023b9c08f03591c5e3e58729045910665f782c708311b6e36d853c873f0e7c0d642178c32177a052cbe90f96) (ReplayFast.packedGroup 6 0x19241e7870890cb0c4443248298ed2144a411cbe9008200d40e14539809214e23e3c1ad05da0baa3c2cbe7025a270a257c62310450d7e02389c2844f0c44311882883fb276c54189d311862cdc3e383c1137a0be40fe8af317ce0eac06a86ab044e2cdc0698c29107e13942738beb0f0a188c05a8be917de24cc496835f099a12bc4e8843900b224c24efc44d0156161a498c31312dd1f1e59b89d30f8e07f457980d511860664355822717ce034c11a893317dd1f1e5f389d31186035409a8b3717da1d8457988b111362fac31180b50f8e034c6148931046a12bc26686af139e0c4c4b7892717dd277611f8e871d391f1e18887c7139e133449849db8d1a2fb223bc0d50cae11dc11a49d98776065a4ebc3bd0c1127560e2882e939f273c21c49d3952e1a345f649d1875218224e7cc61087518261698793087e02ac0d6440d82be140a036c40500da10322d7c17d0b5d08fe304823e83ff18240ff42538c12094a2e0c6090b81001e3048006806713041dc80b50b0e00cc16949cd8bfe05a428149cb86220cd2461c13b1532230a4e4ca8d165e2bda21ec43f087a13341898972938f037402e8036938b0c4423c80810a3917a62f481d493872f9c020864c93731cbc2da48c3966e230a435c9b110d526de2218067087126d630b862509f50b6e5f989a505b526b65f989b109ed23ce54388f29343086c1eb80b10111265e0b385310a111c56745818909661c524cac0630231264e2ff824a93232fac44d81990e5e0d8a3f7ce2b0fde38b24c7c37d1d0d0e7e52388fb147d041e7a48f4b020e0e7a4c6c55b0a2331dc28848839106222c5ff498b948e2fba053c137026a1be40534989800a06ba4c3c09702092616040852684ef09f413b8bfc930702a446f4981920a291c0e4497d855613ca4bacbeb04f205dc13649719102225c279496b95fa2c9c57c43c39e920f0c7a549638e66144a4b0c9050fbd23ae1d588eb15e1257e37b823c845f243c117495d8b4a0b8a4adc3c109ed256630185ed09f5255605a84c10871182675582ab1d5108863048221129a3882110c2211c7125367158e2d188638624a5cf611ebe0f024a3c60317021022402c2111009251604e82a30496250e622824892832fa402482a30399197e27e865f0a7921ee24c887a927f124424e849317f924f65f6889b0ec6139a46eca470cae21d4065840485c71864171478d920a29ec5988b0315f107e60d3878c83df22940f741f583f207d45fe406980d21f3c46e80cc92772bdc6498aee9273130401949379c0e18545f48e351c6e07ec70c8456926b23140a5854c9263035417c8a36925f2cdc1934809813a092a373d0130535102e2058c1f081916fe59883268afb2fcc2f7857c8b7316fc2dc8e7d1cfe39d47348c4b1ccd17de52389a514810a4606a853e84eb0a4413a425d852217da11fc23f04b908e611c8e388c13088471d427590121822130c2610dce09d4799492b84c23cba491c2611e590a367dc828c85570aac5f348f787d623da375c0210dd522be26f88af032d21c64d288708ccf17fc333478d81a21e32378c8f90de11c16481870492430bd455281690c06140a1c2c8c5070919664db86588b4306742d0467f94fe19fa336c30d0cd9118e2318bee923f186423841ef801a07ba16ac14305a9238e02e88e28e971a643a5400994d60022361c6c317dd1a863508bec923b1c3c3a785128cf3268c33c461588aa185248cc3bb088918ee31d8be6922b02a409149139232245c0cc490d970a13c2483cbaf09e123fe7db828c85c32fcc54c82e091ef06640fe872f11e523d62bf852b0a151e065f9899d170a1e02364c99d0d9123ce389851291cb239437081ae8d9307ac5c2886a89d31b2427448f18986124216ac13b026e0b5206ac0d517cd23b60918c170249131e26385f691d724145f748e381a2067c3c148e184ca10bc1bf81fb1c31237e0918c19024d23760278065049d202e7d1836990163ecc1b444ad916e12b23e7c06d00e2093a034c06900de093a3b7c7cf0edd0d461a882c68c6f3d2462f8f4a850318dc14048db8992018c09248d997da1d2444d84f291af0eb45f3438d920e0e322becbf309d6319c2be48d58df21bdc1c048d38ed22a4457748cf97d61b5c42f88cd8aba32242b448c98a6205dc39647fb8ff62f9a461c1fd15dd05063658141028e0f4a128c24b00d60942460cbeb1cce12cc7388e86917b165c2918c59054d22ee2ff809d04a9096e5f38d8504b522e60298668916f291c5f748b5808207dc0e746eb85721baa1d9c27907651a3e2f985de818f1474063852481b32f9c24c8be701b21a3a2c1cbf30c3208542c1432b86562faa459c9af13660662274c9b30dba13a2458cbed03321bdc27347718bfe0bb41754241825e04c412082b8893f15cc3b841899d1a127c7338e7082a312d40c48151035d22be18483bb0cd91f7e4d287de8eaf1d5c38181ae8e971d2c26a47fd9cfa1ff473f483d859220f2456cbe70139229e5f382e50c9a229606780d1032d22664048ff4911f0c442c243e7910e2c5c27f42a78b2e1492039cbe70b9e16f43248073054e0f9a446c6f90dee066243fc2ed111121f608e8c29023d21d632b8a47081121ce5f686f910e50f9e5b28bed07ce1be437b81ea87cf2fbc1f38657148e027420443e7920a28e2153c073036e)))) (q (q (ReplayFast.packedGroup 6 0x2d4602b83d2969f22343f14a91816a23b2104ce2b041238b253ac23b09362b5a2c1c5ef0b0527d637b87e28f9b394c22789e914a61f3215fc21f057d24d615086ca876b008405483b4857f2fac15b82be8847108c715470d975e1dda251c9f514c2128a0f7c013002a07ba2e1c901028624d22e0ca910e1909862e08260800f001c1304331800e170a12cc33104b1176653a85d894f329d47c04a7794ea3dfa11cc23914f108861108a7884a73a8c129443d9c6e29da1c7c38f0879263e4c78bec88fb11f45f6437186e22fca559cb2f15651f8653f87e0944328845f9493192622fca500c21514011ade37a86b68df71bec5f346eb803e1baa3b8c021003a1dc2371c13d02861b8a540c1a10aee1dfa448c2ab1121127631f849c9343033c4d0470593561c12527ca810e661a2a336c3bb0cd908de0b58236847f08fc5274a1d80e22872317c041025a07dc02b807c83ff18bc0ff4b4b91020c8a554caa902391f8e52387e28e4f20643938bfc921308f44848af296931d844c746dd90321fe2195cbeb0dba226c1954877825a21da5a3c0910b592d16230812089d717bc2754b43855614fa0cfc19f033a065a3e6c7cd03fd2cfe04d80cc8a8f151c8064b3b921e2bba138c26900ca09c2587c1790581263e44d84e6847f2c3c4c7409f813e08fa552ca6315492ce640c864c8e1717bc38544a389462faa599c37f0c4118be315837d0c5d22a65238905147d1b7e5f58bb70dbe22a439a84888e8b1d141464b2b8f0a0b4a276c0510359138e5f484e309da2ca60e58c110a2924de49b8a7694f73d5453d4b25861a065a590c46109e52c7e15c88ec953f2fcc0f58a9e963b1bdc4894b178c2e0e62587cb0f1d0d1c8e18381ac8bcf299c391450b8a1630cc282449d8b02179c24e82ad03a92c5604c81ac96270e042684b0f896639a20bcc19d02f12c3615b811c961302d415b887c9603243c56c447d913a11f257fc60705dd2bee79e8ad695db2b6457983ab14a92ba6446896095cb293c1be8e8695c3035427349f797e6185c4fb4145828a050256fcbe70a6209043904add9d42094a400c617032e0ac44004adb9c6a29da56ccaf3197a2bba1b8c5f306e1108e2118e2c95af3d4c53d4233856e08ca56ac0d512c10d9610a861b06c92b4639b82b9156d2b3e523888d04692b3610c821b032d17362668483147d152610c85cd0a91151e2a3900e849b0934618824e95970dfc72e415d82ba0732564c37f0c512b1e7958f3c95873d4c53d8f7a86b70d6c5ba475794de00143ab47d99c5638b410281b90fb1293e72e8a4e958308fc72e8e9d149f399c4608e71149d2afe7c7880a957b3a7411f49b786fe39747384817888626dc40b42558766095226bc0b509ad152610d8309032d0d96546836486130c2416c45478a8e15240d64abb97d602d45f58277056609aa38bc89b0e2d1c863ee8be700821c843fd4ab988c2226c0ac8beb188a02d4135467587aa19d255bc0ab11d92ad6054812b06e52ace54688298eaa154a393c2b502411c363868727105105e610e8178883b10740cb4797970a1e5a556c89b17d52aae05a887c955311842734aa7911a28e2103c5ef040d2a96523890514812a8e24e81d48c6718c43194aa1918a210254fcbf3170a13ba145ce7d051639fa54ecbed0eaa14fa270c16109c1154e47e855295371cbc28948f397da1d5429f48cb87de0ed23aec75d0e5e23ca373c60d11321b9a449cb0311fa2be2373d0051fe2405480086e70f9510ee072843a845708ac44947e1919623a42a647d98fb21f840d7480582ba2012537ce7d141a39fa509c15d09c127de1e783568d7b2fcc1e286bc8a3705dc28d46d9807229ba1aac6d906a9128e52c89f70da215a220ec2b108390d76251835c93c3239c19a494b8c062e0428148e19c86278447047e59c8627843f24633929618ca04fc9e11c86027a2ecc94b0bb10db64a5836c848f2784123462b93c2390c315444f93c2390c22744a793c2129a3e6c9e11c861f32217c9e11c8610ba132c9e104c907b64f081ec86ff390c1bf44379c86278421b42859c860a12005ce430016393c732433194260cc21aeca1306b929ee4a58f6894f3390c7264a779c86392a53ac94b1ed529ce30185ef09dd29c63b08b03150623f41b345e197e61784303857494df014401b4a6b97e615d462484ea8d8f212c3634a5782be138252ac1690bde140a3e5ca13066e1f2a529c37d1ccd293e7448e530c51256e1de895a94932c143aa8af094872c0c5f74a35921e28ea517ca8d09a518b6316823e94531a4c3484a2597e62e0c277499382c2264a511cb0315062bc2510c4f1197e256a50fc39f17dd287607380a10359286e03c852894330f1c0e24a1797e626944864a1582d2264a31bc6371e69284e82d862520b9062673b818894232fcc54684fa851721441458bea941b0a6414a81ac82f3057c0bc47ff97d639a473a87fe9417142c61b8506941301140d64a018c36230a4f7c899200924464858911033127b65f9861b069d27ae3b084d28d2f069c34b49e98c5e07fa207c2d3077a103a143ce7d050e39fa4f3c5ef0e0127964f08d95026609924f1c16102a9096e12d89e19ade03546b8498f9cba39c44c749db92463d0242bc9af10ad1c062bb87009213240c484819893a705a44a249318c360ef42f982ee9187) (q (ReplayFast.packedGroup 6 0x2c84476849305561f140d683a106220e42088c4c300c603540d581a90ace155c505852b0a5e14c429682b902420ad415e8225127d03c601b89a517e5039632e84ee806f2f9c01b4055893e282a01bcbef01ca167c19f8b0b099201544d480f100c60e9c215839111f625fc01b8a470b3e06dc56788c5175100de5ad80370b6e1b0a072c4c900aa07242f780f100c62f6c1d3859f10fa118415e86a101aa04442a18c67060610ec1c8405597de0cfc0e485ef01e22f6c1d38a470992083432188fb0a860c2407280b70156015406a88a5046a037c0db89a3134e259c514814a80ab23ec523859f161617bc031831b00aa00dc2db84b512fe0e4418181ad02ce1554281431b86122ed431e86430bde018c5ad854911b60c6c10384e10bca18942b6818110322d1424440e580c6167c43e84610d4203540888303088203941c8431b8612236c2a482ee822321f447682b5026204b415c81670a061414088849e841b1324523859f067e2c2c07881c900c62f6c1d38755041a15ac4828573138e2dbc18483a3134a25845dc86f70df2259418d43a380c613ac1ab85e1006e184c21a87270b6e0e441d184b496df034456a830909d5271e2f7887d08c20af427380d511da04b440c81110a0a059c15c8b6f0a8726645ab41118a8a044c088854305722f140d6433f874e06ac0d48b5a81e307240788bb510722faa078c3cf0c92167c5ee856b17de24145238573075608340e483a711e203c44e385b7096a0c445a740f1867e124c2f780d3098619240318b5b159a05840784bdd874e06ac0d48b5a8ce7059c14a824883931bd433986a1113a17bc5f78a4717ba26a40e44bdd97d6291c5cf89a50391260654a85128ce72f7437a8673134a26025eec75508fa28045f54b2180c62c840904bdb960a2fbc4688a470b3e0c445d4403781a200da4c0c98117dd2f660bf8bea867f0f3419f4bd7842a399a53ec9a514f92f561b685da97a70af412b41c98c9224140e44ba980c613245d44bd183422f3e33481f0979b07e40cb44ff911613fa3e4cb2f10511dbe3b787c8916f246c45b8a3e97830aac5e0455b9106156a275cacd09d52f2e18281ac973b0c4c293491d8e6624721d3c2f5074e2fcc5ce891b06862fbc4d28a47147e254c36d4bc980c60adc4f1887d015e137a5e3cbf3170a2e5a034c3b300d206b24f1c21113c52f1604b80cc9787065c1f289e28e3b118438e4b9d8b3e132403182f506222e72528c2b717d5241e5f98906854f05fc15344ff94a213fa486cbf312192f064a1816e89ff2df427f4bbf810e0922149c29304912e765f78a47177913a637b84e88ebf1f2c3af829a94c7298c37a84d88ebf3ff419c875e874f0e9c5df8b9d0aca15f25dfc59f17de0bd403184c9148e0c445decbef072223ec4bf86db8db62fba5ddc46109e503ce5f38727103203cc3ee429788c21ae2149c297052606b25dcca47120a28fa134cbeb056e09a22d0c2190b41271630b89c48a9b1be437b888d0296244c2a64bb580c60adc2e14ba997522fba5d9c89509e5070609881c0976305d41534bab82ea07c25d4c39111f625fc29e4ba5812e040a1f4c88307d101a604b80689743184c5fe4147828e01f23dfc6170f7d19ce339857c973f085430d82ee973b086410d84de81f70aac07d426997d618640bf82688ce7085433986a0871b291c1c685cc874f0e9c5f743ad82ce0eb40508508973306a410c817b09c1219630b8864874f0e9c52389a505ea0e7c47d8953161614f24c1c12b1305236e4d0819700e604ac05588da92af05d4298872c897b09e425e45c389922aaa1d3c3a717dd12f60b383ac874f0f3c523834305ea167c5858905074e1d544828b0b148e0bd429e89570b862a6457c43a7897a14f4559875908f20c4430b881700b60e9c1c84b4f80c6130c4bf839081e3177c1d6810f0e4e0af409080f701e2092a2e1c8fd133a2d3c09c88e7152e170a378ca930de12e5e2788cc309dd24560958914972b14fc64084f284a73a1c1294b9390b626245064aff833606b22f2c5e515fd242654b8a9912112d8e4918b62971f22542b746bb80921aea341c8fb17d61a0a508cbf3175a28424f2cbe71b0a27925c6c01b0032007439b4b8b9eae17625c3cbf30c2e0bba315c7cd0c562e1a5c4c49b1e412e1e25989e896ef234452a4aa39466139a19fc33f061122ae79a849b0c65108e381845b08450f0e44d82ab09e5041e08381b9078513e65308bb5115613e22fdc88709e509662fd8aa2848b09641224aa5920a2bca536c6f5154921be05581248a2b0b24437450797d20594283808f0a2916be10e85ae90972fac44d884a8d470f3c35147f591de29b43fa46a3898221e2341ca67113a1a0c16386890d460b32478c0d311e12dce4958f408b5b087c2d64b698556201a2f4c2ad0bd1212e5f5872910962da2367c2c70d9e1a9437446d58d361b521b1cc7f06c529f65c08a7c900b06944024b718be60ef419948798c3621e25b7c60707dd2db634d81990d56226c22e4b55819e2d525b5c2a10c992da61b18c7f0d7d23064608abc96cf07b422b4b639e822d867ab8a76849f17cc04e824e94eb3c7c53a4b5b934210725acc69b090119e61bb867893731bdc446869b137129f653e886e96af297c1cf4b5581620492572ce531cb6188457246798cf222325a9cf951f4d) (ReplayFast.packedGroup 6 0x2f9c5f682d90572107437b824c85b32fb432681190556118416c41498b9e16f42e285d102921f9c0f78889032e291c03985cd0bf10e3641c8bea82172fbc3248bed0cea2f9c05e85cf0b7a17142e88571028604f44018139027a050c47d8be7034e03443c186d90fc22d5c462838d0bf21c9c32e8687105a1cc41fc83f302161fea3f0c1a717ce034436c888914e21f82401c14903de1f9c0cb888900e60e342fc45718c9223ec5f6867517ce02f42e785bd0b8a17440f786970ae222244c58b570fbe2b3c2e680d5036e1d6c21f8879032e2fac01d87830786042c32641498b9e16f4324854314be204c202806d02911f9e2e881ef089a03023f1cbe701a200ec5fe881916d51f8628585770a06021c16947318626239c4e747278aee0baa2b8c0bd0ba22f9c0f7869717da16f42e2863d0c8611342258073114a065c0d8803b0db20b4c20e86f709ca09341558571167110765f38bed0d36107233acbe717da02f42e785bd0b8a174431e8643134a26ec4de88890d361134225807303de229434b8197036200ec36c82d3083b10740ac865309e60aac32681c50ae2206220ec18101021e9c28543f797ce010441d87dc847f07cc0fb8669060e08fa0f7c0b103dd052604980c180e6065a05ec2e50cea0524321863d0b8a16f42e780bd07ee0b9406085510ab2158c393851d0302149c0408bed00020b4c03b8be70082145c27286f901aa1bdc3c287a705421072393c88917cd107647a810885b3139427986f70d35052632485d10b8a16f42e783f705ca107416c891b01822fbc0008bed02922fb40c087350e622fac44680b5046205644e78651099a1f820a4c8610292133452f843882932cf400083930d360524164872685b3173c172830d05b1052637c84d5029228ec494896c8e4f00043d387270da91bbe53386ef08ed1f8617c84d8883b005c008801508391f2e2348b748f8b0664164883d104a0e72375c6eb05060a245fe47a78332197438986d48ef32fb444088950a950b4644f82d088ef11dc5f643f787ee02745f343f7817a00042e785bd0b8a174432482e5080a101c32b8bef07ee26f4186877888ef1a6c2d843f788ee0fdc5f3477993622fb434d8779099a28b421c84e7016a2ab23bcc8fb14762f9c06a83f785462074595424d89ca01ec15581c4817b173c12680bd0ef217142c283f68ef319242a18bee8e4f05ac1ed439d8e621b52126cbef0b7a1c545c08649134a00042e785d117da291c2a188fb159e08d45f385cd15160354151809d16ea201c3938a7d073a2fac1d9837704991c9e2e785c50cea0c342ac851d0a4e020440b471582d20f6a37ec8fb0bed0aa61548bf2861312a418446c399822bc2331c90514762f9c04c88748c5b396c3ff8e770e2917e600f801901560b4c21f404f809e019c20345f594be243c47789688bcb01c403584068bc30aac29f43bb87760c342c245b7889a02ac09580cc8a372fa42bb81690cd206842564437835a0ecc28d42938bea0a4a11fc817072d015612d84551c422b6c72e8437047e01522cfc62307a2201440144af861a12ba2add01508a21f2a2abcbf3134a13ba052cbe90e9202922a4c49911e114ce5828af08a230f44402866089c307dc25644dd82562ada26dc0af161912b65948be881e70244079444f80ba065a21dc2ed0cd110d66ca8133094d10ae1e9870087ff215432d43f59e3e22aa19dcbe906761d241fa88830a210fd65f487490676156a1d3c8e90d0d025604a8532840b081418c8be8823b02dc37e811c84d70284040826a87472fcc415439d975a18945f580b507dd0e4635a81c514110dfe5f989b107e90d061e0844911110cfe169888886372fa415187a686070c0c5f743098b0217e2181c8fd075615dc4e44259846a28fc485888c840f36145f38d9502661f3204fc21517d6236202ac25b08aa388456d845706fe2b94729844f013e294c3164037806e0d041a38bef0686246c02a87df17e612b44d4856509d5015601b83430dea2f9c37c86f7068e0e9c10389a5116e133402a82c917922fac26e8b5b036e223443385b280ab00dc1a18207134a22dc266806317ce1be437b8bef148e0d1c48d83a70b3e0c0c18880e50c9e09645f386f501aa2d54058883b025604bc098811d07a60af402a425989be06dc44688c512a61b6a103c03717ce1be41a0834712360e9c5f98acd04b20c242be8b5b0aa206dc10387e111190c2601b83a7068e2f9c5f983038b3e21945ad42a98c320bba12cc14b036e2d6a106c3d301e30c14293403797de03c4106803717e623ec3ef423382ce14c428240e597e62e04072420d81e22fbc37c86f7006e2fcc4d2839f12ca04460f5882881e32f9c01b8bf301e2044442184c3176a06a4069858b17d626541068a8d09b9083609680630b3e0c441e987590c9e149c1c882b90c3a0e7440c420b91f61f8a088cbef006e04445598bf2839312f4034411189b604420d4c5730c820aa412c411181e21f9c5f540f382d2082a078c0d50dea018c119803717e62fac0788a8d09b903c637a8be70eaa00dc261806301aa0e9c2cf80f10cc604440d480d5006e2fcc0798a99152e2232079c4c317de291c2b9856d006e018c2cf83ff0c4a255c1cc8311057223f43278b4f072204843bc82bd0b6e03ca0d4c56b14161904323852b0a5e14c429682410e4e))) (q (ReplayFast.packedGroup 6 0x1aa43b085bd08fe1214246891b065e0c4437685c5036e2d041c384d1152e22342e688a109cd173605a8aa88b8b1bb41a1876117de28bc325432f8ec2288c17b868d166e2fa454b8a99154a22342e289b114be29041978be70d5e1ab45558c21155117161d5888d166e188c3b089550626179c2e2846111621354355892d12dd171631185b513a116f61e88be68b6b02d449c45ad8cd62fa22c3ca7517dd158e5cb8bf280d317cc10a809d080a102440e80cb00d1156659b85528aa3221406a84e48a5b17fc17287148a3b149c61e85228a332f9c29782b90a3a0ab449a4009914600221e3c3c703ea1462233c2ed0a15117e0b485ff128628520a2cf9d08be119a0a0c0430ee504fe0a08145027e0f4a28ec9c30c760f4a283c6cb063913b632081d489bf2fa40d08577063a12b429780ee88ef04ac31d441d941a058c124441185ca1412207c99914d90fe637a8a6701bd0fde59788d516750fce3618af28137026c226840887df2a0c524439d97e626c44838cbf0fe10e4604985ac86f3132408f4305860a25721a0c7550dfd0c7e7ca85eb098e183422c824506ba114480a9005113223fc1ba8fa685cf13342608a3a85b32c0c1fe42cb95b60c6449b427d8ec62fb213bc9850a3909b62c48593103109663aa8be8849f2fcc5d682ca849b04c425c812281e30ae412080f0841b1d3c4c0420396622a3403a406b841a06b2013cbed004e2fa43a4806b0b9e16f42e88649040608d403d8657049a1a842d884e508c2226c5f382ab04c62fac12780f9081210140658bef0766136401884cd15550936324820300d608d45238bee84072fbc0138be917da1bdc37c88fb02dd07be1f784ed0e0d07160bb882e80ab015455e416f83d62c2c4974143835a0f4c5d8410d94be0c7a085c049020103de32b8234817b0adc4c140bb80722122039c73b05a501ae0138be90b9e16f42e285d117da18f43218b65136226ec4de869317ce07bc03580bb110a098c0b7824f02d601cc442826302de05ac434815903021b543a58bee80e71a84570865110621b540db8a9b073a06045f5879307661cec42484a1007209dc0398196817701ac4dd89bd17da009c5f4869317ce2d942de85c50ba213cc29f815910620604173851302d62022039c5890de501ae2e889b117da009c5f489bb137a1a4c5f3847703de2d942e785bd0b8a190c15584f30a7e0a4446c846102b220c45f58181036e02d4289837904de05ac03f80bb04f609f403981ad057220bc03584b900a2127c0cb82e50a05021617280f7005d01ce4d282ed068100be452802e80d713cc1488461023100be0cb805d0231009e2e885bd004e05a45f382a31011009e2bb814317ce03540178657021a02f42e88bed02862f9c37a806b03de1a5c2e785c50f2600bc51380d50216009c17a85bd0c7a190c095812f057201cc042819702120934101865302ca12b2086c09d0ff502165f68be70dee1be41cd865d105a1e9c4dc818104da0564042808d0ca612b2017cbed02862f9c37b806b017a173c2e881ef005e02f42e88bed02862f9c37a806b03de1a5c2e785c50f260354085803b049a194c08682ab0ec213ca017c02f032e1f9c0db8587106224442e6410d97ce0714086424d8f262f9c230889b02b22fac0bb80b5057220bc08c84cd0d5e0144169883717de2cdc18b41498d5e25a20a1c02717de23ec1768577017a17445f3806b03de1a5c272807b02860aac007803b114e04ac1c84143805e173c2de85c50ba219240f787e7032e10fc03984cd013228ec06f86570811043615c864c81df2f9c0f98669057201de04c87fa80d72fbc035864902162fb40538a5f1362009c17a85bd0b8a0ca447d84d9149a291432b839301aa04340a1875b09e60aac44087c501de2e0c03b865d0f4e1c4c5d38b9b064206041918b11066a2ac41898410821b035447d8be705ea223432c857705da0e6c15c809d0ff503be5f385bd0aee0bb41cd82b90c7603ba035c64917ce042c5f68a5f1362009c17a80bd0b7a118444d806b114a2fbc19488fb09b229345228657029223ec4518897192a2f9c4d8810d0b6a15dc176839b057202743fd4149911a19642bb82ed07360ae404e87fa821b1eb40b885f106421f2a035cbeb0c92297c4d88bed0b9e16f42e285d1036e01cc12c80a904de01c4035887517dd042e5f380bd0b9e17142e884c903de0304007802f0fce0c4422240ef857202f403981ad114a270a060c4df1799021e2bb840c80ef2e0c32e8b74805f02ac05880c0805704ac437402797de042c2b185590aa2246c3248be717da02f42e785bd0b8a174431e8643029206c4013802f005601dc085802b005e009c0d88563123619245f38bed0b9e16f42e285d10c7a190c4d289bb137a0d0444486ef0d36112c20e8b2b05720aac5dd811880ef1f5c03b8a4716ae1f7c2e6808701de231437886f70cba1a1c416831307f20fcc28e85270df6020420740ef8a16274447a852d0fc612841fb408797da2d5c2fc86f717ce0b6409687270cf21e9c0c087930c12149429d824c80ef2f9c4448bed0fae06c4224844b088e1f8c126813d00ee03bc15c820302ca073a03bc11908c2194c03b813d0a0e080c32e8687095a0c4c0438a1a80ef0b4c03b807d021a142c32e867f173a1a1a0a4c5cf0b7a05244d287e7111115c604987fa849b) (q (ReplayFast.packedGroup 6 0x186c10a85fa86ef1bdc37c82c906ee20c421648958932225244bca8d0ff90ede4c286f70df2225c1de8027175a2fac10a8625076d26163b483f7004e2eb45f58b709303036c2814051835a0ae4028836e89af135c2668a1e92f32bac16d49718dea1bba1f0c3ab07c10cfe1de833e91773e1c3a343ed8c2e0fb23f6c3cf105915c60b383b31175035e5f380d70ae1053e0a789688e2b23ec367441597e607ac16d43a78e2a2f9a056c27b089a02b2199c8fb13760e9a023c0270be60cca01ec03d008e0dba154cbf30bde08541544361952e10520b6cb3d17d60bec3f68bad0e6a05340b6871106c22b124b7c5f305de009c2ef463195ae29ec31b863092cf27a428887ef0ead2576185895c8bfb04f409d8bed0ec2223441544ed92360d0c5f782cd858e0b3459e86a50d11125e5f5818f171e0c8a152c5fd054a125c276496583021cd43df49558c0617b412782c917e51a660bb85310a41143e5f48139026a2c6434c850e92a70354273494396462bf457c493f95322a5c5758aa69273130406984dc84ff216c13f8bea8d1f0ef4347490d97e6267448644538aee1bea107c20f08a5156e44c855a926f17bc2f443df97d618641ef4935825a24b60208104922f0bd42864911834215dc3bf490b8256261a45cc8b917d9233670c8319119923d63168adc91e314bc29882b9098204642c58b508b1316242c98bfc91d31334533887c91c3144c0b583d30639236e11e8aee918b1d845988af88f1b1d843c645d58fa21fea2e3c5c70baa18dc7a048ab8c2e275a356ce8b17ae39d222bc6ad167a1d6c22b869a8cb7096c49b88ab17da2f9c0998e0711890b7616e844288af299c474891112d10e0e12d8456831f25ec4bc818f0706196a46cc063098621f21acc3c506b122e63b085b08887008c00e833e83b3076445c40c38186032c22148cd9c422b6a462c7610b6236546c2864a8297052c1cf48b79d262b72455c2151d262b02453c1091111225e489838110110bf617e8bec912b01bc34a48938042008c00e85ed01d121962d2886491072cdc4878af290f32cdc58048759cea3a2a299c3eb0a65214e48282d88f3f3cd424d8afa80e32fcc1de879e80cb0194038843e908f0f041de8a20880b180c04e84048d1f185c34741f180b607dc0f8414f829e25ca363c1af0d8e1b5c42347fd921e1a3218fd049063d129651d8cb914710e261c48bf2850f0a1c25287fc90131d845988aee8dc72a4c47486e28d672c2c404453b87721aca192c8fb064914de2f788528483090429b853b103112e62f6879a8383222425c84a1038210240648b1490df05dc292455ba00a183c2ad441d88921074169486787521f2c42fc02100ed094606980d5146d005e0b08017159a17bc1284855873206b22d6c5390a7a0eac2d648438b2a11e241ec3bd05a61112416c6170bbd20ae44d84e69053052c56748258ade05b424448218d9614222e6ca8f0b9920264828808902f023c504480f8dae283c50348098eaa0fca33dca8f122e2bda27dc3eb0cf50e2654184fa828b0e2400181448fef12643fb480394be1f9e4cc88a88d831b0416347e587c601da3efcb370fbd1f8e30b83bd0f251f861de84ee81cb2fcc4ce80e48db30d2c36c44fb970613ea3efc3eb11251f5e24c80768f970ea407447c58c0617b448347a78b2e1d643d347ad84a210aa3d3c39902860ae43c1c05702311dce1a588e2809707dc02b812d0082012c03e458d8b1a16745fe476f8e6a1dba039c07308111d9652b81968ec72fac3998963104215ba1edc2e507b51d4e5f989a501c91d3e18989ca8e632fcc2f682a88e4f18644644367921e0d9a38ac0d30fb91c4e1dc809a8e1b2d044b4470787721e3a2a4c64906861522381c46109cd1bfe3a98690815b02b459f4467946e28fc06a865700ed03a60d683d308cd038607080e90809143e5f486930a1d1bee17a8b768de307ac1a04549878a1522280c0cb01ce1402377ca670df91bb65f9864913ed1b0e15b806303e11aa62bb83a880ef2f9c15c8077035919fe17c8bf28cf30a8c3b246758c0e2e82335c0d515a107ce5f4816503e612b232ec1a10efd192e3f288e117d118ee1be870317d517ee01383b6847308e471582210446381c7028c411c591466298851882df23f40b743c387862fb22f8c99f13e910be10a880e80ab10bc02a44eb89d62fca1ffc9b10e19063e0c783fe874f29fc1d3420b9332082a2f4cb9f17e5179e25485e88ba317ec5f645cf96922fb22e6c99b154113ee5f984fb197613ba2dbc8cd17d50e461e5839089ff02642db4309855a0c221b1cbeb06c615ba08ec46102390d1658d84fe80c30d1403045c590be2e4a2decb9517d9160e4d586f08af3084c5a341f9868e07e22afc58317e505160a28f9a8a23007400c82048883008c00f820486a729a459683528817188c1cc41cb8892102c0618440828314240a081ca86b711a41ad432f860e1482139c46909e1048e4b88bec80df2fb41978bef06960d242458485123615e403786f90dee05bc5f3851117d101be2de832f17da0d2c2458485069215e43b0855f08fe12340918a8d00dd048e5f3832f17de2cdc03a851117d101be05a862317da16c42738461113605642da812304e605dc03781ad07a60c1c29345bd865e0d2c1a483e4870f0c8c1ca82cc865f2fbc5f6848b090a) (ReplayFast.packedGroup 6 0x1af65f98acd0d791df60d088b48edf2f9c0998d851b2a3a4c5f483191c0a081c0ff88391cd11d960cc823d12c51d6e5f4857703e612e206ec5ef004e1fb434f80dc8e3b2da427940dd804e1fb426083cf004e000456680dd17ce1e3a38bc4c1163d02960528be88e2b1d2438b40a5910a0292388c5ef0e2108ee795823a8e232b34158882c8df715dc52a46e3877e2762050c0a1177d196646386588db72fa42bb80428c6f2e2c31b84da8db3076c4668e068dab381412d45159c321452349cb610a0218de31b8f3c86e7130c43b434185462fa41a08bec816702bc03182b9019e0dca04ac0b3077e0252340c8fb0462273a200cbe90aee10022aec55d0f6215a21e3c3c70f95171e0f5868c82fb05f4592457d97e608542be43b197ce12641d844b7825a1e0a21ecbeb016a12dc62287e883b7076c56d843d129a0e0a0a3c669028e06b223bcb3313ba11dc1be85c68ccf1264333467595b61f540c8464b8bfe2512314c3b90f3514762ca851c84d32fac33882688c43018c3de4607877a181a1efc21d07bd18561de8617159a25ba1b8cbf30c2e0dc2309c45d0ffd181e30c821512dd17c62668a5f1155177e4688a470a79176652f89b3146d173652f87148b8f399c56445c597d6226c24445bd899a130426c438b97da1bd41c545b38b2e2f422d6cbed008e139a2cec9a5115116363b084e68b07243c3c5419183222b6c21e894d16cd14561f08e21087a23347038b668a2707b456583191c0d10ee142843a8887115422e85b90516110a26fc4df17cd080e1018bec848f0f8412345019eb229da27ecf5914f1136e7ac85d889af3d5c53c44bd9256171a25ac92b1e85125e49185c6892b248c7a144779d122af211cc2391cc1002e11c800a8443088472f445d8442398222ac22100151036325862084b7192c31441ed8c9639720edc25b0c29065612d8454832307b430a418d8e92135a06bc191031a06545f7832311f61b6a00ac01501ad07660ed81d884d72fac135886e880b20ac5f643e791f617c21e3c57711d50ede0d28a1287470ee444a41299702101208dc47717cd045e5c883e6822b046c0948117022a2aea1c2c3a317e50bee17d8bec85df2fcc30d821f07ae0bba00bc0dd0db1003e00780168597240c2e640079d26096c22a82211b2a0e1409982cb076e10340038add078e192c41c8e06881b0edc20642e9948a0ba2143ce21050e2b6a227c4c1161110ee2dc843a881b001c2068adc889323f4346444395ba001a21dc8f5000d10b6585890515e1103673087fe87eb1d8443c43e183da11521e3ce611cba0622145cbeb1cce12cc43a4287851614443f78286876f002c73085b887472a341d143859b2a04cc1234105857204121bbc2ab0b790c261fa8bee85f7221454e42dd931a2fa2168cbe7095603fa0e0c4c303810b0e1768501080d0a7e2bb86970ad503061ed80c0852b036c284425f8dee223448988408487085425e420d810e03020f7c09d0be608643be41c180c6136a0b6c015001a2b34079415382c606b415c892c829b0b0c1628a3e8113125404440c997d2057c0ce840d087612b2061c81b0add011e0238a8d0ff902160f982b8808f2f9c21683b701aa1bd437b86f9059217cc04e82d103de2234399814d085a03540a981ef111a1ccc16885f30dee1be416486f5077a0edc02380c3123a293c349820d05f60ccc0b589a1008e13740db809d0be60ef401388e1035a15cc2b68295048609242e582ab053e13cc230816d0212229c0428408818703540a980270dea2684168804709ba10b40f7888d036e02742f98bef077a0edc5f482a303420c243c282eb04be0a8c3c288fb013a26842f983bd00460b74224844311ba036c0cb81c10192036401d82ff0206030c09786070c2619d42c683c684bf2fa40d082a317de23ec3998669035a06fc0b1825f16320f8212fc94104ae0b1c44d8824829b218444d8b3d0d361b5422e814d02d61abc092883b04be13cc1558bc1049217142144333889221fa17dc6f501aa20ec02b88ed0e3a046214ac295014215bc2b48411089e0472023c3bd008d07be06a81530dea1bdc37c82d117de0b2401389011376000404e85f3077a0ccc2d986e3070a222442e8499089a0bfc43086170bbe2b3411981ee85a3027437b86f905922fbc1de88fb05a226ec2d987d107090b465f784c9076e10b437b86f9059217cc04e84cd11f6223439982d085d72fa4296831b032d0b5e36d85ac85a3226c34d86d509e605ac155882717820924214882510b60b3212fc6f9085a1bdc1db837712aa1cd41648bef107604ac12f857710722fa212fc25f13761b8c175425f911a1a6c470425797de13f425a82f510b9080e3ad8513103613ca0a9cbef148e080c0a9416d8b3a095a0a9c6f717de054c12f842d17de160c5f483b70df2269428a82d111f622345f38b7d16f21ccc0b485770df60a8c24b85ac82a72fa412f842d076e0bec0a98735113620942c18b3d05ae1a6c3888a95029a05b40d7868115a6279a0a0c9810281135e59e889b0edd0b5e59e8b6c84bf097c5498a951119097e4d2825f076e180c5ba425f885a035401382150c36177c1ea83cf07ae1bd45f384d70e6a226c1db88710df21bdc59e8bef0b060e7c446869b0daa133416b82430d5e097c55544d789ae2f0a2fdc6970ec910b644b83bd17d6))))) (q (q (q (ReplayFast.packedGroup 6 0xbc37a83bd064a195c1b082ab09c900be15b802e80bb0f5c1e0805c86c32fa40d08b8d0eb50d6e5f980e317ce2fa40d087e906c203541ad436197d61d8444d84e686b7185c5f482a30636185459583ba86a715ec2f340eb8c9223ec1fc402f877a2fa40d085770fd217b41998085005e0b9419f8b8d03ee12dc07580e0869f12b40af8660867b294421e42cf8c0628420f2c75516161d7a0abc8fb17e60b3c1278b7f070d05560cb815702a9038e07181e517ce221441c82fd0805075e39f87ef03ad038e07181e517ce2ed4144c7610ffd051e1d0814684532a141d742079f0e176c1ba40e381c622e20f4c021003e00645f380d30fad038e5f780e317d624140f0c80911aa173a071c1e501c62fcc30b822903c207940718bf30c2e08a40ba839909922f9c5f58761078619ac2e741e583ca038c5f983bd042a1cc20a5c761166e2b6206fc0df0df2052a0f3c761067901761cf84cd11d2017440041e583ca2fac3b083f70b9d07965f5883917d61d84071820708fa2fcc30b839917de23f45f380d31272226c27982ab03ce07a40f281e111e21492141cf3516e62102103cfaf1c0e088c0718bf30c2e2fac2598f35209240747c383390ec20d3c32d847d17ce361400381db105a1ab425a8f3d097a136c5f7849b15ae081c43c8fec81c71eec07188b9176a2f9a071c90f01c62a3440441f381a61c5a071c0e31171079e0f9873681c7079c3aa88850f76188c0bf80e30a02243c5f78b0b0cca0d842d38a99111a147c3ac869105f216f45f382b91521079e48781fd071626ec4de823d0f760f04071890f0c461e4c5f38be902fe16441a981e7056e2f9c25b80b5035a20bc1ad84ff05060a24386c4cb0f390e2e5f788fd0ec21eec07181fd17ce2fa405a82b708160d4c1c581e783e6079c3ac438b97ce0ae41ad88ed183a17521adcbe7096e01da1a9c2b7096e102c05a8623076a23a40d686990eb20c4c38642e9951a0d4c37a847d07161de417487690ed6221c17c835a8f870f043f047bb97de23f45f5854b913619442fe85c6821326945f480d3171a12dc15582a108c20af42a584f30df20422377c881176518261dc84c10c11147e183852f0a3d1ad637a86ef17dd0ba652e82e8882b2fac5d689bb137a08f454684610e0616b441887630f8507ce0f983ab0b4e1d6213fce7f04fe39f2084cb850e321bdc4af84150e0a12741e78313106e0e5c295810889a30e6441540e38f52038c5f74403976a2faa071c7b70f76134454c8a97111a139a070c40301c2038c35a484589e21894063484196c22e242f5482d9e523c7a2efc5df17dd075e4c48204823b1ae408e81d690571d5428087590572046423084f2822f293408b46ad88ba1ab445b408b811619a2406c0b70b6d15765f586d7109a1572342c6f70d09176637b85d88fb72234105427184e22f3a3d8cb3304c51e8e3188f7a8ceb388433a46b997d62edc35c479797d21e8c42244658686192423240e781ce142a3b7cb2f16251db656b84fc8ebf2cbc1c08af88dff1d545858af28d27035429f465996060fac578465592ae01aa154c2a90f610ffe5c183fe898b18442628bd2851b2dcc14645eb9e5217aa30fc9a50f2d17ae25a86928b632cbc46945879292254451d457d97e6185c2ba456791f60b9a2adc2151261151e29881770c321482280c0d511e50ed6054812b024d0bc632b8499147d070e3b087de836b2fac00c83b4823f24dc5f9403180622fa40208be6806b23e432c40318386243c0da8043008a00d401880d50ece139c23080b5023d06d65f481b507561b6c59b8af30ec22fb20e1c1cd0a02070a018c03105e207340e1850197d215dc59b8767007d0bc601a804506dd00fe1d582f117dd00c6018803f06dd135e5f481970d2e0c6a1c6c3ab0aee0ff21c1c3d314150c6645086531c0e076a146c7db0a0106ae18c8acb06323a4c0d58839118239a4738826386fa2772103cffd09ae3e4c1ba85dd1f4e131c47f855a8357394c23b413f97d20c647498e050ede0e34103402d8c2218145fe402597de2fb413e802517e614fc0d38be90dee06c40b7402597da2fcc0128a7117dd00962b38fed004a00b415581a717d22fb44428bf3035609f42d888271d26381411188cd08ba394c3168add0876396c18c8e19070611dc25e82071e5612d431b8be7208e04fc7b982630c9a2fbc7bd80fb025a126c32b84990a8e2d847d783291f2a22ec2f5865506d2131c1468ff11132401c307876d15661d7a2b3ce9317da069c5f488851ca606ac7028223119a396c18c8e19070611dc13e85b1040e3cac2c3413f97de00b40d38be917da2fcc406827d0b6226945f387550ace15f405a89050dfe1d542b3857d016a158409d81b3027a1bdc57485bd03522aa4014882b151a187c09f84610d4104fe31185b50ff2162c09f877502fa149a415c7551616241459b8af88dff20ac37c86ff0b7a1abc554482b920a2c2c3aa81eb166e2be2406cbeb03622fb449e86f7034e2fa413e8bf3166e07ac406482797ce04ac5d2480d8aa62fba3e3c9970f8d1ffe5f686f509011fb604e880c84df118444d826e888b0b4c1dc844480a3034402847e997d215dc0f945f589e2158c31287a6841f2cbc2fa42099c5638b4104820f04091ef63b48af08f630a2c729862c8f173ca424a47838bda29aa310c6af0c41) (ReplayFast.packedGroup 6 0x16ea1a7c4550b710d2e00585b8867b411c22c4337a08e0d72196d04908b10c968248336863741241ae43198ac6211215fc983057d0c5e1c0876485df006c2b842eb86322fb2174c35917e5064e32284c4807f15dc01f40d78e9a156200ac19301ad004e0098014859f18f41a9428985122fb2109c55b17e50256109809485930f7c5f542c183da1032152c57b05490a9e10c83b683db076c0f6417b81a600bc486862502f60a9a15fc915076a13340a44275805e2434312811c84e30a8c0b4809704a9022e5f48619054e2a041a583490a5e022a135c12d00ae046212ac2150bde0952134c1e50bda23f401788930736219c15c87610c5e20d4279897f0f6e1ba2103ca8106921684103411d8b4a1952076cbeb176e0472073c0e710fd019e069812b013223b403387ea807b05fc30c88fd0bda12640698761166e00fc433862f12fe00f407684cd0a320cd4189852084bf1e14433424f8aee12640f482b9019200543304247848e2b6a0bac4e9122503c612085a501e205d4396415781a6055a11fc36d0bb907960f283f4843b381c0ed4207858213aa045cb0f011507960f28389005d07960f28a01040d012e0d082b70095081e0f2802f040e19241c44207840e2fac017839d03ca0f1424c8694840f07941a4834b17d600bc1ff86bc83e72fac5db86b90d8107965f781e510a624143b08a85150e2b6444687b909cd07965f7878d17de00bc0f286f514c626bc4d98b5883cb081c0f281f302fe07e403182b7047e0c140aa85b3043a173a11fc1f3056e0794031820702fe165c0178bf3170626c442285b30152132443e41f38ec208fc37b86f917d6226c5f78117005e2c0c482875d07d623dc459896b0d0e2be43da8b3506c6128c0f986d0847f173c5f541e5805e2fbc11f86f90dee23ec0f287de821b1ecc086423f97de23ec0178a5f0bb208c40f28bf3047e165c17184e706261edc3dc8316847f2fbc01788fb0bb207944c78bea843b1bd406a8982842f00ec413420797de2fa4442871b0a1e24143aa82dd0f4a1e8427d868483e7291451f415580c62fac15b8155033b2fac0bf82be82ab0c145f5815502fe18642d2819d043a09c20aac95d032d02be5f582b70c3205fc0d0859704d219c405480af04e2055443141e58d361ea43d5810c83b31e5c2c141c18df222cc12f41578b4a130c182895d02fe07040ec819f0d85038e5f983c50f0502b617a850480bb02d43d3824d1522113404c842703ca0d32017c0e3005e01740ab817f0c46165c5f381f3016a031c15b8207015a154425b4207907209aa056c2b9015a06b20f9c6b7005d079625486ea823f0ee4037878e805f2fbc0178a71023d022e5f481a102fe19c410b85fb0116138a0bdc2b711e1047e071805d023e2f9a0abcbef0f1a00bc0ab8ab317dd055e0718be700ba047e5f481a10636278c04e852d05d61b8c45283dc80bb2fac41c805c82133c7c5f78f3509362d8a02ecbeb03ca00bc02e8a7117dd017678f8e9317d207ec7038d95032201744f28acb1182088c22e818915ba2fac2598e6708aa16ec19884bd1e52125431b820717ce3ebc5f78109023e3ff407181a11f0e3fb419c87e90aee131c0ab8f730ec20dd42f58f931f4e23fc0bd8be903420c6c5cc852d0e2105ee82386e706d21d1c3cf84c911360f0c3b8895315a1055e071805d17ce2fbc08f802f170a26942ce8ad50e32133426e83990a35017602e8bef0212055c538802e82af038c5f383b909321a541a480d317d21dcc0d087e909be057c0ab405d805e1ad40718be7005e047c0848b850982034c26e817b17d22a0430b83cf00b905ee4d2817a82132fac08481e5913a1d842d5417b97d206843f487190e7a17d442a846112fa2e32084c02f17de29c401780e317ce04243b08be903421fa419c83751f0e3a4c0fd8e071b2a06444f28acb1182088c22e828b15ba3c7c7b985eb1f263e9c22184971e5212d431b8207023e2fbc0bd8faf11fe09d42aa8027208e3ff45f58fed0dce0da43a3879f0992226c1e1877115c22b420bdc4870906277c23a8be917ce038c2b288e30aaa06842cb87e90cda055c0bd815f09c21dd20abc1970126005409687f682132fbc071802f134a009c50b8625148e0b6c08f8be903422f9c49f893902121fa442a411f83ca2fbc0178beb175a038c5f481a117ce1fa408f8a81151a1d8448d89591286055c1bb82e9171a08fa0abc02f01c62fa40d08beb175a0794546895b17ce256419987e917de07cc0ab802f17d61d84023898e82af055c1c2423f893218a20f9c86103e5047e5f5811f113a1d842d5411f83ca038c017802717ce2fa40d087e9047e2fac247811f070a105425b423f81c600bc01381e517de2fac5d68a8d070a256c0ab41e5805e187c5f5415781c62f9c5f481a10fd215dc5f5802f14222a343b089051286105430186ef0666021411f80d503ca265408c84f30d5e227c0ab423f8dde180c2738b43113e2e3439b846905a6296c33141e597d62eb443688690dee1be419682c905f21d8c127411f89320b3c314402f867a20e401740b190e623ec47986f703c900be017807080bb0e645f481a10fd215dc069847f03e61374058823f069d00be1ad8bf301c619245f78be903422f9c2d7802f17de0d6c0718be903422fcc2d78be70c920adc05a805d023e0d6a017c5ed05de)) (q (ReplayFast.packedGroup 6 0x297c5978973041e014c5f9805717d2004c597849901a62fbc1348761007d014e0308052814f129437c88b2810b015c0f280b080c3243c2ec8b2f11a6297c3b5823d11660e0433d843117dd014e1fb83f30b0e249c5f7403d802600bc23081f317dd004e144805717de24140298013005e26c403080d504a202140298057007a0184069802f17de24140704085814e033c02b8be9007a1694009802f0346067c349830b0b360212053cb8d05561392030c05717d200f4029862f06be0aac264812d0ec22c82029cbef120a004c017805301a603541184053807a2fbc4828063002600bc4d880610952128443d82f10fa21be437b8a5914c207ac053802f002626c40f2867d007a018c02b8be90b4a031c09580bd00a623b45f582b5057a02dc1338baf10d61b2c2db852516fe1b440e8802c818f1d841e340a7935a1fc43128beb156a0472042c02f007a004c4d884f1103e2ed44fe85b680c300f4009802f1362015c5f481e500c2015c5f481e50bda224c43380770afe160400f803d00ae2fa40f28013005e26c408e86250c0203a40cd810f00c618643088beb010a206408c84bb056a00b2030c0a9023a18943008061014d02a600f885e814f018c2d2802f023a03a43128023135a03bc3b08a9715322234381406190ce30cc0dd81bd023603e41e980930822067a01ec013005e015c5f4803d00c206842bb80a9008207dc28b80a680c300bc52f80131362204c02b8be9121e0944030812d106a029a030c061002502a601789b114be015c5f481e50152204c35485770b2e00bc43380770c061f145ec83188153243c12840a78c5e104c52f890f166e25b43b080c680c3079402b8be9005e297c4d88813121e09442ff802f00c22d044338761007d01864d88a5f121e02a41e98061014d02a600f802103d2119a053c86707561d8444140618f8a18045f5862508e100f60178a5f002626c4409803d00da2fba01ec02f14be004c4d8881300c2243c128812d106a015c5f4862f082600f45a0897311ce139437c86f7015100f6017801314be029c009890f00ae2fa40f2819317de00f413986f90dee171a053c0a702161ff2054c1eb11b5018601781e500ae004c03085a3168226c452f890f04a217b44098be910ce0eac01f8bef0f2a24243b5810b0dee00f413940619362297c487825117d2224c409875900ed004e02b801317de00bc030890517e6038400985a501522fca077c669175606b2070cbe90c5e0e941d0812d03ee018c2d285ed07da0ef443284c9062203bc06a88a5094a0b9432b888901c210940ee837881df04b44e1812105420ab415e80af805a1d42054c4790c2e27142648311107a02ac1e940678b4a11e426484dd07a5018600985a500ae2fa40f28bf309320f1424e806101a6130c0c9815702aa019c042812d106a1d845904085912617b408e87cb035a1894302857f03362064428880d11d9004e5f788fb03ca015c5f4801303422fcc4498577010a00bc52f80b10bb201b432b82f1146a26bc06a823d0152012c5c683c317d502a65f985770b2e00bc52f85ed0f9606e405782b705c602a409383130d5e160a057c84b166e1732036c05717d206840f2857711f600bc05885d914be01b402081f7038d01b60f2805701622fa42bb86a9112617b401784670f96219c1e089af00da034406a823d05ca139c44d80ae81632fa435485770342224c2f68649049e1dfa009cbef00263ebc7b980571c0e088c6ca819108ba2fa40fd89e5159606241a78e9315ba09841b0836d203a2fcc0f283391ffa3fb401780ef01ea0f04398865b05063c7c79480b081eb2fcc15b890f14be204c1288761096e17b443383ab110503be460882d050602c63cf8f7b063d004e5f7805717d207940098bf301c6191401e401384e6015c5f481e517e6034c24c801316820a4441d80410fb9004e515805717d207945f9889301a6126407783c5121e17b40c980b1107618bc020801312fe03d417a82e50a7a067c1d581c6852317b44338761007d03d6285888901ea1462058c3c5093217b405842738b9e2faa100c32104e5042e487839303d504062ec80a703d5015e02b8bee81631d643cd405780ae035c43982fb0dee07aa02bc057110a0bf202bcbef00ae221405840c78f6e13ca02ec31b0489015e3aa8bf3077a2fcc02b838b0bda221453582910b2e0b8c30c817f0b220adc48f8531018e0ae4321805c80fb1edc2c1405797e60ef45f588850a020ddc5f985ed005e243c52f805703722fbc58581010cae0bc425289af111a01f417a853d082e0b1c39289f3021501f65f9801f003217b419f4057805e297c487838b06ee22141c3865705e22fbc25289af1616223438782dd05ea0bb4286853d009225fc1ce82b9035a015c317820100f90b7601788850a022fcc2f683991111042e4f8856882032fbc0958099037204043fd810b00920d42100c20105b90e762cb8758870f22145f9838b0b2e0e1a1c5c38b17dd0e6630b841f084a106c1cb88ed025a0f4a1c5c755110a2c2c55287b909e5091e0c887d5048d0e2630b84d0870f1d6430b84b900ae13421bbcbf3078a17b41bb86490af90dde17b8bee82170264095810b04ad0da619c835c86b73fc41ad43619e6a175c5c4849686bb2264307435b9132401a1accf930bc50d4e22a85ba8017002c2dd4285850a) (q (ReplayFast.packedGroup 6 0x1db456181d9017a01720eecf73158506661ba819883b7404c0e341d986ea08fa02ec4c711fe0172030ce5300c2028a02ec9ef06ba070401b805c83af0ef42be40a78036007c05341d58a2a0f8433a41d1a02e0c920e3d0170535070680a8324806f405401b41bd9fe218e20ddcf2b096906be80e832c8347407419e419f86da0d620cecb8b0bb5066e26d85da8333136c2ee418983da06220c9c63109f906463188f7c82ff2b5c7be417b855614fa056c603155e02b20a4c2ab03a901860a4806082f30b5c5f3417591aa07020abc02305dd00be0178bea82ab0eb45f3414f8dde2fb20a4c11d0a25051e130836082872cd427c41278e461112092c17715710476123805a82333a4c31541138d561b4a087c7cb07a60eac48b850a821b02ac41e410b9f0e0dd433b40f59506214a077cbf301de13da078c975088903be65f84f081db187424f40e783da39c2070cbeb0dae21342db40cd950e1ef2064cbb70e6a226c36340c79f0e0dd43a240c182be208205ec37516a502ce7298e051cce096c5f58be912ce1f32058c57f0a06142406d8541035902be5f581990e5e0d8a054c3110c2e14a2053c0230fa610da051ce531c0a076c72d8be9058209944ee845b1ca611dc4ee863b03ad026e1dc85ff013614ec0d6409982d21eb2045c38109a50216230862080fb1d8457e8b27154901b647e814a80d70fec4e64063966e2a0c4878b05064d018603080630f621f041604067960a1d3457a406384c601867338e7117d62774211847680b7065436c40578de6065a029c2ed1021013e04e873a80972fbc58589bf1382118a023c4c109b900f619b8244806f4074228402f9cd2184c143887480272fbc47e869c8007004c00186f5005e011a009c013005e000c4018bee8027004c01e802f0006012c1bf804f006e083c357844e809f2fa4232820f0d5e113a01ec03d005e000c4018bee807b012c0178beb176e000c1bf80131332034c01e8be90aee11941078a5f11de1abc40786490cba11fc07684ec807b012c0178beb00060b5401e8bee8097012c001802f10062fba025c04f17d2004c029804b02fe0adc2cb8003005e266406980570c92022a02bcbf305b625e44868b850c4e166c573831902860c4c15f405380a600bc001880317dd014e001802f17d613a43c0804f17d2004c3b98649008e1be43648206809f000c0178a5f1332013c1cf8bee809f1d544428003005e2664009804f0aee014c00987730aee000c3aa8885005e1e04274853f0c92197437c8349090a1b24275405397d614fc43986f7153e05e4324819d0cc21972027c02f0026000c01b8a5f110a165c0278beb02f60b8c023831317de2c2c02987050abd014e446870f03b1013e001802f09d2011c37c86c9005e000c00987810c92185c174404784162fba009c02f0006004c2078bee80272fbc001802f14be004c487899904a2014c26e4013805e000c4cc801317e61e0416d8bc705c22a5c5f5804704ea013c5748bee808f000c017801313320b6c5f98a9705c2223452f890f04a229045258047025a20d42724047800600bc00982db17e62a5c4cc82e1111a1e044878a5f045e24343128bc717d605fc1e98525072e2d0418989690d5e113a009c013005e000c48785b117de00f616587da802700f400982b702fe186402385a512ba1c9c182806b0166067c0f84047805e000c0098a5f121e2664128804680272fbc4828003005e266401e8a5f0a86094424e80570b4a064c02d82b500c2006c00e80410c5e0e94009837b015d0186017800313322fbc4828a5f04a2019c02b405b8b4a064c2618063093a2fac46c8121016e04b4097813101e21894302802d0b6e07d42bf88510a6a2bfa02bc02f00062fac2748bef04161be40178a5f120a2fac425889b166e1b3c36b884d132204341b14053800600bc52f84c10fcd00f601e8bb517d62fa4029802f00060b540ba88850eaa14fc59888d51275014e01e85a500c62fa44428388809f034c1b9403d97d21d5401e83f7009d00f60178003121e266452f8251008e00f45f5404f8eaa221429f4047856e102c25b81ad0a8e1d64189843316820524584403d90722fa2001c2890005004e0d6805b028d000e0018bb50079000e009802f0dbe004c0018beb005e26c41c280470b9d000e02b803d17d207945f980610aee07e400185ed17d2008402980c9055d000e5f981e500ae2fa401e806117de06842bb8905005e004c5f58bb700c6157416787e90bda0ae403686f90dee035446a8003003202a40278be917de06842bb8905003202a42508099099e17544d788b3062e06dc0b580c1063a12b428180a303ea0fc408980cc809f049402780a307920f8c106406d8b9e2faa001c013005e2fac5db805717d206b43348003008220cc18b89af0f2209ac14b81ae809f235406a8beb176e04840928461016e013c24482f50e660702030cbef120a2fac0f0801280a70bb4073403d802600bc01e890f0fe900f6009802f11de243c52f8b2f12e6083c357805717d2079402989b1060609441bf83a911260ae408c82b70079014e009802f041e1abc4778a5f00ae2fa40f28bf31126014c2cb806102fe0adc5e883b50ec201f406a84e680c32fcc5f7802f00262fac5db855d010a297c477890f165e053c344806d0b82195c053881280a7004c01788ef121e) (ReplayFast.packedGroup 6 0x381c1118be9113612cc7338bef1c323a4c0338bed0ec20152033c761051217f410e83c309e620fc0a78d951b0a08e42218887026606240fd8add13ba12f448287610cb20ce45f5889b09363fb46c28953028601f47fe8faf1cce1e144498f1f0f16019c48289b103d621ac1c68b7b07520b1423340678c2e13241888067088204341024067823208ec02e8f7313321f9c0a689fb13fa019a02acbed0006001c5f5883917d2226c4a98bef120a0f0c3c280a511261aa415c81ad00ee19340dc8657009201545f58bed107e17f4425889b135e22cc057872f0182080a02ac0a500a2001c5f68beb10722fa4354889b0052254c1e18bef1126241402a824681832b8c0a840a5800e2fac41c85fd107e2fa401488f7000207e430a4067909e16da02ccf1f0c6501565f5896513f627f42e24051800e2fb45f5883917d2226c5f7805100521522028c761120a17f41e18953107e139c32c8a2b03d21e142f6810f00920ec201bc785005d00a60038bef17da2fac44d8761166e053c27984e7110e00a2017c3a90bda05ca014c6f90dee297c47d884b17d6173427c80e10dae21345d1899106462782003cbef0c0e2fb417b8be9120a079c1d58289005e02d430d8007148e1d840148bef0c0e24145f686f70df2171c01b402989ce0b9c1de846102b22aac068803b00522d0c4ea40378bda0ef42f4402f97da2fbc3038007120a0f9c10585430df2171c2af4007800e0ef411383bd17da181c3fe83650c0e2fb40018bef120a079c1d580e305ee2fa424d8f35000e0ef4144806d0bda0ccc7f683751f0e3dcc70c8d950a2a07d40ea8e931ffa0ce41cd823d005e17b41de80b50c360e4424186a30c8a18fc3fc85f9095e014422382b30182065a017c02f17da1ff45f7890503fa2d9454c8a97111a1394117887b106900be4f682a90cb62b741308140800f2fb43038bef0202039c5f680031c322fbc30382891b2a14547b980f50202361421a8007029600bc7d781d502661d847498ffd0c320ce401b8fed11260164703818900aa2b7425e806717da000c303828917de04046c280071c32365428a8f7301ea10d40a5802f006e224c06a81da80cf173c2738461036a06ec7b9849b00ba3c7c11d405997da1d84442853f17da000c70c86070512365428a8bef0202361421a888502961c9c7b980f5000e00bc01b889305721d8427980d50512118405a88de806f2fb45f78607120a1d8416c8ad904522a1c5a0888d00b2139a017cbed051236540ea83e11d262fa4052813f0d6620e401781ab1ffa1c9c56e84bd0672041c0a280371fda019a0a5cbed00062fbc3038289020236140038faf01ea3dcc70c8d9503aa04cc4828e931e6a126c17b814b01ce175c5f48e071fda3ff444981890672015456e8b7300ba1d0478f410197de181c071848b091e120c24380f505ee297c5f4860717da2fbc48281e70756052c2f6828903d21cc4449839b047a01441b786710d5e0b9418740f597da181c080860701c6123c07a417383d203a207acbed17de03d4482876106d611240f38be915322a5c1d5888d168605ca071cbed0c0e2fbc48287610bda07c42f680e3077a29aa0f8c61b077a0e8c2ba80f506d611240f381fd17d22a6454b83ab0752223411e822f0bc2270a071cbed0c0e038c08041b59cd204cc5f680031c323a4c0ff8205042a06d20edc2a302d202743c2825481c7038c24c8bed0c0e034c5f789050ec203d41b5844903ce2fa454c8a9716ba0eac44685e103e1074628a82eb1b29071e37c874a80f723ec585807b125d05662308bed113602d4164861911420ac4400821f019e056202cc61917da228423089c5099202d42e1831100b220f20e2c26d0ad507060e0872b038904064878100838b076c0e241999ffa0ce40cc41bd9f1e202c1ad83690c6a0a040de81d1038e09120e2c31b0489040608087fc80ab2fb40018e190266365474980550a2209c41024159816a2fb423081c502b1083606a87fa80f72fb4106807a80cf2fb444287610ca621cc47986f70a660fac58e80670f5e1a2a11fcbed08ae1ffa0b9c78503d217b43e54113966e044c0b941f19362180412f41af8a6221ba0d1c241034500f65b0803c83471cb428e81771795067e05a824c83331cac0e081db034505067d785d7051a067c33b8140806f3ebc0dd8b61047e131c30681af048a0c6c01b89ef11fe2d4c0f682f71e41050626381f0817b15dc0b481410e0100f60cc8ac3017a00f2123c78508cd08f6096812b0f95039e4f588d5120a12943b083f31266176426a876e80b7016c70c84a701cd08be5b285f109b108263f18617077a144410487d90be216144bb874e841b1bdc37c81ea840f2cac44741fb9b2a145470c843501cf039c3e089b680af060402b4085805602142c541f79f0e0dd455f41e18776065a0e3c31b03c2071a0cdcf3516e6066a0fac239069507560ea8238814f059c00f801b07a6029a0eec677017a12c40ee41f39cd22fac1be835283373cd40cd819d17121d020c9cf35158e064a0f8c60d11fe07c201ec4c711fe00f20f8c9ef035e00dc0d1c31b0489031e7f683751f0e031c0d141ed84761e8a0f0c339202500f64f7835d0079068e7c7880b06b60da40d781e1048900f60d18037007907965f5835483c30c6c19c803683271db45c4819283b305fc5c4819080bb)))) (q (q (ReplayFast.packedGroup 6 0x186c10a88c2806b1bb401a848d08e62f9c0378beb1136006424481810e5e011c15389a10cc1011e00c883f05f213c407786030e02026429882b90e4100d601a86f700de2fac3b08404808b08045f9403586862fbc24684731236011c5f3806f17d6226c37680190112297c36b8a03066a0b1c39487150ade01141518059030a08b434d8035023102260378beb17ce1bb400c889b091a1214070869b021a139c446869f011104363768bef14e2038434d806f17d6226c5518577008e038434d806f17d61bb400c889b016e2fbc1a1848d091611cc242847f123602cc278860309ce13cc0868149062610e430e8110823317fc215411195be1c02086cbeb113628c4446833502e215bc4128315045903860378beb0dda04e44dd80dd03d602ca023c6ed008d01a610a8562808f011c5f5800317ce0a8c04e845e808f2f9c151809d0932011c0698934808f011c0018be7013a126408680e10be6006408882a300d20b4c20e80a100f210a445e410d97ce011c24c8003013a006408882a301a624d408689bb137a28cc34d889b09cd043604e82a309e203bc301870101421e6a023c019134a0434023877b08f9011e5f380d3134a043400c84f10c0603bc2bb816903420a8c45a8047085504365f382a3021a25c45f7410d97de291c4878119134a043208cc16908a605e44bf862f01a6011c2f7842a8223121c242891081cb2fcc47d8a5f0bee0f9c37c80e4817315dc3b840998aee05a44c0870080ff2fb437b86f903d61bd432480d517ce001c2f781a9085e2fac086801916ea2df403f8bed0dee1be40b78bee80ff2fa4151870102d215dc1cd80290a560ae4390847308da124c540876100fe172c016809911ae02e4411812080ff2fb45f5889b09e6001c5f480370c921c2410c84d7000222343978a9b045a15bc0c1818700fd043e5f98a83016504365c080190eed041e6ca8133023904065f7849b1e6a3c7c7c389db033a0dd2044c1b70e5e022433040f5951a0f4c19740cb928e032c09440e781961fb2071c9b117e503862f983bd0811032652388fb147d03063b58a85105102ce5f9801909ed02ae5f98019134a03ba047cbe90aee0594256808f0639029641f809b8bfa07aa03fc2370456224203cc07f00f20922048c88d1062000456684f68007000c5f34083854609640bd407d810601f2046cbed1136016a045c2e50ccd0216020803b05a60782040c54f060101f6046824880ef09fc31d841880cf0d4c1a784b31ca60882022c2a30692010433787dd0cc21a5c022815c80b716345f6404f809e026a02cc097025603fa02bcbe70ff6027202ac5ff085500ae069849901fd00665f6883f00b2226c02a8baf175a2f9c3128b370ec2243c45c85fd09ce13cc0f580d505562be41d58bef14e204445f4816900b62fa41d584f30556139c06a890f17ce18943018b4d12420e6c380852f05721c8425587d100562fa40b484f30556139c06a8be700321c7402086db0802146c0488025034a158402b402b87a606e426e802b104d016e2ab84ef078202742ff87850f96077c18e84ff13a21ac4295828f0e1900ae01585390d5e1e6202bc057045901665f6890f0a9501564878bef00aa29c45f6405597ce0ef45f68b5d0c4a1a344b7821b0432035c028cbe90a5a135a01bc5ef02d900be5f684f30d420aac424400593d20df431d8a6f17d60014014875717d202cc70c86a5031a2c5a014c9e701b61bea001c00317d9002e4f781c0800f2fbc5f6800717d6226c41c8be90052002c3b089050bfa0f0c41f808b0cb200bc30b8bed0ec20ef402a83a9138a0eac5a08aa4805f2fb4001800717d620e45f480291f0e002c3b083c30512381c1118e93043a110c5f789050bfa20fc32c808b1ffa04cc70c82391b2a36140c484b31cce016c12989dd1e6a126c2e382f3075600bc2e780d50fc61e141d4806b00ed00be19c8fed1ee60dd401b814080172fb40038beb00ce002c01785ed10722fa42bb84c90e6a226c3b0828916620f0c4a980850f0a1f2a017cbed00ce1e345f7400b9d26001c5f680031c322fac41c81d104720a2c56e8d85107e019c014837517d20b3c7c38e070966399c005889b17de3cd40a3849b11f604cc03e8d9503f627740cd8b730ec217f43c685cf078616b41c08fed01aa23143c28081021609740288577005d01467d788ff01aa1e143c685ed0aee3fb459e88fb09363cd46c283bd06ea3e1c30b80510d521f2c31580590be22cac78f81b901562b1c0c881bd106e0b341c78f730b8224942a640819e6a1db478f874080fb2cf45f68beb113608fc0f2868280b33614315805880a31444028406780520ef45f68003000e2fac41c8be9059e381c111889b17de386474986170ec20a242fe821d078620fc2738d951b0a08e4221806701aa04cc0c48add097a01f43df88430102015203ec7850fc6361448286171ffa0ef41ba8f8717d6399c79a819b09361f7c0288b731fda1aa431583390c122cac0d685f103262b1c02c8faf08ce16140dc810b02fe131c3a788ff03ee183416389ef0d7e2d7c0cc40678cb625ba01bc0d3006d01564a9820680a323ec2208209099622aa014cbed0006001c5f5889b17de212c0148735176e0cac1b180e117da226c3b086e111ca13cc41f80c910360e0418b88bf10ad00a6028802917da000c0038beb1072) (q (ReplayFast.packedGroup 6 0x44c5f9405980b22fca015c02b17cd01460288be6822f0774085406780ce07ca08ac2f717dd018670c84a700c1002e013800a803300645f9407b80f62fca063c027018d044601381d680e3009c038406380c62fca086c02704250416013837081ff1a045f940fb8b8e2fca07cc93f17e503ce013807081e325c45f940e7804e1bb2004c00917e5039637e8bf281c305bc5f940dd868a2fca06dc0270bd1033e0138b868197009c4fb40c995662fca062ca7117e5030e4b08bf2817f009c1ab40bd804e16a205cc32917e502de5cd8bf281572a5c5f940a593762fca04dc23117e502665bd8bf2812726f45f94091974e2fca047c9a517e5022654c8bf280ff2fa406d8a5480b32fac00c8a9b0e5e030a026caf7148500e64528104804f2fb4003802717ce013404e85ef01122fbc01c81b3043600dc1e58be90eaa10b43788b650df221ec041834d00fe20743e781ad019e1cea01ccbef0112001c0138be7009a02742f78039042a174c10c8beb0032016406a86f70df207ac378834117d205a43c28249011e00ec04881970f7a0b9458185e507b1023e5f383410f0a209c1e9871f07f9016601c821517d6023201ccbef0112001c0138be7009a02742f7867917d21acc3aa842d0dfe0fbc5b28a9715322d04446887b0106092c4c9881d011e2f9c04e80f90bde065c452803900b21f1c0d683d309ea01fc3f985c9018a149a047cbe707aa0b943f64089920a2fba026c02717da013437b86f9121e171a026c04d17d60232026c089000e17bc5f382430c322fbc4b0820b01a60134230805a81132fb43b086f5090101fe073840880d30b4432682ff0109009e0138bec801f17bc0078be9034a01a2023c0d517de291c5f3809d0bde065c05d88fb019217c44cb823307560bd41fd829d0a19009e0238beb1136009c03f868f04322f9c10d805117de1a8437c86f702dd01fe5f78a7117d901be5f7865705e2216451e406997ce2fa415180bc80af226c2734007800e2f9a026c4c1016a0f3c4174047804e0854347403597da005e3768057009a00d42418475008e2f9c069806f016e01a4151859f013200ec00b86030196242c215406980fe011c034806f140a285a03fc04d17ce05a4325405797ce01fc02b812d0256046202bcbe7006a11d4069805680ff00d40d3804d0906011c034806f016e2f9c2cf80e517dd01365f58093008e006427b883f013500d62608be701a600d43c7804700d201345c28a17003202645f5404d97ce00d404980d300d2011c2378487035201340b48577054611ec03f80b9097e0f3404c86030e02022410883e5011e00ec02c8817039d023e5f380d30922089401d83a6811305540e482b9008203f203fc04700d22e0404c404d82d215dc5f58019015613c4301894b0e0202fc026829f0b262b7a026c04d01e5011e1e78069008e226c049876100fe139a034cbe7006a12640348649078a1a52034c3b9012601a400c80a509ed01a62608be701a60a8c24c809d126a0a945f5809300de00d43c7864701ba016407f808f011201a206ecbeb17ce0a8c04e845e811f2f9c15180b90a5a03840d6408997de2e0c08b858f144a03bc0448a8b13fe2e9c5cd89f9111a23ec2728b4b066901a601a8be701a61e3c32382a30932027449a8beb0af2024c03780b70396023c1d9806909fe1a5c2778623035a2a24545843f111a05dc2cf80b10896111c08a803b0d422862049cbe701a600d40498be700de056c51983c1006a26944dd89b10d36126434a864909ce1394230889b17d6023c034862301e1024e5f9864909821c1a037c06f17e6024c07d8beb1136006406e84f081f72f9c03783d1012601a440280d9032d03c606982a30932027449a84c1077202d446583e5007603ea058c623024902665f383d100d220140cb803b01a60ec2034c06917ce0a8c05a84c101a62fcc24c809d126a026400089b1137a28cc0f1869b0766188c13784e6813302d42608bf30c4613c400c830d01e101a61e68be7054613040698bf3188a1264152809d09fe24d43118069136212ba034c0b509822fcc03484f100320c34093891902ee09dc2258447022a1622049cbe700de2fcc04c80cb011e2e140b480b90546180c04983b30492025c215409397ce06a415180d3008204b45f789710e0203f42da849305660aec365408f97ce2fcc065860301a6024c15584e50dea023c2da84610ec213ca047cbe70556139437a82a101a6130408f86410c8e274c24c85770c520594047810d0ca5023e5f382ab05421264314816509ca1bd406984c1023e19043238577021a2f9c279827d011d024e5f98be70c06032c4e980d30982047c05a860317ce126406987850c5205941ed86410c8e0ee439c8577098204440498697011e0c7405886530d6e151423086dc8223180c5f3849901a61e1431481650c82191c1dc85770fd61fec223812f0a0d0436230819f0a0d038606c83e502ad032e30180d3170602745c082a309320ee44a287130196054a04cc06f17e62fac44d80190132037407740998c0602642608be701a600d438340dd937626f4519869b09cd0266320864708ea2f9c06981108113158c2788625034501be037889b01121cbc376865101ba1d84458408980de02645008088813328041e786490b8a18941ab408980321712037cbeb042a186c461404797d6) (ReplayFast.packedGroup 6 0x13c7d7802d06ea3e1c7b980071ca6016c6c2819517ce1bd4083845d00463a4c21d862d15ba3c7c24b8bd5098e043473383bd0266365406a809d00b217bc7fe8339019e03cc30680331c0a028c12d85eb021623fc005856503ee19b40f68acd01760012016c02d077a17bc067402d877a016c0038be7004603545f7809d00b217bc01784ab11ba0b4439d8131025e0ae40b380a105260c7424f85730ada190c01680bc8067001c10c821b17ce027402c85ef13ce1bec4038052805f2f9c0038023013a01642f7802f02ce028418e855500e100be02d8be70e9208545f5889b013e222c02e8bef0dee1be404e80590bde018c03280bb005e2b34024800100662c2c0a1818f04ad01965f385ef067d018e02d8be700ba2fbc06a809d00b20bd417682b902060124585850c80a70284029405d920a2fba02dc105042a2fac44d86a080b32f9c151810517d20aac04f405791aa1f22027cbed01ce00f2026c577010e057c14a4045961623542df403f8bfe2fbc52381690aee140c27982f50f0e1e24482850c807b007401587fc80771b544f44039812e00f2012c2a3013a1c2a00ec01d120a2fba00ec007022a2fa40b48be7054617bc012802317de007404b88150492185c01c820d04160f3c065848300c9007601d8be7022a2fa4151802500360074020861701a60ae401c80fc80772fbc2f78bed07a61c7c0f3403988ea11bc05f403380c62faa012cbef00662fb45f7890f0046009458185df019a037c4a78b0101820132012cbe7000e0a8c0118bed13422fbc2a18617121e17bc3b08b37007e00945768997013a07bc035808505ca00e2019c2f717d1009e028802280430c240ec81f6802f04ec09a813d10522fba004c76d022d000e0038bed0ec2009c00b8ae100062fbc47e8bed006a00ac346400397da1d8400384f3055617440138b3717de031401f83a9024623f45f3865100561e144b580091656000c301809910ce0e5401082f10b322d345f940218ba22fbc1ca8bff064629143a78a3f078219fc2c2862300b1000e5f6805b0dee00ac3b08bef11fa13bc4da87c3014a28b43c98585000606b43a1874e80132fb43b08bef11fa00ac4b58123001200ca00bc00717da2fbc47e803b000e2fb444d802711422fac4518bef018a1d8459b803f024623f43118017005625ac1b38b070066008201dc02b0d1900ce5f780e3017229140224027800e2fa403d8bee8047008c5f482f717dd008e5f6803317ce001c15180230082027442485f30ec2274c02b8bea804700cc00385f317ce008c4e98bea80472fb401985f317ce008c01d805d00660ef4019804f000e17cc5f3803b13a6399c5f78905032a019c72982210046297c33c8e9302d23fb424d8f35013a3ebc78f83310bae01a41d58b0b0586196c537874110ea22dc4ed80270d9a16c41078925124e05d42c3406997de24140f3405d877a0ccc537805d1fda013c7d78f8706ea3dcc79a8bef093600cc0038be71d26394c2f989d31cce0a1478f83310bae2f5426386f51b0a36540ca8133023a088431688b70d8a04244ee810b0e822b0c063405d8ec2015a013cf731ffa0ce4013403b80da2fba011cbe70066001c01d80230be60cfc0f780370dc900ee5f3803b0362008c01985f3054602745f789050ec2017406a86f70206196409580e880bb1d84202402380662fbc5f3802300760172011cbef0066001c5f3809d0be60a8c40e821b00f202840f781970ec217cc482802316822cc4185852280c7226c057405d800e17cc5f3809d05460284482807d02c601740118b4100f202a202ec7670eaa0732029c2a305ca0bb40cb82170359013e5f38033078a001c0f78037011603640cb402b81560224015403397de2fb448280150dee1be407d402b911a0052012c5ef166e0bdc03f80238e3e2bca00acbef018a008c00a8be9011a2fac48788b900b61d8459b803f0c4600865f38ab908c2027415180b1139a11ac17682e5114a0ae4019809500d22fca00ac04f010200ac2ff80810042017417b8be7009e06a401a80530e9603840d9806301060324585890f025a04bc095813105720f4c3fb830701ca291c06e807514b629941c1850905ea0b7c0b58161002a1434330819706760a7401281d308ea0712040cbe7013901d62a7864f01da149a02ec177011a2faa010cbe7013a0bdc5f3804f03522cdc03a8063019200840b3853101020c72010c02b17ce04b409782b9025604c43ba80210c161622015cbe7010600aa027c0530e9603840498b3700ea018c17d8be705ee020c064890f018603e407b804f023622b4168873b0bfe0ae41e987c700f20202029c74b01c2024c0d98be70d4217f45f580d30b7a034431180b501fe05f455c404f90f6014a011cbef01c6243c04d8be701a6008c0418a5f1482195c105804e807b09ec12440238ec20dfc487809b17ce020c52f80e31482059c01e8be905f6008c5f58279014e01742788627016e02440d7869911922d04189897303162fbc493897b12520fa202ec2fb17ce020c30182491159008e0b385310046007c00d81bf17ce038c487810f0032241c06985ff015a265c5f783ab115a197c03e8249058e10dc467403d921e026c01a81670a622cdc43c803f06390086010801d01ea2fca013c03d004e0172042c08517cd013e0278be680df126403740038006))) (q (ReplayFast.packedGroup 4 0x1ba000c0010029005e000802a80270004070401180020062007c00101dd003600080f0801700043a94009800202ca003c0010cfd0016047800197da17bc00080db077900065f7800517d600043a481c7080a1bdc0e1400197d6226c0038be7134217bc01e8be9054605a42bb800111361942000c00b17ce00f44d08009009e2fbc0028001105204ec0e1400b813a0ef40f7824909ae0b942108407143a010c02088490d4d00265f4800709ae08640124005800e2f9c0028be9006e016400e800f00a1001602c8be7000e394c0028bed007a3a4c0868e671b0a00245f7803d0bde03ac08840099b2a041c00481330d8a01844ee80a31cfa39fc014857702d21df4506400997ce013c04e8011001a3cd478f874117da001400b804f1f5e00145f78bed17ce001c04e8011001a150c7c3849b1e3e3cd47298749007a04345f5889b1b0a065411081070c5a22dc4ed800911fe3fb47498e6700ce0cc42eb8101098e04cc6ca88fb148e3ff419c860d0026002c03b8021007e00ea00bcbef148e1d5459780570aa6005c11a804b0701004602c8007043214da006cbed021a2fac44d86a10992008c02f804f17da00f41a38011001a00145f78a4700b2011c2ca831113822ef2011cbed007a22bc4d08be6800b2fb4002805b17de241402240059fda) (q (ReplayFast.packedGroup 3 0x10aa000c0010dee1be45f4801317dd001e5f78007001f005c06b400797ce2fa415185ff013a00f400189d317d60044010801517ce2fa42ff89d317d6226c00882a3013a00f400d801f0ce620fc2b7872f00aa001c0074015802a201c4238019003900565f385ff066602745f4800313a600845f5889b002205a4151824917de23ec15c880705a2005450685670baa15bc37c872f000d008606a8000802b2f9c2ff833305722fbc47d82a3013a00540818137026a04e437c86ab0d7500761df8847004d006602687e5010d00565f382a30f0a2fac44d80110bfe02741998073035a13fc14c85b70ade1cbc4ef800713fa) (ReplayFast.packedGroup 1 0xbed17ce001c002803d000200d45f78a47046a1be437b800b073e1334006800302d20a8c00b800f001229cc5f580390062))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000800080080000004800010000000000000a400a010000420000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000800080080000004800010000000000000a400a010000420000080000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000800080080000004800010000000000000a400a010000420000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 58, 76, 85, 87, 98, 101, 103, 156, 175, 178, 207, 219, 235, 250] 0x4000800080080000004800010000000000000a400a010000420000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j8.mp hpred)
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
  · change Q7.OrbitH7.ext p d 49 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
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
  · change Q7.OrbitH7.ext p d 89 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j9.mp hpred)
