import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b633c668cb)) (.fork (leaf 0xee1bc33847) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1ee3d479873)) (.fork (leaf 0x1c22844f89d) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1f23646a899)) (.fork (leaf 0x15e27c4888f) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x17e2dc53897) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ae354698c3)) (.fork (leaf 0xf21d439855) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1de2c45782f) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1e639c718c3)) (.fork (leaf 0x1b22e44c889) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xb6565234)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1be3446788f)) (.fork (leaf 0xde1ac3382f) (leaf 0x12781e))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16e2a4538a3) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x16a2744c895) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1722dc5a8b3)) (leaf 0x1f62f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1b235c69897)) (.fork (leaf 0x20220430841) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1322240c809)) (.fork (leaf 0x1762d459893) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x17a2844e81d) (leaf 0x13e84c))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xc6d8623e)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 1 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 6 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ba3446684d)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x14e29451883) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1a228448889) (leaf 0x10e615266))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1de33c5788f)) (.fork (leaf 0x1822e45b899) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1e636c698c3)) (.fork (leaf 0x1ee1dc33837) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x6604c)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x12964b276))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xbf57723a)) (leaf 0x2023045e8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1a233c668c9)) (.fork (leaf 0xea1cc31853) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1d22a452889) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1be35c6789f)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1378be))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1ee3cc6b8d3)) (leaf 0x1f62ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x19623445883) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xce12423843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x16a2cc52895) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x10a131) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1be2844f89b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xce595242)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 4 3 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 4 (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 8 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x19a32c6288d)) (.fork (leaf 0xf21a433849) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1822844e899) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1be36c6585b)) (.fork (leaf 0x12223c46889) (leaf 0x1338b6))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xee1cc33863)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e635469893)) (.fork (leaf 0xf21dc39867) (leaf 0xf15db256))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x2023c470881)) (.fork (leaf 0x1de2bc5382f) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1762744d88b) (leaf 0x125643484))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xba56d236)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1de33c4784f)) (.fork (leaf 0x10416f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x115195) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1be35c678c7)) (leaf 0x1f62fc5d89b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ae34c63897)) (.fork (leaf 0x15224444809) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x7a0d40e815)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1d239c64869)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xca58d240)) (leaf 0x1ca35462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 2 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 7 4 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1da1b43584d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1a625c49883) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1722d44c839) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021fc3b83f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x640a813024043084)) (.fork (leaf 0x1e22c457891) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ce38c63867)) (.fork (leaf 0x17a2744d81d) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xc357f23c)) (leaf 0x1c631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1c234467891)) (.fork (leaf 0x1e61cc31833) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1622bc558a7) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x202384688a1)) (.fork (leaf 0x1422644b889) (leaf 0x11de34270))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb255d2b8)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1c23646b899)) (.fork (leaf 0x19a2444688b) (leaf 0x105e04262))) (.fork (.fork (leaf 0xba14426845) (leaf 0xda1ac1682b)) (.fork (leaf 0x17a2d452835) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1fe3bc678af)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xd1d9c336)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 5 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 0 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 9 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b633c658c3)) (.fork (leaf 0x1ce1bc33847) (leaf 0x124898))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1ea3cc59873)) (.fork (leaf 0x14227c4c821) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1ba36c6585b)) (.fork (leaf 0x19e27c4788b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xba16c2a853)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1b6354698c3)) (.fork (leaf 0xea1cc2a835) (leaf 0x12b826))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x2023fc60881)) (.fork (leaf 0x15e2ac4782f) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x17627c4e89b) (leaf 0x13a844))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xb8569236)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1be33c6588f)) (.fork (leaf 0xde1ac2782f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1aa2744a815) (leaf 0x114e22442))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1f63cc5d8b3)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1b235c63897)) (.fork (leaf 0x14624c41803) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xba1340e80d)) (.fork (leaf 0x1762dc598a3) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1d239c728a9)) (.fork (leaf 0x17a2744a81d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xc8589310)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 2 3 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 6 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1da3344684d)) (.fork (leaf 0xe21b43582d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1c629c51883) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1c23746d89d)) (.fork (leaf 0x13625449883) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1722dc4c839) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b235462855)) (.fork (leaf 0x104a07) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x79072)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1de39c718c7)) (.fork (leaf 0x1422744d895) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xc157b2f4)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1a233c66851)) (.fork (leaf 0xee1cc31853) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x2023e46c8b9)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ee3cc738e3)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19626c45883) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xb212423809) (leaf 0x14227c1081f)) (.fork (leaf 0x1722d452895) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1fe3bc738af)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x122894)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 4 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ba344668c5)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1f63cc59873)) (.fork (leaf 0x1c22844e891) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f636c6985b)) (.fork (leaf 0x14224446889) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023fc4087f)) (.fork (leaf 0x1722dc5a899) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b635c69853)) (.fork (leaf 0xee1cc33837) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x87)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x17627c4d893) (leaf 0x13b846))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xbd5732e4)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1021c437831) (leaf 0x1288a0))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1722a453889) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x16e27c4c897) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1be36c678cb)) (leaf 0x1f62ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1922a444809) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x103145) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3643c85b0b416628849032) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x121812)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 3 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 89 [90, 91, 81, 73, 121, 25] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1a233c6588f)) (.fork (leaf 0xe21bc3584f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x10f1a5) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1aa2644a893) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xc214426811) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x2022043f87d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x12620c09803)) (.fork (leaf 0x16e2d4598a3) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1422744a81d) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xc4d82302)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1a233c48851)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1de2c4578a7) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ce394718a3)) (.fork (leaf 0x1722644a889) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xb4561234)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1f23646b899)) (.fork (leaf 0x19a2744680d) (leaf 0x107607262))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xea1cc1a833)) (.fork (leaf 0x1722dc53897) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x2023c4768b1)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x123896)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 5 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 1 2 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b6334658c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1f63d479873)) (.fork (leaf 0x1822844f899) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1ba36c6985b)) (.fork (leaf 0x19e2bc4888f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xba15426845)) (.fork (leaf 0x16e29c4b837) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1d439855) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x2023fc78881)) (.fork (leaf 0x1de2bc558a7) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x13e2744d893) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x11b806)) (leaf 0x10f1bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x19e32c6388f)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ba3546685d)) (.fork (leaf 0x1aa2d44c895) (leaf 0x114621440))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1ea3cc5a8b3)) (leaf 0x17a2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x14622c41803) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x19222424809)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f23a4738e5)) (.fork (leaf 0x17a2744a88d) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xc758730c)) (leaf 0x1ca31461845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 2 0 (by decide))⟩,(bitC h 29 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 6 5 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1da3446684d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x15629c51883) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1c23746d8d5)) (.fork (leaf 0x340580a012223846010) (leaf 0x134838))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1ba3544e895)) (.fork (leaf 0x1722dc54839) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ba3646a895)) (.fork (leaf 0x1021e43b839) (leaf 0x12d82a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x72064)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1d239c718c7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xc05792f0)) (leaf 0x2023045e8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1e2344678cd)) (.fork (leaf 0xea1cc29833) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1d22c454889) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1d239c728e3)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1c23646b8d5)) (.fork (leaf 0x15623c45883) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ea2d459835) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1e23bc678af)) (.fork (leaf 0x13e26c4b88f) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xcf597242)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 4 5 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 8 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1da3346588d)) (.fork (leaf 0xde1b435863) (leaf 0x12581a))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f63cc71873)) (.fork (leaf 0x1422744c821) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1be36c4d85b)) (.fork (leaf 0x16224447889) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x2023e440879)) (.fork (leaf 0x1822e45b8b5) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfe1dc39867) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x85)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1da394628a5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x126645274))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xbc5712e0)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1021c43786d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x15229c52889) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c237c6789f)) (.fork (leaf 0x16e2644b893) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1ee39c6b8c7)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ee35c63897)) (.fork (leaf 0x15226444809) (leaf 0x130830))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x13a2540e815)) (.fork (leaf 0x1e62ec598a3) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1d239454869)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x10aa13) (leaf 0xcb58f240)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 3 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 7 6 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1da1b42682d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ba36c6689d)) (.fork (leaf 0x13a2644a893) (leaf 0x11161b434))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1101b9) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021fc3783f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1e22c457831) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1422744a88d) (leaf 0x13d84a))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xc3d802fe)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e234467891)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x17e2c4578a7) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1e639c728e3)) (.fork (leaf 0x1b22644b889) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xb355f2bc)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1f23646b8c9)) (.fork (leaf 0x19a2344580d) (leaf 0x106605262))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ea2d452835) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x2023c4778b1)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xd2d9e33a)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(bitC h 27 1 1 (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 5 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 0 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(prev h 9 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1da344668cb)) (.fork (leaf 0xe21a433849) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1c22844f891) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x20238440861)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b635469893)) (.fork (leaf 0xf21d42a835) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x2023e470881)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1762744d893) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xb956b236)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1de33c6588f)) (.fork (leaf 0xfe1bc3382f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ba3344e85d)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x115623444))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1da394668c5)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1be35c698c7)) (.fork (leaf 0x18628c41803) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xda1341680d)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x17a2744681d) (leaf 0x133e604be))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x120890)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 2 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfa1b43582d) (leaf 0x12689c))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x13625c49883) (leaf 0x110619430))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1822e45a899) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1b23544a855)) (.fork (leaf 0x1021fc3b86f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x610a212422843084)) (.fork (leaf 0x1822c457891) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ee39c718a7)) (.fork (leaf 0x13a26c4a81d) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x11e88c)) (leaf 0x19631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e2344678c9)) (.fork (leaf 0x1e61dc39853) (leaf 0x129822))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1762bc5588b) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x2023846f8a1)) (.fork (leaf 0x110197) (leaf 0x138840))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb155b2b4)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1b235c6a859)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1318b2))) (.fork (.fork (leaf 0xb212422809) (leaf 0x7e0dc17827)) (.fork (leaf 0x1722d44a835) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1de39c6786f)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1408d0))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xd159b244)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 0 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 9 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1da374688cd)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1e638c59873)) (.fork (leaf 0x1822844e821) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f636c6585b)) (.fork (leaf 0x1a224446889) (leaf 0x10de14266))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1722dc5a839) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e635c69893)) (.fork (leaf 0x1ee1dc39837) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x4f01e)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x17627c4d88b) (leaf 0x128649276))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x11d80a)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xee1d439863) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1622a452889) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be36c6789f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x1ba36c6a8d3)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x13623445883) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x10c145) (leaf 0x4207c0e81b)) (.fork (leaf 0x1722d459895) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3d83f0780ed1d43305606c)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xcd593242)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 118 [117, 120, 126, 102, 86, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 8 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1be344678c7)) (.fork (leaf 0xfe1bc35867) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1171a5) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1c23746a89d)) (.fork (leaf 0x1aa2744a893) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1ee39c5b8a7)) (leaf 0x17a2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1be3646b8d3)) (.fork (leaf 0x2022043f861) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x18620c21803)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1422744681d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x11f88e)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e2344668c9)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17e2c45788f) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e6394718c3)) (.fork (leaf 0x1722844c889) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xb5563234)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1b235c4c859)) (.fork (leaf 0x15e2444788b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1722d41c835)) (.fork (leaf 0x17e2dc59837) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023c4688b1)) (.fork (leaf 0x14227c4e891) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0xd4da2246)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 1 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(inc h 10 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x19e3346588b)) (.fork (leaf 0xee1bc33827) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1f63d4798d3)) (.fork (leaf 0x14227c4e821) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1f63746d8d3)) (.fork (leaf 0x19e27c4888f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xde14427847) (leaf 0x20230440841)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf21d439835) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x2023fc7e881)) (.fork (leaf 0x15e2ac5388f) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e639c718a3)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12263d272))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xb6d66234)) (leaf 0x3783f0600bd1682b04e03c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1de3446788f)) (.fork (leaf 0x1de1bc35867) (leaf 0x12789e))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ba3546689d)) (.fork (leaf 0x1aa2744c895) (leaf 0x11462126a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x17a2ec5a8b3)) (leaf 0x17a2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1be3646b8c7)) (.fork (leaf 0x12622c41803) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x15222414809)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xc758723e)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 1 7 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 6 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1da3446688d)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16629451883) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1a22c448889) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x17a2d44e895)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e636c69893)) (.fork (leaf 0x1021e43b859) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x6a054)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1b62ec4d893) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xbfd782ee)) (leaf 0x2023045e8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1c2344678cd)) (.fork (leaf 0x1e61d439863) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1722c454889) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1be35c6785f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1f63cc6d8d3)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x13623c45883) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xbe16c0f81b)) (.fork (leaf 0x16a2cc52835) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1e23bc738af)) (.fork (leaf 0x17e2844f88f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xced96242)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 4 4 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 8 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1da374668cb)) (.fork (leaf 0xf21a433829) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1c22844e899) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f637c6d85b)) (.fork (leaf 0x14224447889) (leaf 0x10c611266))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x2023c440871)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b635c698c3)) (.fork (leaf 0xf21dc39837) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x5)) (.fork (leaf 0x1de2fc5788f) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1b62744d88b) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xbbd702de)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x10a16f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c237c6b89f)) (.fork (leaf 0x13e2644b893) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1de39c678c7)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ee35c69897)) (.fork (leaf 0x19224444809) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xba1540e815)) (.fork (leaf 0x1e62dc59893) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1d239c54869)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x10915f) (leaf 0xcad8e240)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 3 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(inc h 7 5 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xfa1b42682d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11161b268))) (.fork (.fork (leaf 0xc214426849) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3703e0600b91682a04c038) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021fc3785f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622bc48831) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ce38c53867)) (.fork (leaf 0x1ba2744d81d) (leaf 0x12de54278))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xc357f2fc)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1c234467851)) (.fork (leaf 0x1e61cc29833) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x17e2c4578ab) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1722644b889) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xb2d5e2ba)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1c23646b859)) (.fork (leaf 0x19a2744688b) (leaf 0x105e04406))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xde1ac1782b)) (.fork (leaf 0x16a2944a835) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1de33c5786f)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xd259d338)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 92 [90, 96, 84, 76, 124, 28] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 5 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 0 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 9 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b633c6588b)) (.fork (leaf 0x1ce1bc33827) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1f63dc79873)) (.fork (leaf 0x1822844f891) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1f63746d85b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xea1cc2a853)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ea1d439835) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x2023f460881)) (.fork (leaf 0x17e2bc5388f) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xb8d6a236)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1be33c6584f)) (.fork (leaf 0x1de1bc3584f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1fa3746689d)) (.fork (leaf 0x1aa2d44a815) (leaf 0x11562326a))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ba354668c5)) (leaf 0x1f62fc5d8b3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ee3646b897)) (.fork (leaf 0x18624c41803) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x13a2340e80d)) (.fork (leaf 0x1762dc59893) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1d239c72869)) (.fork (leaf 0x1ba2744a81d) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x120810)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 2 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfa1b43584d) (leaf 0x12681c))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1c62cc51883) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x16625449883) (leaf 0x110619268))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1be35c4f897)) (.fork (leaf 0x1822e45a8a9) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ea3646a895)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x2102202402803004)) (.fork (leaf 0x1622bc54831) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1de39c71867)) (.fork (leaf 0x17a2744d895) (leaf 0x12be50278))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x11e80c)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1c2344678c9)) (.fork (leaf 0x1e61dc39863) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1762bc558a3) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x116a2b)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xb0d5a2b2)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1b235c6a899)) (.fork (leaf 0x1962ac45883) (leaf 0x131832))) (.fork (.fork (leaf 0xa212422809) (leaf 0x7a0d416825)) (.fork (leaf 0x1722d452835) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1de39c678af)) (.fork (leaf 0x1be27c4b81f) (leaf 0x140850))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xd0d9a244)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 0 2 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 9 3 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1a23346288d)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1e638c69873)) (.fork (leaf 0x14227448821) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b634c4d85b)) (.fork (leaf 0x16224446889) (leaf 0x10d613424))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e635c698c3)) (.fork (leaf 0x1ee1dc39867) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x4e01c)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1b627c4d893) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xbdd742e6)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1d22a453889) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1b235c6a8d3)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x11e23445883) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x109145) (leaf 0x13e25c0f817)) (.fork (leaf 0x10f1b3) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1da3946686d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x121892)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 3 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1a233c6584f)) (.fork (leaf 0xe21bc3582f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1161a5) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c23746a8cd)) (.fork (leaf 0x16a2744a893) (leaf 0x13583a))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1de39c578a7)) (.fork (leaf 0x17e2f45d83b) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x2022043f879) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x14620c11803)) (.fork (leaf 0x16e2d459893) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x11f80e)) (leaf 0x19a324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1c2344668c9)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12a824))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x2023f4768bd)) (.fork (leaf 0x1622bc5382f) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ce39471863)) (.fork (leaf 0x1b22644a889) (leaf 0x139842))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xb4d62234)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1f23646b859)) (.fork (leaf 0x13e2444788b) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ee2e45b897) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2023c4748d1)) (.fork (leaf 0x14227c4e899) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xd45a1246)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 1 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 10 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b63346588b)) (.fork (leaf 0xde19c23827) (leaf 0x124818))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1c22844f899) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1f63746d8cb)) (.fork (leaf 0x15e27c4788b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1a233c2884f)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ae35469853)) (.fork (leaf 0xfa1d439835) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2023fc70881)) (.fork (leaf 0x15e2ac5382f) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1da394718c5)) (.fork (leaf 0x13e2744d88b) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xb7d68236)) (leaf 0x1161bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x19e32c6384f)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1aa2d44e895) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x17e2ec5b8b3)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1be3646b897)) (.fork (leaf 0x18622c41803) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xc611421803) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1e62d459893) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1d239c728c9)) (.fork (leaf 0x13a2544681d) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xc7d8830e)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 2 2 (by decide))⟩,(bitC h 29 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 6 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1a23344684d)) (.fork (leaf 0xe21b43584d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16629c51883) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1c23746d8cd)) (.fork (leaf 0x12e25449883) (leaf 0x1348b8))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1ea3545a895)) (.fork (leaf 0x1f22e45b899) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1b235462895)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x7506a)) (.fork (leaf 0x1822c4578a9) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d239c53867)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x13c848))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xc0d7a2f2)) (leaf 0x202304588a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1a233c66891)) (.fork (leaf 0x1e61d439853) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1d22e454889) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1ae27c4b817) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1ea3cc728e3)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19623c45883) (leaf 0x103e00260))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1422741081d)) (.fork (leaf 0x17a2e45a895) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x13e25c4781f) (leaf 0x13866927e))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x122814)) (leaf 0x1ae33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 4 6 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1da3346584d)) (.fork (leaf 0xde1ac3182b) (leaf 0x12589a))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1f63cc69873)) (.fork (leaf 0x1822844e891) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b634c6585b)) (.fork (leaf 0x1a224447889) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x2023f44087d)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b635c69893)) (.fork (leaf 0xfe1dc39837) (leaf 0x12c828))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x7)) (.fork (leaf 0x1de2bc4782f) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ea394628a5)) (.fork (leaf 0x1762744d81b) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xbcd722e2)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1021c437851) (leaf 0x128820))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1622a453889) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1ae2644b893) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1a233c668cb)) (leaf 0x1762cc5589b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x19226444809) (leaf 0x1308b0))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xea1541a815)) (.fork (leaf 0x1e62ec59893) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e23b4728cd)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13f84e))) (.fork (.fork (leaf 0x10c15f) (leaf 0xcbd9031e)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 3 5 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(prev h 7 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1de344678cb)) (.fork (leaf 0xe21bc35867) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ea3cc72875)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ba36c6685d)) (.fork (leaf 0x16a2644a893) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x17e2f45d8b3) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x11620c05803)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x17a2844e895) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xc4581300)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1e234467851)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xeadce252))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x110a1f)) (.fork (leaf 0x1622bc5388f) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ce394718c3)) (.fork (leaf 0x1422644a889) (leaf 0x11f637270))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x11a804)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1b235c64859)) (.fork (leaf 0x19a2744888d) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x720dc1a833)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x2023c4768d1)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x123816)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 93 [94, 95, 89] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 5 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ba334658c5)) (.fork (leaf 0xe21a433829) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1ee3cc69873)) (.fork (leaf 0x14227c48821) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1be36c6985b)) (.fork (leaf 0x19e2bc4780f) (leaf 0x133836))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xde1ac33863)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e6354698c3)) (.fork (leaf 0xfa1d42a835) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x2023e460881)) (.fork (leaf 0x15e29c4782f) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1b62744d893) (leaf 0x125643274))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xb9d6c236)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x19e32c4784f)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x10f195) (leaf 0x13683c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1ea3946a8c5)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ee35c698c7)) (.fork (leaf 0x13224444809) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762dc59833) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xc9d8c240)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 2 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 7 3 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xda1ac2682d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x16625c49883) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xe214427811) (leaf 0x14227c4e89b)) (.fork (leaf 0x1722d454839) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021fc3b85f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2402803004003004)) (.fork (leaf 0x1822c457831) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ee39c71867)) (.fork (leaf 0x13a26c4681d) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xc2d7e23c)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1a233c64851)) (.fork (leaf 0x1e61cc31853) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1762bc5582b) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x2023846c8a1)) (.fork (leaf 0x13225c4a889) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb1d5c2b6)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1c23646b8c9)) (.fork (leaf 0x13a2444688b) (leaf 0x105603262))) (.fork (.fork (leaf 0xb214424809) (leaf 0xee19c1b827)) (.fork (leaf 0x17a2d452895) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1de39c5786f)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xd1d9c244)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 5 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 0 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 9 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ba3446688d)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1e634c59873)) (.fork (leaf 0x1c22844e821) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1b632c4d85b)) (.fork (leaf 0x16228448889) (leaf 0x10de14426))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1822e45b8a9) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e635c69853)) (.fork (leaf 0xfe1dc33837) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x5b036)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1b627c4d88b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x11d88a)) (leaf 0x118a2f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1e61dc3a873) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1722a452889) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x16e27c4b893) (leaf 0x13783e))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1ea3cc6a8d3)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x15623445883) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xba16c0e81b)) (.fork (leaf 0x17a2d4598a5) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1181ed)) (.fork (leaf 0x14227c4d897) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xcdd94242)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 4 1 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 8 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1a233c6388f)) (.fork (leaf 0xde1ac3384f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1c23746689d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x17e2ec578ab)) (leaf 0x1f62f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x2022043f841) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x12222408809)) (.fork (leaf 0x1762d4598a3) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ba2f45089d) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xc658523e)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1622bc4782f) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e6394718a3)) (.fork (leaf 0x1b22844c889) (leaf 0x12163b272))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xb5d64234)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1c23646a899)) (.fork (leaf 0x19e2444788b) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1722dc1c837)) (.fork (leaf 0x16e2cc53837) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1822844f89d) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xd55a3246)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 6 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 1 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 10 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe960438234874719344c1862c873b1a8c59d869c872f0fd45528a470701046608b811905350e0e57e86f687031f2c4e3899c86ff2204442829886fb2a7c11f8aef04750dee0438a57153d0de61e788e711c1096655188b104b222d21bbc31b06420a6a1bacf2b1e750b6e16d8d8686e70b6c6c2437185b6360a1b7c2db1b010db616d8d7e858b0b14651436b858a32821b4c2c5193d0d9e1628c9c86cb0b1464d42c7858e32521b1c2c719250d861638c9086bf0b1c647435d858e3232166c2cd18f10d6e1668c7686b30b3463a4357859a31ca1aac2cd18e10d4e0058c6886970bbc608434985de303a1a3c2ef18190d161778c0a86870b545f742e785ce2f7a1a0c2e717b90ba61748bd0860f0ba45e742d197820c1c1688bb2867b0c1c5d74331952a18da197ca990ad50cb654a854c85af2a4c16b404d952e0132195c7d115490ca652987e513690c9e3518b210d410c9622586470d410c66305860d15690c063e489c70ff90bae156853f111a14ca171c10f15390b6e6bd80011af9012e17b804b05fd0b4e5f38be9059f152455142cd98da0ac463742c79912194c64542c5992e0ae464c40f998b2315c6158ae7185903a662080e91885002e0058c531882310c081800b05da0bbc62980f918023044611800b05de0b5462980f918aa30e461d8c2b185a307c607831917fd040e60a8ae5182d03e66218c4117ee2b6c5fc400b864a03e41778c1305da30141758bf505ce2f9408182c7059a0b3c16982c500163ce479b8b748017002c5c142c5858a2e42169c2db17350b3e1698ba8859b0b3c5dc42c7858e2f22081c2e317ad03e617782ed05aa0b9c1748c271852305460b8c111802300c5fb8bf917e22f7c5e880f905a20b345d88bb3175a2e840818b9e81f32f045dd8bbd01f20c02192c2ef05da0b5461e8c3f185630b418a8c231822300c18ccbef17ce2b545f44315985a30ac60a8ae1182d0c1e1838b9d05522e7a183c2cd17410c062f28a9c85df301c15a8c0885db0b541758bf285ab0bb417782d505a20b345e18bc5177a2ec45d98bad174204045cf42ef85d22f4a176c2e717c10bae17582e905c62f52175c2e717c50ba65e5800317990b9e5ec82ad17b50b8e16382d5178d0b1e16782c7176d0b3e16982cf174d0b4e16d82d317310b6e16d82e31e6e3cd45b942e380162e0216dc2c5171d0b5616382d117690b1e16782c717490b3e16982cf172d0b4e16982d51e6a3ccc5b842d580162dfa169c2c517190b4616382cd17450b1e16782c717290b3e16782d11e663cc45b742d180162df2167c2c517150b361638b93059a0b3c7978f2d16d50b3e0058b78859b0b145c342c7858e0b347988f2f16d90b360058b7a858f2e24162ca971709002e5498b768013002458c800a8583002458b800a857f002458a800a857b0024589800a85770024586800a800f0024581800a800b00145628006857300145618006856b001456080068007001455f80068003000455e80028563000455d8002855b000455c80028553000455b8002853f2a6454a8ab085372a5c5498aae85332a5454c8aac852f2a4c54b8aaa851b002c54880088517002c5478008850f002c5468008850b29ec005427b94ca002a13cc9fd001509ce4fd800a84df27e4005426b93ee002a134c96f0015099e4b6800a84cb1fec00342618ff2001a12ec7f7000d096e3fa800684b31fcc00342578fde001a12ac7ed000d094e3f58006849f1fa4003424d8f6e000a119c7b5000508be3d9800284571ec400142258f5a000a10ec7a3001508463d0800a8413199c00342078cca001a102c663000d0806330800683e7197c00341ef8cba001a0f6c65b000d078632c800683bf195c00341cd8caa001a0e4c62b000507163148002837f189c00141b98c46000a0d0c581000d067e2bf8006833b15f400341998af6001a0cbc579000d063e2bb800682df15d4003416d8ae6001a0b5c571000d05a62b7800682cf14bc00141658a5a000a0b1c52b00050586293800282bf148c00341598a42001a0a9c51f000d054628e8006828f146c00341418a32001a09fc517000d04f628a80068277144c00341398a22001a09bc4eb000504ce27480028243139c001410b89c6000a081c4dd0005040626d800281fb001c26c800481f7001c26b800481ef001c26a800481e7001c269800481e3001c268800481df001c267800481d7000c266800081cf000c265800081af000c264800081ab000c2638000819f000c2628000819b000c261800081930024260800a818f002425f800a818b002425e800a8183002425d800a8157002425c800a814f12cc00440998962002204bc4a50011025622b800881270f84004409187ba0022047c2eb00090236163800081170b1400040838572002203fc16b000901f60b2800480f3058c002407782c2001203ac15f000901c609e800080df04ec000406981320012032c0950009018e049800480c30244002405f811e001202ec08d00090166045800480af0184000405580be0002029c05d0001014602c800480970154002402580a60012011c051000900860028023000d007e0028021000d0076002801f000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xcf45d58acb1759198e1a38c410c5e2a6c6168c31014a0ba2081cc2b1862040c17440a5982a029460b466183c6197e153827489cb38f42728e3e8cbb1dac59f876e8afb2aa452a86cd0af9196e05c80b5052d196654d877b0a8e0f4232bc3b112560e4a1ecc7e507b1195653a838e8c832574400885a8223044454e44ed8552200c28584ec8c1b18345df4347868e312a245c48b1dfd18de2458efc8c5f0d1c62642d385a62faa2ecc5d917f5014601a805105f118ae55187cd128a22c2314cdeb064637b2313cd250e3a349a312ce3d11da38fa311c08712b62a72047c2f7011e0be2310c6b303b60a7c002829a8c3f35843cb8d5e8c3b34cc69a8d251a4e346457f8d108c3737ac4348dec8c2f1c1c54f4613871e2b7c1cc46118f261da22efc5a10ed116a617f8ac905f512b61dc847e878b02ec13a435391d2239455a43499106221c1a1c3c515510c5654d80e115920372177ca9f048608f2176c44902ee109216ac5650bd90b362568aa8858f194434c42c5829a0a3c0d240e9855213b2061c88d11120a62005c6110c260b1416382e7190e0b341a4834300160b5417682ef18d2315c6358c15062a03a460b8c1518b2315c5f38be9018616a454d40e997de300c0748c17182a316462b8bf717f203942ef8a9c81d330445ff8c0f184a30e40748c4e86870d0c60f835301f230d21a4c35301f20d2461c8c51001631aa309c181196118466598cc086b7060465742e786b618441a38c5105ce0d2461d461198ce0d1c6258c411886319462c8ae918ad0d1e1738c37186a0c54174c2d118350b9e168834318410b461a386110c260b9c174860d05a1184e1698bec8c2317645fe460d9776143c5de460b9ada001c6b745eb9b4e00146d443cf8bd62a7473683cf1cdd17ae73689671cdd179676784351da1122e5528efb09163be22f1cf1b05823c721a5cf2300123c921a4c343184a0d2c2ec82ed18010d0e1a485e305a60d0a2f1c5d917fd0b4e5f382d3153601ec5f44181994a329c0c08aa68bc336643f38d9a846b08d454f45db953e19443c6870e8bb32fdc0448bf88baf315c62c861b0c2a0a7a2e6cde51bf237ec6f58ded1bbe2c1c6eb43f9953e19443c683f88b970a7c15a829a8b8b250449d8ab48b7b15e4500847c8b6721ac438829e8b5f224429e85328b5b2a943e589a304ae098442a45ab8ca602243828234833b2a7c54e85590bde067438645a78d3a077c0af829e8b372a944cf8b4f1341163e54e816f033e17ba2c5c8af154507760ee8ab283bf1a640ef869c8b0b0cfc19b829a8b031e6c32586988aff00d419f82f88afb2aa45108b5f145108fe11f8a9e8af72a9c21f84228af3122c552447988f22aa22bbc17d085e069a2bac1cd03de1a6a245ca3709162aa22b9ca9d0be214ac2b8c5fd053d15be5198975145515ae213842b156515a655982a3048608ea2b3c7e511c1157e553842f02f2106a2a9c3ab075a153e2ec8a9a8a9b09140a5821a8a9700dc071454982320a6c01980e28a6f079c033453181462a72297c3f307e20a5a296caa3116a2d3c45b452b953a17c40b585ec8a530ddc17c452791622a8a291c99b15491486470840311ad147e11a823b00f21476123829a8a3727ac34c45198c2e186455a4517939227144e189c7053e18443098ab48a2b3acc4e58eb48a271ab455a4511842a2b4410c447388362a9a236ca9f08e611b411a44fb8a7a174a1fac8a307e913d636586c909d7201414c44e9895e26fa273c64d0531139647e88f7053d138e529816f11c1138666d8cf089bf34941258d2689bb294c44d87e309b7238459588da8227044c54e44d9954e0f9c21f841889af22e455144d582c606e414c44d38fca27ac1ff44d1954e0f9c267c441083113364708b2d11bd132e4dc8b531379132632689b4864b1124192441988322a9a263cee3057a3b92262ca711501100e0b7840289873acc75a89d113a60a7a24dc7e514a6126a08aca9d055e0452260c29f0f8e22e225fc95b07b9043e54e8ad9021d12f65128b49145502260448567153912ee7078e24897339e415d8e7a89673c1425944b58e222a7a115c7e1045626ea22ec45d1e1d12ce22e8f0c896327144e18ab4895f293c5248ab4895b11f457c8474894f17cc58e85f4894b29c452787991501128e4db8b6913751206529848088ab115454f44a18b0a14ca24dc41311ad123e3ec88de891b1afc316445394ba114a244c9f30831121642e8b2110b512063f288d688bb3c2415f8f0a88b719444da444b88962a7222cca9d0a1a110a22bc6d70daa0a6222aca5508a719443834413913a104a226c76d16921dca1f0ca9f112a0f8452b83e30e1a078414f444b8bda2cbc2f74443953a1e4c2c485ec883f192c14c441391360a62208c86310ca2ad2207c19f053d10363ef88528807099414f43ff90aa2d5c42943b7876e2a8a1fec3d506510fe654f86cd14aa1c1a1fac8a1053102260448569153d0f9622084430d310f8e46b825511b90f8654f8a570e0d0f7e326869887bb237c5aa88dc87b707fc54f43d994a6220c46b43d790ae2d4c42d43d59302260c14c43d390ce218414f43d18bae2a6a1e5c3e7078b126423a43bf893a298c54f43b591ce0ed21dec92d124a2ad21ddc3ab07220ee61a6834f052d0ede12c88b5076b23ac14f43b38bb62a6a1d3ca9f0932) (ReplayFast.packedGroup 6 0x26d23cfcaa31256149a39ac66d0b4a1da2386ce951d511c2674a8ea486df3a24732836e8dff390472946fd9c3238ca37dce191c591be66f88e0686830d046ed46f59b8e376a305cdc71bc117ae30585ea8de734ac69f46ef9a563512375c5cb1a291ba667f8d148dcf33fc68d436586ca33c231eccb7199906060c08cc68c3f32dc66345e18bc21bfc71745e18bc21bf470d45e186da1bec704436d86be1be46f9435f8682187c6ee43418bc20d041af836d1b2117862f08dc8868318841a086f51aad18862f286f31a8117962f186ef1a59178e2e586eb1a2d172e2e586e91a01172e1b286e719e515a657c8487153e120c2b4436586ba0d9466e435d83020d74664418186aa060465c40278552011c013456d867e21bc43c83370b9514ee35581d30c411236335897905621934319848c8943227429d82ad0d8e158425045518f3e18f2263c96b0aa112a653b8734856f29dc2b6404f856e013a228c4a908a10b46168870c860f0b4462383070bca317a1aac2d106aa178c624448b898e122a306c60d0e111e467588ec08f0f3abc760477f9d623afa3bbceaf1d7d1dae7478ea08ea73a3c74f474f9cba0dca3a6ce3b1c9d1d2e71d8e4c8e8738e4726473f9c1e389a39ece111c491cee6f38dfc8e6337a46fe472f9bd237fa393c3691ba50b6e6a582da8e43353416d471d9a4634da38dcd211a6d1c566918d388e2333e4685400b801633a2387c00b19cd1c36623835485a31c341688c1c8e1b3064619434b9e260d2a1b5cf1106950d8e7898f1686b73c4478b40a5814a334219ec0a5199d002e052800b19a50b9e19e8cba814b1c341ad836b06c602941738c848e1b0cf465f470b867a32f21a5cf1506951176783845c89173bdc24547099dea122a31bcef30c6d1c1e7788636898f3b34263460d9d96131a2eccec70c1912e676285d886e739ac1b943719cd20dc21e7ce6709720f3c73944b9897239fa37fce170dfb381437dcdef0df3376430fc5e11b890da66cb836886cf36541b343619b260d822f5cd8f06bd17861b6861f0bd636342f08d9c8bd717ac6d5461f9b6a36da16dcd5d05b50d5e6ad8356868b35641a2460b9aaa0d021b6c6f506da182c6a9861f1ac5182e3058d708deb34f4379cd290ddf344c375ccfd0dd333bc373ccd906cb33141aec18119690d5662e8306830317940c0836506ba31fc62d83548303060465445e5988a178e60c8c2e85a72eb4169437597560b4a1a5c3750696178c790434b86963ca21bac3750bca178c78f45e586963c9a263c4c71dc2179476b44c7898e3baa306c60d1dbe179476a460d898e3ba22ecc5d91dba179476945d9898e3b9a1b9c373079e39da1b9c4b91d050dc61b883cf1ce90dc625c8e8086df0dbc1e78e7086df12e473e436986d20dbc2f08da486df17ac6d943699b6a36fa1b3c36706d217846d143698bd636c21b3cdb51b790d861b083670bc236821b3c5eb1b5d0d866da8dba86bf0d7c1b085e11b3d0d862f58dac86bf36d46dc42db85b60d7c30f8d6a86bf182c6bc435786e60d5c30f8d6886af182c6bb434586e20d1430f8d66868b182c6ba434186de0d0430f8d648683182c6b9433d867a0da40528c8306c10cf60c08cac860f0c1c1b3835f06ae3202183c18119550b4e1a285d905a60d04183833d0c191b964bd8aa48dc33b644f68eda8d8b25fc31986c50c59177e73183ad1cc1144e47488e50a260ed224ec49d0acd147e28f8a9e8a6f0ab4043853682870ac40c18157028514e600088090fc21ee2299c2ad0a7214ca033c2ad00da019a2eac7930bbd0276156809d010e019a2d7ca750bbd146e022850f0a3515be15685ae8a330ab429b45178ade2aa2262c9c3138a146428b40098012131227dca9b0b1a13ea252c2ad094111d600484a487b7294c5548a5f14ba0f6c23a4301800a0c021d1c2b107450f2e1e58aa885d7168c36082ea89572a6c2ea8b2507650b061d482c1085612aa36fc1a715d606a236ec79d001227c44b48a8088f711ec554410f821e044a04dc2b501351b6e23d8aa88db311d4554447d88fa2aa2369c70f153d1b463868a9e8d7b1c2454f46bb800e1ea235cc0010f710af615e89fe8d6b267455242bf857e29aa357c0050ff91a9616084aa81bb037454d45d38ba62a6a2e8c5d115351a8e2ea8a9a8b070ad42c14693916e2a8a348c8b315450cbe044832e85930004164468d916a2a8a292c0030a491a1e15d89728d0b0ac40a14669857219a2340c2ad00cd03860708a9a81b3036454d40db81b62a6a06fc0df153519f6154802680b7000c02d442188422a9a20dc41b154d107620e8aa68c5b0ac4316423984722a7a11dc23b153d08de11b8a9e8587001c161423d847a2a7a33dc423154d19e64cf8aa48cef2684552467393462a92338c2c114f9199e5128aa88ccb0024540466394422aa2317c999154917de5158aa88beb289c55445f394462aa2086c10d153911de23b8aa88be317cc54e45ef855a14ca2f6c5f7153912de2f68a9c86b317d454e43478bde2a72174c5f11539040e00484b6814b0d640528c6118c6316462b80f90206029463080f918ae316463186031886311c61882e9182a165c60b41039536047c6208c4718620ba460a80b1182d029631783471886310408183471882198c31780a505d230cc60c83450bb20b4c1a083070c1a))) (q (ReplayFast.packedGroup 6 0x15c250dc1a500fa069a509ca9d05d22ca41ac4a0f8a1a0ba2503c11b023a2aca501c02f13ff05ec0d2498581f20d544b58c4092830ae414f48a595462504348474f8b2a29d432e46e1954a1b847568791133e2292385c5890ee517ae37088a48bbf177c3a7436f930a177c1b744b98dc212e21e7c5df079d0dd61ba870a8bcb22f42f54361917a0d82169c37505a617946a24367917a0d9a393c8bd0e4d0b9e1ba82e6814b0dd4052435f86ea22f4169835e86830b4c1ba88bd06811bae1ba82d30dd5178e1ba82d30bc5178616988bd06ea17821b6c2d306ea22f41b68e0683030b4c1ba81808c430dd4169862093fb0b4c1ba85e51a7d0d961ba82d306c90d761ba82d306b90d561ba82d306a903e61ba82d301f1172e1ba82d30b96346a388c00b0e211836370860c89171b8424545d98dc217623b5c9850ed51d4e4c2875286e3177c1b843738bbe397c1b949fb930a3a2a4fcc9851d19127e2c6859105310f3624f843d079a0acc081418b82b61a120c4c18903160a5a4fbc4df1a6527d654e80f30a0215ca4f9c29f0fa61f6c4dd41218d921b2c3c68651045e0a644078121058d27c64f6841881bf037c56380dc93b71f8447949d58d222d2c3464929946624a24e9ca9d014604424e8cdeb0ada37b24e7caa70892061c20c4945925e25124e6c50d13d6214a4e5cd2504c6349a4d8caa90d9a295c33149ad8aba236a4d2ca9f14aa194436949a398b2180c62b49a18fa625d42654521853e1f54290499f8a2a3aea4cec42f02fa266e20d8b0f083926664ca82f8932f0a3c06c4995863a0c7c559499390160cae4ab8922859f0cac1678526932301ec293498f9536036c56880de931b01cc123821a93131db43b8859d08ad1af635e8b410c2d1c3e26587e50962279c4da433d8ffe200c14c400b86ea1c3c00581cf1985002e19e800a930b3a143728e8686eb31ec0a68c7c85a70dd401d82d292f724c454d49739e320d2a3e3c7c7154525c60be843f084925be01580d892db286c50789b480830104014867c8b3f167c28380e892d7316408f8c5684af095c4de4967808e25324a9ca5714c611f24a6c02b0cf917c62f8813b096d252e2ff860115692526551832b128b151c2934941964a135a49fca9d053e140c2b9493b953a17ec2ac85f0807f00a401f867c926f1f944e0493192922a8a496c02f0cf9181e54e85650895095e12b89b48c0b181c3028ab491ab0c1c46a492992ea199a493ca531209249624c847e924315e4033806d0442085a45bc8d7116e23840b7829e9237295c1a3c56511ad0c1e0c78169068d0b4669287251a4d03e616880f9060d24566e58dde920f3acc4ea8eb4804b037401280d8839f33540e78cd68343068454f4905876a136c1ee87dd0ab60a7a481c647137a081c350490191d6156c46e48ff86b60daa09ec2c70ca204f247eccd50d66335a47dccfb1a0523e654f86450d42081425a48f7953e191436988f5840a1a82394c16d053d1b4669287291a4d078636881e10c2d066626b81990a4d23ce3df86b890af215c5a8885891e333543558cd68343157446e81a10da123be470816f11ad04f609e86a091db143454e48d58b1e1a32467c635139218ba09acc5918ae04c409a829a918b18b414c48c39c6a392245fc0f301de04fc2d348bd9b1220bc6c548b9887e19ea024c0490f650b9617282c8916f1f64470825d10b922d645788b3876a2372458c3d3053e1f6442e48af965a157443548ad9d3622ae7558eba91530f2430948a58c1a176422e870706b612cc1b548a3827e05641a347198e320a7a450cd031a3122663db8aa691231434269487782de157424e8a9e881f2a742b288dd07c6103c2f848738a8a22ea438c7d9053d21a654e896110d121ae1da829f0fb22382434ca9d0aca143425b42018a46080433944f189e203a2432ca9f0c8a1c5c3694209841207b436948618bda2cac17444c195460edc1da854509811f1e1da829f0f8e1a4a42dca9d0bf6156c2f8485195461f345238526909b140434e815305d1211e551829f076a15143494841953e19442b28a5d0c2d20fe55185450fd920f60ac81510d4520d643b887315691f2655287d30f9120ce05480ad052d20c64f6841c905f0cac551482d925224e425847c593da112442945398f8a14e2415c42f006e0bda414c23915da08ea413c299101e03a20e3c1c70ad9209609a80da904327b420e44cf82ee133a40dc9ed087e214a391c6e50ff91c7e1e987230e3d2066337817d0ed120565198aa90af207a423c481189e603a2407c66d0cd60a623fec66f08351fee0bc82968ff31e2c3cc84b08fef14ac17481590fa51fd615282748fe7214c42b82530b4d05c60a481710d091fc6551853f148e1fb23f7caa5148e1f3435a47ed95461f343cf47eb853e0f4c3ed885c8f932a9433986770f9218d414f47e992ee25e414c47d78f821ae23dcc9770f711f4e4e389c9053d1f463e085388f9f0b3c54d47bb815a1eb23dcc7c30a711ede20d8af30cf51ed602e829a8f6700ac05681750cf91ec63c78a9e87df07fc0fe829687db0fbc1f682968397071c0e5829a8f5f0a3c0a481a48f5b00b40c3867c8f5716642f747a9928a2a8a3d3c97d12fe0a6238fc4110e3e0f4a3d2c97d0f471f7c35c47a192622a8a126c931125624bc54d842f006e0be2117c22f049a) (q (ReplayFast.packedGroup 6 0xa5a5c3c30905f50c2e287830b10a52e16355869a97072a8c2a38b82868b22f41a245e5917a17921abc8bd06ad1c8645e872085b722f416d435f917a0d7a1a0c8bd06810db645e836c97072a8c51c8526970328bc4a54b7f83da1a6a5becea3079e3aac37087911d2e17ac74985151d752dee05c80450cf91fce4ae87f289eb201c27a47f584fa1fd2456caa91472220c333473d9b9637942e6872f1c1a1cf471087431c6a177c7248777159622b42f54b79955229d444a866291f734cc30e862711f5294655486cd14e229442fa4b77877e12644db4b758c8e1a9c3504b738862166a5b8caa7085e05f420d48f9953e23e459688f69587202c5614b6f953e1e3454c82990c9612d25b6c7d911ce13325b5c50d0f26077a5b2cdeb10f237b25b1c4df1a5d2d86553842f0ff92d7e475816911bd21a6434879b15391a9624386a496af202c285885296a726d45b289b6969f141443c88549697005c00883b8968f23ac0b488dc968322f475186e71a5e350c1a28dcb1bbe37d47058e1d1c62391403483cf1d561e4437486f30bca1bd437c86fb06de3a647538b408e271e6c328871296833af42ec848b08ba23fc259863709722cf675b8eb90a2a3a4c3844b3b9466289245ccaa711722bc426c4b39920221aa41cc8390b4d29f653e8aa2966f01cc0714b33876a2bcc2ae83dc8ba3151c2e84b2f8ac212da53eca7d076d2bf655188e715f92ca653a8a5a964b09241218ab29647155c2994155953e09140aa8a3c96432a6c08b8aaa917b35441498d4e814b22f40528af5199502960528ce295eb335466b8af519852c762c88810963318bc5b28522962f272455187d30a860eda58ac27d017605f43304b1382a60a7a304c6090c1e0a7a1f5c9ed0831062e0f283eb03152c364f6843f13791ec63cb827503c61ec2585c5650be10e861cd83af07422aca4f2c78d0cde1da2170c2e1059121d64f2887510a92c2640384f091730f9c45c4b0782fe259a33bcaa50d6a2d3433b48d98b32167414c409b8a7a17ba031c8d716b6236202fc96312ae0e6202cc05f00c6016404d4b05996618f466f8ce1039e330c30f4b038d1a0eb24ccc50d13311fd60f187f4960318947224aff81d200ea57ec7cb11492bce1da829f0fba23824fcc3a9156526663cd82c687d30fa41f58ac08e3b2a744b086068e2b1c7438a8d251a4e34746888aff1a1d1fe629786d88d4724ac4458922831f1a8c0c785d28fef07c413a47b78af228cc545457b954e1edc2bd867b13da1fca3b5c56b1331071e0a68635038e06a23a9ca9d0ff21fda1b9c3730ed50d861b98752868b0d141b048bd814a33923b5c9f90ed50f3e4fc8e9c86d30f3c7208e5686cf0d9c45e83691ba92bbe1b38dd093f70d9c6e743cf879e27ea1b8ce5b06e12b0605e8ac0957b03c455e418584fe02bc0c287f495a7250c569470b8f261c2a4fac0f113e9259e04f896693b71ffc4ed499d933a2a9a576c5890f1617fc174453992ee14e2267c4cf154d1e9644d87a48f571b0429f87aa8fa325dc3e8442393da108a1c0c38115492ab60228aac928321bc2c28879128127564ea8aa28f7322243dc4ae98af2281423c432d80f60cb216bc82f05ad18f61ba863c95cf2a7404281108d7b1af454f45f794a617da572ca390be92b8652b85f495bb02545594adb85920a5a56bcaa90a5e11da569c54715a52b5629782c895a71f3452388ba92532aa44418a5312512b4653a8922959f0aa414c4acb9cb20dc2564c50d0d312af655e8aa485030a0413b8ab2958b1e343f94ac38a161fca560c0bf052d2afe05780e2957b1f4c31a86b49373271c3ee89b89577095c14f4995932a0bfa252c53d09492ae613f8216956f0f241cd4ab1817a1a022cbc27d042d02ce05980b7052d02c605885971535177e2ef8752955f370c6e54aad813e05d44a6405d86ba0d9427081cf1985016602c805d042d2aae54d807306292a86404880b153120a6722806993f639541e7406590522a7a031c06300d2085a02fc05f00ca085a54cc6cb0d920a624cfc01f003a316462b813502462a6c4d18a9c92e72a947488e971d5a1e44306845d12e612cc383899f0bb119c652086708dff37ac5838dec86df1bfc1b744eb900e13aa54bca9d12ba12da54ac92f124506b60d68acd03552a4e3b48b310ee1185608f86151535037e06f8a9a80c3084c030821895232a7c6878627151f34646974985953630b44c24a8d8bb222b64fc88ac8047008c06d4945928a2a8a28ec2450a392a2e554849903d211ea229c453153d2a2644988970531187669a861d1a1e3462543c975150b1f4c4de44a7894e2a7228bca530a2d2a0e16886d1053d076614181a683ab07540ec8ab280a3023c028829a950327e474d4a7f82f2293a3bec77d13b219c253ec543053d29ee2d285a3053129e603d879e94ef022446b4a6b92ae235a534c6cd14ae28b2533c53d0f860a62532c78f0c2d298e4df8b3b13711f3e3bd85470ba501ee03d87ce949f10bc5274a618d8628e45164a5b8d9a29545164a4f806e0692525c7e30d7129264ab84d2947b2a7c11e8ad9047128de0a4828f042528ae40287d6945327ac194456792ae159a019c0330535289e40286b88e6b1e3439a4a2592ea294c5164a239bae37d46fb861b1b861bd2510ca550cc5076e66a8cd703a6076c14d45718bf6) (ReplayFast.packedGroup 6 0x16a2199c333164931ae0fa81f7052d2bde4fd83450e790886110821a846f2bdc11b4c6989723aec2ec88fe95d72fbc6214215842a2bac10b4c6789c23412614c9f905f92b263c98ac88c6f138437445ed952234bc27089cb03b515662ac85ec896718dc2594be397c608e260ecdf5181638725f3ca3318392c263e989ba959b097c0028a829577335466b81db056a1aaa548cd051a1e2a4468c8be68713350c1a2406b80d61a02190c03506420bea095c12b15650a4614886a485ff0e2417b42fd85fe2b3417e46218c421792455c903157517ae3bb8a81115617aa3d6c27d03e230a2022c045013e1eb2330caad07710f06016867c852b0a541e086a48143028413f8660948b13f45844a3f948a28fc55a4c6585321eae2b087aa96871e4c3088b430ed9318e2498c6189061b6a62fc6f50df11efe3df8a4a98bb14ac14f44bf81de0ed42ad84be98b723ac4ea4c5587560bda087c119021d314e1c98b028ccb1e5433245e18bc218941b74c51810a0a6a627c503107a215259cc961167131364b1895b0c25312e4b18c2498931f6c437885489b71f7426d4c4797462e42622c7cd0b1526b647589ac985f1b2c617405f9262258c4b0805f184a2a7405c83b8987f15e436d4c3d8a0a0f9261dc14107a130e60438ada986f151c523848d0a4e1f0c24f4c35926224bc1c84c33925e174a618c6ab0d3530be2b1809a98530aac1e24c27876a150c2964bf58b1216545fa48b590fe22d2612c931125e0e4a3d1c7c30f4530162a38c04836f06dc36f4c238bbe1dda2a9c2ff05f6154a47fc48b0c6e23fa610c1f50a9d2cee4418b3a8e5323dc2ed82570e52185a60fccb300b925964b28664829f03c407b8684828b053c0a24c1d8f9a149a5e1caa50f962f0a35cc7c30fc21ae260dcbf318332bf453e4c1780f62c7e3e185268d571aac359829e831705240c5493b953a1e4c1af45ed81f603dc2b885ed163e24ea12fcd2504be349a60ac57113ea1404609cb2b0bd91a163e989bf09961f6c324829e8a9f052434241479822153c09c81470d39304609d81530d39303e32484ca97d712ac01d826317d60f425e7cbcf0731154e01d8552807b00a401e4c0d84aa26ea5edc859163e2172408c50910210b96172829697af1f0c4a24bbf90de0a7a5d7c7e5175d23fe22e84b311fd2ebe4b08b7d8aca2cf652e806295bb3a8c7538b3c8e0f1c1c2594091812227e417f4091812a0242049c2f705f6024c56e409193f22acc048839896372f5c5df473d96362f6c39e4b4197b62df24b9cbdb16362d0202ecbd7175e017245ecbdb12e51b865ed86e08bd72f6c2f546f996361be2169cbaf17ae0b4a39fcb1b0e7d12ee58d84ba86832ebc5eb83408dd72ebc5eb86ea8bc72ebc5eb85e28bc32c6c5eb8baf117a17820c0cbaf030118865d78bd70c4127f65d78bd713f90d965d78bd706c90d765d7835c81f32ebc07c44e197ae13822e5cbd7175e172a388cbd70e21002e5eb800b19f2343222ecbdb08b912ce5ed84b298172c6c7054c0997ae33da603cbd719e913e658d8e0c89e713cc276426189f2098417f44f9928613e42e94c0592862142601c5470ef62fb40a085d297db1dec32c8bed095530064b0850910a52ffe282884510922ff61da84cc97f71f944df403d807a19f25fccaa908fa2bec23b4bf794be018a5faca9d07920e3a571c39115c60e62130c93104c12fce32389c916a92fc65f483b8932b27e44ca47198e2e1c62013c02f004d2fbe2a3877b0b1215c41d9865917db00ec5f5c93105ed2fa601780b9004d24fe0178b7a86db196c1c7435f953a16244b0885b127d07261d5882a83732f5c58d8baf06be1be45ee836c835b137c687407f829606b403f821882c72a8c55287cd03720a6406181630fd906e60dc81c90a452f9e6988cfb0dd12f965198aa28ddf1bbc1a24be38ca61a625f0c07f04351fce29587f297bf1f345cf4145828a1a125eec6ff1bad2f6e7808a5f1e052c6e5518e01110e380a131c3d116360eca12fc26304be0a6a5eccaa310fe24bc3464bd799d607ac67649f7954e10bc44c46cf953e344468e89f683d71b3c0f58a9e97ab1b943fe4bd3815e0eac1c84bd1806a0be25d3caa30c260e6454d83ad174d2f3e18282fe979b196c54e4bcb806a14a25e4ca811d552f1e404880b05312f1601d82f6877b0ef426b4bc3954a271c33947fb82fe1fea5e0c6f30bc9098601d85d284a7094c1308a62977f2ebc0ed899f00b9094669282511a4d2ef667d84df1a062a3a5ddc2a702fa0a0c050827484cb09541328a6297730a3c4c641a5834a053435a4bb78792028c1c94bb5886210725d9c29915121ae25d8c351071d26165d78a9d1882268c1ae4355975e0d544c24baf982a02c460b425b9a0a34645b1424f849e096c5314bad8a1a258442f4bab93f6378a5d4caa312862e9e2a3858a944f224c5134ba58fba298c07d80f30fa62a925d1c6bf0d820a625aecaa30b162d743484ba1973a2a9a1aac35501f2268c6214b9f954624ac26b4b9d82fa2e6e217841c973301ec3484a6795462294533852c96ab26ec5aa89bc972f05342914b958306061c1dc4b9382fe05e41dc4841953e1e6c42049f9873e27e24ffc02b13fd164e285859310212e463bd865c971f1b0c32e45859bd616146f64b8d868a34bc6a14b8b9bd625046f64b89805e)))) (q (q (ReplayFast.packedGroup 6 0x12642b48bfd1479090635486a081db0a8c22089ed07ca1a7432986ab04820b0c07280ed071d0cfe325833f10921a62370ccfb1dde0b3471484991d22189454f8e130dc1012e54f81e9093210bc587841b02fe157c3fe899d087a10dc5498433172612b43cb8483009627e41cf82ef0ad22ff62038c38838b2ff42178c550f1a20244058a9916b2165463e8c2f0ee629cc537829919a61de40e286990a0a21142668c7507692ff63c6880910162a645ac842f067e2f1c6178c54867f192c34c862d0a0a2ff201ac035067e0bea596cc11053d2b3e56783b890cb12d4596886489e730bc24f84f3053131d6354835295631a9c3548ab4844308845584b11880a0fec36c42d1962211da093cbc105a2272c63a8c5918ae175c093800504bd337e3bd870a991b03e430f4bfd8c6221145fe4c879bf2301a56dc3b915b531e671486fa87db07dc1f681f703ea0a5c1dc8cde90df0ee41a146e19a1e340c3708d190bd91b866eb8dc3190227ec6f1872f09761d0c2ef83891b9617346ef8c071c6a39245658a810dc23a5c0348e451c6238746398c0b1bd637b45b286f510de0cdc5418c8c8bdb321c2f68d2f09c2001463c4ce3948e3062330c0a30cc20e42670c0370756036266fc2c908020b32630c483140d30a61dc839a932b124463047ad84920ccc61446198b66186238ec24904862652384ca9d0a1a1e6c38e436382e61eb21a5ce991d4e3af42ec848b06c60d2c25984b91d723a443844cd1891a334266ec9751651336e52e87e516a5336667d8d030dce321a669c78d10122f1c407864b0d4133463dc8a7a96432a6c4b58cb3185a017467d86e905ce332c1aa861f180a34143738c8707120a3c6e68b2118e9333e71b8e48973f29ec23e41d799aa075c66b4b278b4611f2343ccfb0bc62f040d689fc8c331864343437d92562e7c1bdcb270d250ce647588de86672c9419c833282b7007c042851e80972a7c17e82f7009602540178333147a0df4203815b06f62b6a64aca3d0472022422c4c7f81ee03bc53e4c2f8b1a30ba63accb3178227f43688c6398ea3352408ccd50d56335a39fc3c90e430ee41c746698c6a19a22acc5591539161e401858710210d9e390836685b70b6c1b347278e421c9a22ec2db0e4d0d8e22e836286b711741ad44f989f21cfa604c4f91c45301e27c8e20814b029460443579a920d5a602cce1180d096e12d8a9e97d72fac54d4bf581622fd25f3c6e508e51fe63fc8aa88a970a4c2a54bbb97ce2a8a35cc9770d711e8e44087a2973b318c5544b7583f62eea2c9c8070b252bb65ce8aa6957b03dc55e418583c606123c1c2930f0510ce2198c7e9523301455146f395da2a72026c50f00990cc60a6833082f73254548402782f6009a2f2c6f30bc92bee54e89610a1a2eb45b5852b07a52bde6008c6488fb24ac195430d953e1b2c2b1878d08a5096e68886cf04b6351c6a1835715ed0b7e3c48b74821f2a741e480a3155207fc0fe8afb07720a5c23e8657059215e4260830d05be0ae40874ccd8a020ba2532c64f14c913c627e84f099930c1430942e380da0272021c043024e0b8a532ca9f0aca29924efc9c90c862d52131ca9b098a1f4c2a182628aa315444ef494789fe215a040c78f0be101ae05a808100d519c64a3867096833bbc5a047f582e61fd24fec9fd0bc924fe1d58bb682eb05d449f426184c22a6a663c7810ef212c2332ca590cc933161d6814099832c9410a4bbf977e2b1a130c26105f532fe54d830904c22e1a65ecd2f0ddd325664a825a99770eb417b802f077230d265cc15109552d0671b8b40996f1ce441e4333866614725a0ce4915960dcc5a08cab80d239147148e3082832a6c3e78659028232aa563c3b50fa62b1c14f4cb588ae2cea658cbf318360ed4657c49d102932b65f985969957291c60d4bef95362fcc1a28bee982b2a740798c148b2f0ed42968c1900f6150c2bc8597053e001428e4345948e2bf2169c2d306890f160fd82a70789253e4ac894f0f021de42588aa48f9f1f3c54d4ca98fa626fa609ca9d0ae2304c2b94ca78a0a217a652c7431c6a177c7248acb19473a8c5528e910a2a17aa3cec79d12c92b4e5f983b515a532864758692993f13843734c9d8fca255c5ab44bf81ee12fa379c6eb09be1bca289c5130739326e283869899333adc47fc5d9097223fa563c7dd0f961aba35eca9f14ba15943cd86510d7906a60d58ac703512c165828c06981737dc6054c97927a196264acc951a5d1a6e20382348aab0eb45c1413598b2049c62b40b798b2315c2aa8134804f02dc013412b83b631da094cc57025204aa04dc09b0531054e0a9813b0d3532563138d1098ef31dc2f24c9398562a6c6598a9d1882268c02e47db938e1f6c4df4b6396c62a7a648c3cf1d55323e4378337191b179455d8c778c6e1bca58dcc2b196631dc27080051635322e47889d0991337ac6f68b65177d30ee3f089cc9427140c5094a239876174a37fcc0b0dfe288a643ca9109be34ba642c1c31985320e503898e85432a7c15082ee98ab315454d4c819a8e0d5a3b7c6b70ef61dba63fc3a9052131f63c68a991525315601b8c5498f7337c6034c7991fa2a0a63bcc2b153632cc270805d11e2175a63ac53b19ad31ce6fa8c0a83b300dc0ec455585721822299c5550a6531c618c87d298df140c42a4c6d8612) (q (ReplayFast.packedGroup 6 0x1adc3c687728097012c7778cb305ce2a9c4fb8cc3199610bc5b88d3b006a3b0c6e189ed014a002c26f8e131c5218940498ea3038a1454688871b08ba04ac5538b71085e00d4405880919a2315448e8c46825739440e48c5518560d141aa861f1d223014684825b09c22c6c4788aea81272a9c2af842f083605fc02581e907720d0a025caa7153e10bc20d817f13da07145c983ed162100d6553842f13da012c24586e507e20fcc01a847108d611bc04984490876111c0958a5306521f945ac87db0ca626fc0f68c550866057c3f28a530e0a12e432d815307b1057e15087ad147a057a095c12b153d08be56087f482bf08f43cb835e82a7258c1c7412b8ca20ca2049caa70096122c37283f3006a11ac237815313da04ac2388a3307e210bc5298bf30fb60ca43f28b590ca63154219893b15c6196c51e83ad071e3064121824912c60f24053850501260f6442a802f0b56057c29787970d3a0ab429b8c17101d054e4f68a550ca21f945a9412b946610bc54f83f90d9a295452d878d0ca2176c4de822f02da1f4c0e48c55027a054c40787610e8214f45f540b39b8631cc6058deb1bda323c37a4035954e122c20b842f13da3b0c0258553153e344419080b3039e370c65982e7014a33ec6838d1d09be34cc37283f107e63bbc01a8d3b190227ec00587150e4e375c6f1872f0fca189428a8bf3025618f463d8bbd0712372c2e68ddf09f20f147288336878b2a7c7148dc319660b9c0528cfb1a0e344468e84df1a6632044fd800b0e2a1c9c6f18eef0ade384a059cdc319660b9c0528cfb1a0e347426f8d330dca0fc41f98eef006a34ec64089fb00161c543938dd71bc61cbc3f28625085e330c5f98ccb0256187c60280b3177a39441c48dcb0b9a377c27c8337921224443728bf30c4a384c603874b1c261f943128e911c5238d4724836119460dc47228e311c3a31cc5b28c89076a2d7c296412b81f204ac4b08c42825703e41aa8c431856143401b85a9051e04ac42a40b389be3bbc7488cfb180a2ef41c48dcb0b9a377c27c8e290e86177c6518acb1c9238d40598c088257286c2b640b398e6302c6f58ded19121bd419b82b5025500d601a8ac10fe900d60f4827d0166310407c8a9d12c2375c6e18cb305ce02940058cfb1a0e1c5468e84df1a661c9c3f286250a2a10bc6618bf31996143442a861f180a2ef41ab89fb1bc6384c01a8e2903a60f1472841d38e5e3a44751873d09761bbc3a186e90bbe13846518cd519ae2b2c0e98e4913a2321c71a43219b8632cc17380a5001633ec68387150aa6344468e8a9f09be34cc39381e90c4a3bbc553848b1d22105c1f983f10dca012c28a8ea31d8610bc4f68439089211141908c6d06122e1c6618a9b18560bf40178e1317e6332c1aa83ad0a5e187c6028bbd06ae27ec2cb8d3b0712211415683ad17e6212c4278a9f03d21f947288433070e20245e3871d1962203c32683df01e62d4c3cb893b077e1a6a422ce290e791a6e043823a8b2f09f42cb80f3127602ce059865e8aa7012c4f6865119b512e654e89610aca1e3c47183b5114631ba1e2c27d03d22fcc62a891f12122b041e28cad04ea1e5c60a44b38f1a0b1c3288a55108a2d4a245c04b0aa625d45198cb305ce2a9c4fb8cc3199602940058cfb1a0e1c546e18b711a761174217841b0a2a3a8c76189ed0c4a294c5f9869b153e344426f8d1d1a6632044fd87db1d222d6472881c918aa2e4c615893b06aa2b8c30f83ad1c26301460c8bbd16ca23f41c4873109c2372c25d86e90b9a2f04603860b0e9631cc2ef8e1d0eee38dc7248acb15023aac75d85d909160d6c1b584b309723adc7538e9700d239147148e3096b329d4405880919691a6e4f6865119b5154e7778cb305ce2a9c4fb8cc3199602940058cfb1a0e1c546e18b711a761174217841b0096145476189ed0c4a071454f8d1109be34747148d331c2632044fd81911bae378c34d87e5085e2d645c9891f059a0efc24e8b5300c623ac326864710d62f1c2828b4f02c221540ac85528d3739442b7c72f09761d0c7518e910e7a177c1c48ca3177a2b2c63d8e4919aa335c4788e3503a6301c4e88df8848314f429341919b86137c65982e7014a33ec6838d1d1a6632044fd8eef1996002c38a845d085e18a46368b870e6230ac0c884bb06aa33543a1861f18f613845de86e907122f046e5860b0b9a31cc6038e1d1c6a38c47248e4506e20dcc65141c58ca2336a025ccb305ce02940058cfb1a0e1c545538ec3085e370c5878441087e267420d8cc31a76332c22e8241154e2024405842f161e106c0bf84410abe1ff44ce89ed038a2a7c24c81e917fa29d451984570baa2a7461c85951526012c5c98797145a1e9c156856f052e022434d82c8987310bc62a4bfd954e26744f68b0f088210bc3fe855f083605fc0e28a9f03d20ee41a142419ca207245c98c2b06aa187c6028d031a3e18743708a33085e2c3c20d8b930866157c62a817f08821ff421e843713da2ff4519842f161e31544ce87fd0f1a1b345498a7114da28544f68441085e2c3c62a870915fa106c5c98ae3075a31fc21b8433087a0e7c61c849903d2249459284830122001c144833f01da142c2828a6714fa0d4c3228240987323e409e8a7c97fb2a7c0f4892509062bf404880c9048621263558a9d16d624ea355ca9f03d2) (ReplayFast.packedGroup 6 0x7a458784991002165423e8a750db22e4c20d842e86b727b454f81ed006a2a6c5538345887e200454f878d0b2a24ac4f6895708fa29cc53783450fbe206c266885d0a0a23a4475871f08220ed43538645064e1d6425a88cb0da50d1654f8c2f087e1e344f6880f09e6192c36483e511f2141461388b0867f1f4c3f489bc866f1e3409e8b608617150c65042fd9466337216fc651027a1a84558829e84c72a6c6638262824f343c54f8cfb198632cc61583550c3e049c54d425b8a8623ac45d425992ee1efa0c5c1790315074e1da88c9119606420e2c631181a0a7a093cb1b0dd2049a0cac4bb180e32920c9c2990fd218cc2914035954e072401a412b8fca255c246812a8193203c06482988323191c5a941538a0a21e442b412b96ae0a62064c50b0f1a0b1a02fc5a50b4629ec3f480538f86292a01acaa700a600d458783f307e21b9421789ed00bd024635b87190ded00d655380350256014c0488a9b0ef6151c5238c2b06aa3b0c21789ed19662dc420d855f13ee1ff469d817f1726330c30f80c90ffa2a6c0a9819109321ff454d8547148e2b8c1d685270f8607141664191953a16243c9850d12c2216c2bd41538ef6151c52389ed153e1adc384878d012623e45718153075a192c61e8c18819312340a98093148e2a6c2a3848d02a61ae428a8ea31b8632cc17380a5001630ac1aa863d180a342438a845d1ca218943f28af7153a310c5718b1b1c2633144ba8eef1d2238a412d4091885e27b421f80910dca0fc41f9841702be2fbc54e4091885e112454d877b0a8e291c4f68b710836157c3fe8b9317ea2f3c5f68261075a2c0c0cf8303060a149c12c8c03053e0b241c787c3067e2f32029caa7153604ac02986e507e22c3c1f984171b863b0c61580350122032426f81e919660b9c052800b19f6341c38a843306aa18f44f681ed1a22347469987270322187c4c28cc3190a05d421d8447038214bc16f8087047d06460f68d111b8630140c88bbd032506460f68d110dca2fcc3f2851507e60fc43128e51085e370c7098195146611bc57e893b0cb632ec1c78c1b12c606420cacdd71bc630145de84df19f63bbc71481d283270d5c4fd41918a0a214a064c42f13da2e1c184815f005e0bf454e83b9075a16244b0879313ea32c2048c9ed03da2a7a029c62519660b9c052800b19f6341c38a812b08662a9c61583550c7a2a6c01a8ec3085e370c4f68b710836157c4fb8d3b1726330c22e861f180a340c68f861d190227ec02989f7085e106c5c9817f16e234ec3fe855f0866394476189ed087e10dc21e86e1146606440f482df124a120c57e809101920a240768848832328cc54f878d0e121b3457188f9075a3064282819080a707b454f8d1103d2137c5de83210712372c6f285cd0e5e13e40298dd71bbe02cc604874b1bae07b468886251ca2384c57e8e1d1c6e2d04724897515962fcc1b9893b15c60eb463f881119121384714897280a705fc2178439088a2e1c189830f0e3a06540c9838f0592086c029829681db28cc57e8499185e1e3438486cd15c62a4c1d68a1518fe1e8c07685050a16306414c864505f718c43164191917e215a095caa70256105c01a842f13da255c3f28191005e0bec17f830b0cf906460958aa70a5e0ab401a8a9b125e0fcc1dc8957161e1f9437289ed066e2a6c497859512ae248c3f286b913da11240c88cb1101e141442f8cb7117d0cde429885d027e09ec6588a9e85bf090c3d6427b94ba053c599419193da11245f98a9b125e165454f8a5d0f1a19445868b530fc6203c09e82c70e522ccc4558a99129e150c08085d282572a6c4978595006a2a9c21789ed0836157c4fb87fd02fe0cdc0958a470a8e1dec5f687cf18061234130803b05ee2c0c4a28259033e1f0c14f82df0c8e0ee465f834505921f9c5a9827b12ae2964491885d14de20d2095c337154e10bc20d817f0abe2a6c01a89ed0772064416487e7061e04ac0f481ed153d04ae49783b9064216544ab892310a629d428282cd18322c5c1df812a868b0a5c1568c9d05310cfe3bd87930e16077c2838ba2832316544978aa70abe10bc20d817f13ee330c5b88d3b052e0ab401a86b9154e05fc1dc8ec313da18940f689570fca0f6c54f8d1112462d4c53a864d0532384c714819116ad0cde01a8a9b0b2a24bc553855f085e106c0bf83b9066e2a9c217841b006a2a6c2af817f052e07dc5c9892f0b2a2c4453a895712450cde1648401059a255c56843218af228cc23b42a1817a02fc2978b70847b294c5fd404b86b60daa01acaa7039200d40258b0f07e60fc4372842f13da017e3f28a9b17e6017c54d877b0a8e32fc18980b1184a30da02fc23d126232ec02f82fd0cb62d3c5df80fb127508f654d8c37198a2f143e741ed8ca2336a0afc65b17d21cfa0a0c50f1299012e5538b71006a012c361842f0ffa106c0bf855f13da05045538b71006a012c0af81c9153505060e48b9315361dec3858a9d15c615541d687c303da07144ba8c37028107b65b881c915361dec361842f0ffa27dc4f68a9f0f1a024c549849f142a0cfa0e2ca9b0d861dec3858a9d15c60ea41cf8437087a12640e2877b0a8e1b0c52380b1093e0e3c31986c512c60e0c329864b03d232520e2c09303d22c9435584ac82bf1b0c3bd874e82a702c424f8c35163d04ae32389b68127))) (q (ReplayFast.packedGroup 6 0x25844e642e585ca0c4c3098b93083610ba172c2e51726106c21742e58c26258c269850d153a2b8c1d5427b8fca294c4ba8a6317e609ec3e942598a1a14aa103c7930cd6203c46c8b2e838b142c28281c5053106c62858b1c82831fec20d412b8c5e081c5bf410f93da2a7c0f68aa70362027401a8141021e2e4c20d842e821f10fc4f68a9f14ae1b343c687cd0c26258c0d0830d021e04ac25c4141954e00d40d8835b069a2e4c54f878d13da0b94205830d04b20324610880f07be20cc0a083b886b7101416643378a8a316a183c58f060e2752172c9ed061a043a13dc3d30959098e0788c14836300d454d8a9f13da30bc08786510d721f9452e8337019226b43e98979126d04ae54f878d0d9a1e9440788f8821f2a7c3c687ff067a203c364864b0d3223e45ff409d806a2a9c04e810f04c604ac1f883f310661054372844108921f44400817713da07a40db852f0b2e0ee41568067153a188c25f87e5036230044ef829882571b94224844113da04ac54f4263813a27da0dbc02b036e25320d8c3d30fd6140c1eb41ab9c8a0dc20c6c149036206aa087ca9b154e02742208035089227b4087859503d227dc37283f30319065e4eb89c30ce5063654d880112561f344ab87e508fa21745398a6f10c6219c13189bb137e0efc526830b08220f4c3bc89df039a19dc2cd8ae910460ee427d82a9176504ae40089570fca09ec433885c821f2a7c553809d088227b401a84491536200449587cd12ae1f941858cdb10ba19241e9409d806a27b41b5818d02562a9c0c6836b06b6065c01a892b10a201ec24687f109d6291c41f89ed04b2017c40782990552291426087d317e6191c37289750a4605e45c983a1153a043c36c809d05ca2dda095c7d1148e24ac3e6812b12ae14fc17584d3117614140e9456f953a1e4c4ae87f287db028c55b43a18f26326a161c6470769090e4b186a283372bbc6f1418d954e0d6c0cb836b006a27b41618aa706b6065c01a892b031a2a744ad85a1033628cc53a8a2512461b5c36a84ea83372a9c1ad8035032e0dac0c68a9d0f2616844ad87cd13da066c37283f107e6105c5f982430dca2fcc54e87930b42256c49587cd00f601b4349852f11d60ed415485f10ac22324513857a8487090c2bc8bdf076a14042f882e90ac223246088a27101d066e0cb8aa7006a0d6c0c689ed07422a743c985a115e21ff4400819a874311cc21742c390021f444ab87e507da134c4e68b570a1e141454e80a305460b0c53a8cb48587255c0f487cd05860a3c2bc8a7919c10b0e3f2847b077e12740e988d68547028c20b894d0b2d090e4198a9d03d20a3c2a68215048e090c01580410cfa0a6c28780050a560ba4609829f0c1e0382121c83303d20a5c1dc8067045a11e20cdc7e515f50636222843903d20a3c3e680a3160e0f242cb856f146629e42ed84830aa6119c1d082430546086c161818d033515be1e48b070146111421c81e9051e1f345ce85ed17260b8c2b78ad7074229e42a982430546164a2f6c473085d066e0cd84728bb707a451b82150772090c12483a08b2f07a41f9852f07720b8a2c9c21b031a0b0a2bdc7930532203c32683df16aa14043e9453b8a761b7a2b7c57914660c8456b841712cd15b60ff809c8aab141442c436b806a2a9c0cb835b125610fc400818b03d20a3c24c8b0f0f9a27b44ab87b714f20dac0cc84b90aaa1b641c3838d12de0ee22aac8010f9a29d43d28b27101e2e7c36a897f0c7e0bea299ca9f0c8a1c5c432452388e610ba279c8eb10e512e61e988b1095b141442b4197832e2a7c4f681ec87cb123414c43698f1a19b428382c6868b203c4624197806a2a7c2918a9f154e00d4495843f10021e344f68957032e291c35b87f110a220fc3768345101e1f7c24283ff07a61a0c4324345953e1adc3c688f909e62b120cbcaa7161e2a7c4ab8b6d13da00d4495835b10020d1421e843707ca2a9c5878a9f12ae2db43128e291dde384c01a892b06b63b0c1a2861b087a10dc1478cc30f9a02c42d085a50b462cd454e8c43032e20442568c2d196625ac21f8dd705ce332c1aa861f180a2a7c68780a51a12347447d800b0e2a33ec6818d190bda0d5c1b3873b09761d0c0f88d3b07122c8457785cd1bbe301c6398e351c3a39247188e4506e20dcc1b48c2d051e32cc1a08d25040633821b4c6f90df60da41e788bc895b26542568579090e29e450380e1006d0f9623e886914e629bc2aa81eb15f207d425c8a9f0f1a14cc0d0819707ca254a25cc56d11ca23a4186878d0fa212e22b6c7e509991556051828f0f9a26542568579090e29e450380e1006d154e2438c608a4729d451988010f9a1e94534897f173d13ce28284c08973203c16f4197953e23ac2ae852d099a065c3ef8b6e895b11dc4ca8b93070e106c216803719050d1655380350689122e0bc854e88031fa4515829886b72a6c553803506b60dac1f6c9ed08021b941f9880112561f344ab87e506162fcc1f683d3194d07163e981c50ced10060f484011726106c21744018b2a200423e8a750fca1f441668321077e1fb45a9853d0c9a203c2c98298838b1f4c32681c487f3196c55b43ed8f9a24ac1858bf318361f4c14f8ac70f8e2d543ee82530a7a0efc3268a27159e20521f2c2a907710f6e58a8c40878b137c1c486ef1a761ba458a8c9286d7) (q (ReplayFast.packedGroup 6 0x151c49783d080af02c41c7405580aa015c1c7417b86aa0dd46658c7b1a0a172c0bd81ac8f7f196c29b47b782d205bc4ea473f954a03c44e4873f13411eb654e87d30bb6140c1744791954e05dc21d8429885210723acc43b08391d3e19e87a28e7f073435a47299a2227f2393c9610ab6238a2f7cb7b052d155e2ab85ee8e3f2a8c44687f087630ec44bd471d8fc21f5a033caa300ce1a0454d807b125e14b238dcaa90d9a288238cc1eb0d860852270caa914a62de2169c7e517ed06b61aa8375199631ec30f84e119b233ec2f182d3035a1bba38bc42f12e11c364b183c910b51bee0f088b288fb200423e467d92622b8a04fc09f0cf91be61dc836c8ddb0f0c1cd46e195360a3c67042fd91160bf2368c4bb0e851b164ab8bc712451ac63668b3a8d572a7c0f48493049208ea34dc013002e1a6a353c3ab07720fb2351ca5912c91a6e1f985808d272c1c14b468790660e4233ac87f147623a45ef405392ee014a325cdc30e79136e1da84db053d19262b28a9e8a6728e429940598a3a016414d4231845208c410c464595521b3457043a5855e0e92316c5a112b613ac351462795521b0c57245179552220c28b461d8d862cea1bdc4c1076a0dea2fac37f18c9060e0c381828be73b0c2ec45f183ee019a2bdca47129101660398058811b02341f9857a8bdb158446b45db9386271463845cd82ee2e6a215cd03151e0e22176c42f05d90a5621582948b371e3c16a458f87aa292a2c0c449139e060c20c436d87920db20c1c183052d15ee41983ba8aab2c44751453b9302276a299c5f516d217ca291cd2f06ad13ee54f8a5d14c9024607886350121036e01b83ab01b5139e3e986b4895b2d6c5d444559bf213e220bcbc10c4e1a1a1e2c61b1b850a8e5528a9f054627bc3288cda86830a3c5274209953e29543288455134a04f40b6820886271b444e58c6285cb0eac57142a3954e2c3c18982a305ca0d4420282cc8627220c15142e58546220c55442a3953e053c55486cd12522a9212bc3b50d620d4a104c9bd04ae082414f41d391da2a5a093ca9d1886049a0e2c8dd16a2236a0dbc3d30aa9053e0148aa4821f15e451c8bf8813b2a7c3c686b70a6500d654e850d12c2081c434858111b100a665982e7014a002c55389ed006a02747288029089211040e78dd70c363b0c15186e507e20fcc74881b7153630ac1aa863d18f6342438a81d3045e34ec714862505ca07145198a471dde33ec6818d1f0c3a32041b3873b029e34445de838915de378c6fc84f90e86177c6518acb1c92043c71a41c587e607141dc8174838b1b943e6894304b60fc41f9865b0fca276c1c7896307fe2294293853d03890b961b58a9c85472a9c0148899085d053e3f28a5d135a276c52e8cdb185e053a0e9c1b71536110422486e513b627b454f87e514ba336c61789ad029f053c342864f07a60a6419e8946836f10541f983f1089205dc41981b70a5e0ee40fb80670546165c0e942a3906606dc1dc861312c6022454f87e5167909ee02283ba83a70dac54e418d87a62b1a087ce13180d03b60c681708053027401a8aa713da03b41f88b0f07e6105c20a810f03a600a40e9841707e60fc4419827b07720c5c4a6427b87e60fc44198313071d00a613d8a9b0dca2fcc1f983f10f2616240148c1502bd00a65f98ad3076a1e4c4a181e90f9a3064185852d0af228ec520829f158e01ec002887b04a621f410a83bf14b2091c125851d102a2ad44a583b90ef21aec014853a84f72a740af41d393da2c3c0878ec319660b9c6618ccb1ca20dac62180f91c52187c602827b06d60fc41f98a9d021e196c151850f09a6258c1c983aa821f2c3c4f681ed153d03b655380ed1726106c21740ed99660b9c6618ccb05ca30ac1aa861f180a00d40878aa7013a074c54e89ed1ca238a476180ed04f60f241c7830f0592196c0bc841b085d074e08782e5198632cc61583550c3e0b9c6658c0501da2a9c4f68035013a39447148a9b1d8609ec0e98b93083610ba0e9c31313da0c3c0f487cd06420b241c788a50162074c32d855e83a714344b087e50886074c465886713ea17f427b8b530cea149213dccb305ce02946848a9b152233ec6818d1f0c3a137c3e689430616384c00587150c4a375c1b5861b03da1f9454e8c431a222c5458d8bbd0dd234ec1ab83c517820d9c5778dcd0e7617346ef84bb180e31cc3a18e1d168209ec5298bbb0ffe200c5a9853d09cd03b61728c2b154e2a6c714810f013a00d476180ed1726106c21740ed8c4a384c21f861b1bae32cc17380a51986332c1aa861f180a34245488cfb1a06347c30e87cd12861edc12d8afd1022138466c835713da2294293853d095a2a7458a8d3b07122bbc6f18df9180e38d4724800b0e2a0d9c39d84bb0e8639445658373188607a421e8437124a120c2438e91150204a43438dcd1bbe31cc70e8e311c8a01a474b84fb196627b421f87b715fa1f344528a911286149c29e84ad18862a7458a8d3b1986096c4088437087a07a44928483090e04a4571834309be01ec67d8dd7068234445b0839f13f21e343668b2505122a4c10d80ed142a205c5cb44fb9d5a1be43c886fb06de1c3475e8515193104a60948c58895b258428683ff0fbe23243c98589101e17e45b5857085cb2a9c01a809d05c90dae4b08890866f291c19b435b8fca) (ReplayFast.packedGroup 6 0x1bbc323824f097a143435446ef954e0fa43728a28849f2a7452984130a0e218460986ef098a094c132824e923f234405d8755153a1d9432a48d1954e2a9405f80bd0a5e145c551487b91a2298a354c26314a62a74430839d0bf61f4c53187dd053e2fcc35489e910f5215e3c982628ddf2a743ee88568dd71bac26f86ee90c3218454e47ad953a25843d6823c832b37e40ca407780ee06ba2b7c50d0add245e52f8a530db517de1ea85f691f7297c52b86da91f327b445848f38fca29644f389be91db07345aa46f796d62cb2102ca9d0f2616840e941ef83de081437b48e385320cf40d845d596c21752470c1e914ea07ac2ea842f0e461382311c02f0c4601440d3433390120cca2cdca9d12c2166a447c17f125905b6369816d0c2d219e41781c890b3220c55145838a8a160a023c50f008e292241fcaa914be297436d81fb153d1fd60f485108fb30a643ef8bb28ecf07ac36183428e8b2a9c1f988988b3b1f6403145998ce610c441f457d82ee0d0219ac3b50fb221fc19a455d951216a2229ca9f08a6157452e865111f204f414f87d30fba270227dc3d509c10aae05887f5055510ee21d844715650aae1558a9f0b3a16643ae84fb12c20a643f18b7d15450aae058857d02fa2a7415587a887af219c1eb471b87e60ee22becaa504fa1c6c0be8aa3155225d43a280b10ec61d9c2be888f153e21640f182748e372aa44ba80b10ece1c6c3fa8a9e919f1a44452807b01b1213e044856504711e8619e88f289db202c4ab85a5112a13b453a892289db27ac27646638146263a276c5a509da202c3368aa70f421f944ab850b085e03a211bc237046903a6429885f01d20c8c42745f794a617dc5a28662919b31e4723481f92ea2a92276c5a5119a13b453a88950b4a264c40587e512ae207c08089eb10bd233606a80cd101d0b4655482d108f11fde51d89c50ced1ea613e87f6831f12ac0c78b1288432a9c22083e708411c765ca84d08cab14344f583de88eb279c4b484748c570ecc01d42f7960620bc17b4623805e286a171caa301de03dc1da88830d210156311888307e60fc44198aa514660f9c23782e31106200402a42e38d0e0e3c315896305c60f6452987e502c20a6432683a28c472a941f3846f055214bc31186550ada07b454f4655953a11bc23883f307e220cc154852f0c461a04044896107b1188e154806d0a5d090e1e983d680ab0fcc1f88833154a1f3423786e500aa188c32a896308de11c41f983f11066233455282430f522eec03d868101120f62311ca4b19690156237847107e60fc441988cd154a1b9412187a9177601ec3408a3300aa29d459485a5153e188c491405580aa258c237847107e60fc4419868101120f62121c3910486169438e48cd87e60fc44198aa508de0a5c154888307561c761c88a750e3a32d2121c391073629d412148398532141c4134435814a32cc17343bd886a2772110c3bd154507e60fc822086f70dec551419383262a9202fc87f00bd0d961e489630fca0ffa0bdc36502f517be0c185ee836f03c40db45818b022a9a048c0fd0121163e073858e840f081c54e4837906e20e2462c801071d0e564ab83948e3b25dc38e45a992ee16a234dc69b154d11f643f847c81b7036c54d459b8b362a720d8c66d036117362e68aa6917b338454d4197832e2a9245dc8cf15490c2e1858aa2866f0cdc551466593d21992459c0fb18fd19d65ef8aa2889f27b422744bd897a2aa219dc66b067514ee33a8aa285c7223c29d41e783ce0b8a455c885185d1eae44287aa8bef17dc55441db804200740ed41bd8ca606f434f4557806e1eba29ac7970f1e08d201cc03901b10df61be8aa284bb09745548aa51012202c22b8aa912ea1382264c7d3053e1f74531425d84ba2a8a1dfc5350aad09761c683bf04ba2a7c24c82cd16b22a9212ec91d01621e34550825c877f2dc454d838d1212245c05888ab153e2a9c217867b13da053c4178aa503d20c84293853d16b20b341df880b178e1f943f484c891632a9c20c8af10cf522ae48e8aa713ee10bc33d841b13ca27b4446812088ef07ac2bc8a0908ed228e31886768f932a944ba8a350f9116f61df85bc912325d42fb488d83d60efc50886d890fb060c268434794ba0d1a43dca31170121ce51d8a411569219652988e090af15c442b463f8c7e18c41a2485181f621421cac96312c214c41ca4859854a1e5c15789891539215e46688d106b1214654e8571053e156c1ac484f80760be2425caa70ff61aba322c6451551076621781d890932aa453a88950c8b19145b389b0908b1b0c51a866690332b5414b425d954e10bc40c899a84ab095412e8854834b0a4c66381a4907f05dc20e46af954e10c420d424f849e1aba41ac437087a281a40dc3bf14ae1b622d4c7c1149513364f58bac881b2a7c206801d00b1103654f851d0536144403a8a3c874727ac5a9433b8daa0e8a170c2cb05c10cd64ab84cc8667255c20642618b520982123c92f059d0916122824706660cd419d829a803710bc00c801b17950afe12582be890b2504242481786ee09323f8ca350fe11fce36182990f4e18cc1a247f1912a28923f5c5950162265c54d47e78f121e541a947d7969e0ed21dec35307791f46147851d00b2052c28847c79a061b3c68f88fa8b97194c328823483db27ac0f641ad9536))))) (q (q (q (ReplayFast.packedGroup 6 0xc9654d806d0dc10a9e05a8a770d010a36529884484f32724451427187e6153a125ca9b0b2a1f3a0ddcaa50c661fba0cac8d310f5057e62c8c57133e18545c541098e4a092c54f40859552220c3134067810a0424615835506ea029400581bb1a121c543678d11153e1dec5de835706ce0a4c033815f154e0a9c69d838915de2a8c1498aa7054e3b0c7148aa90f021de4598827907e60fc40ca8aa715520fcc1f8865b0c4a3a8c5c98c350a32384c13841959c262a9428a8e910c4a3a8c7778aa90e7a370c0ca847d17d21be213ccaa50a2a3a443128ec3154e3a8c4b08eef1552384c39e8dc3032a250c29a842f16c211cc47c85870f261434332861117261a741ef8b6b08ee095c1bf8a6682bf2a7c55481e9154e0f2c0c583e7077205fc20d842e80cf3b0c55381bb021230ac1aa8375014a34243678d11153e1dec5de83570e8e34ec1c48aef0e821ce44b08e29010a002c38a8367155207a43c0877916623bbc5518e130c4a019c0bb817917260f2c28689eb1d460f7c0af8aa903d22e4c1e5890b0a31057e13886d9154a3a4416985150e7a15846e188e30002201a033caa30c4a384c553842f1d863bbc554841b07ce0fcc1f88ea3154a3a4428a873d1b8606544a1853517d2057c1dc8a7300cd09c67618aa71dde2aa41f88aa51d22201c28a864a84db0fc41b641a58a2a2a92042ce51154624bc0848a9f0f021de45988aa9154e02145538aa903d20f2c1f385ee810b06945548aa7172609b43f28aa9154e2e4c7288387069e0e344ad8a9f03d20a4c4f6827108d214bc20a803d010a0c5c4474085953e188c496801f010a041c28f427195522a9c5c9841b085d09b620e842e834b146413683f307e2196c2e78aa7154a0fc41f986e5154621fc49787810ef210bc20e814f105e159c52f8a4d102a0884167828d0a6e2e240d2426d90fe256c55482cd154a297c24e82d30bce17a413689e714e62592136c8e50fca256c1368aa710fe24bc3c0877916620d4c25889e1137e1fa4138880b132609e42d2880b01aa033406784ff09de209a13cc85f0e820ed445882790649159e3f2887f0ace0fec4e183528b9f279c3cc8a730d451466551887f12b62aa40bb817902fe1e4c28689eb0b9e19bc1ce81df00ce095c24e82cc80cf2a8c43f81e90dca0fc4297865b154a021c28c806700f60d4c4f1814717e60ed22f7cb93083610ba2e7c79314e629642e74429887210a22e7c9e912c90a9e55481e9054e05f405e827482132a7c55385cf0b920a4c551842f15522a9c01b83ab12c217e45548aa7006e028c0f4887f02120d3c1a68b9308361ebc0d3841d0a5e11a455286930bde27b4447852d097e143c08380ff04aa1e4c2e58c3082132a9c1d58aa9014607a41cd8109111e165c55283210b6219ea2fccae317261ebc42e45c1954e05dc5568597083516c6551897b029d152e0a587f4837732cc3bd82e7160a0d5461589891552143414985c10b621e4c07c8c4101460eac5538961037617e4661855b0aca332c54f8c7b03d2204463180050a9526264c48883154526265828aa706aa30ac2e785c9154a219a437c50d10dd219e5518bbb1466219a4bdc82f0a4d06ee0bb8037085e17340dd81a68a9701cc2a5497387562eda2a5c2930a96153408c4117822e2cda433c8670a4d023e01b842f0756023a4b8c7fb083925be3e38c8092cf2a6c2ca86968e4f23ac393495390fe2a8a4a7c3b107210c5e287831707fd252e21b843d1565252660f86e8928f17fc439418f925e063a4a0c7790f022ad2274c4b109d124c65da8aa6923f1f944f58b568e631f94535472f8e5e1cc45ee8de291a3283c54e44cd8fca1332467c95d0fc22f1c42948c193d6266230fc3550c3d225e2b2886f92c217e242ec3ab01460eec1c9810912991086553842f084102463bd8547148e0242390c1750e411dbe2ca876e90b716545c8480786da0daa3eac1e9153d1ef65b183888f5b21fc54a479b87561a1a31fc0cf01ae03ac36a863e8ecb1b941f38a628ebf27b445844e192ea13823aac4d7075a233a387c06517c51bbe529888314591aa63668b15153d1a5e6198a9a8ccf2c64552464393da2bb2310caa310fe135a303c7d50f7a2eca2f6cd1d1a65177609a8acc8bb721dc46e42d5953a1e6c16a459f99f6137c310455d925e151c2ee45358a6a2a9a0cace911bae186c6f1873b032914d622485cc87f71b944f683fb137d0d6654e82e906b2022429a44979392191c25143e9953a1f4c2ed8ccc87af140c1eb41d3953a256c3c9835b03a6143440588090ac2081c32a82988603201c2cf40bd817a2dc217dc87f154509963ee826504a60c0215fc54f029208c209fc13f10b90a2e2b2895b07c50a1e32383a084e325e44ab87e504da1fa45e38c0084db225c2f6417190de2aa20abc15702e1093e32182fa8207111408140bd954e02f41f883f3158108fe14c84eb0ab902f605d8aa7017a1b94552827104da02c455484970ebe1d545368a71015e0fa454d8aa914a62a744b0824f10b60a2c14389c5145e1eb438786670ca61a5c30384b7153e022446082bf047d125e55285171545093e54e896108ea216c3d689e112961a5c4304103892e040a05ecaa7017a2aa41f883f3158102f646887550eca2a9c1f486e5154a02c45298a6d14e202fc05e80af017614bc54d8a9d123e) (q (ReplayFast.packedGroup 6 0x1cf4308484b81de2d1c1db4845953a256c2d0883f8f1e2c2a0b4c16915351f063748637133e318a3d2c7c10f49144e54e850d0a2623422b9ca9d0b1215ca212c42f0849202e22a880b09f1119e2338612907332cc1aa479b99861e6a41bcc870ee2202e5ee8dde900f05f413e827481872a8c061852c86ab0d5463d8c0515ea187a1c9c963072511962b28464900b255c08547f794be12644df47f593921f4c1da854507411fbe02f8b8e8f47327c5c6838909be1e8a3ecca9d1882268c0c047cf83b201f452743398ab60ce23e4ca331106296a1d0caa3148e1a4212bc8e91562095a186c66d074108de3e787e912ea2aa43e48a9f09320c3404489b3135625dc37288b1099e102c285880f0d321e5c11b47cf92ea2aa43e48a9f09321b94166897515520ab4372834d02811f2618687cf12f225dc06687c90e711f3e2b187e88f931b9426746178dd61b3a25cc66d168511964b08062861b0c3437288b08307060c5ca80b5071d10164ab84b8861b25d455487c9080a26cc4d786e50f9e11941a6861705521fa4545830c8f9f1b9416647c98dca25d45548b11069e0d340a0461783d60fbc30b47a39a1e18da0a0c141154d185e54f878d0c2d050621781408f4327ac3f2885e8a472a7c68884df1a32148a3a7c74f0531131e54e85a1098d03e607c8c7b180a2bd4646479b882e332c6028cb3191912b62568aa28efb32cc31e44ad8f9a291c2568a9089171c4424542db8dce1bac38a86cf05b51dc66fd8c0689f337ec27c472f95de1cba3b0caef1bc91d5e4fd872e871334c41c44435886a341a3a8c4351a11002e21a800a814b029468346eb814a3422373c0a50015017602e86e68dd30174374463d80ba34121aac3550c790dd61aa837481f303e431e46078c0e0a620bdc17b0dd51cfe07b873e8c5b29d43164105820a2a9a2fbc5f715511d2607588ce89f713ec55440c98d961b240644713978e1f62358c0eb0f411a0646c8838865f260c19746558d022a8a13cc97904f110a62148aa684e305e4138463f91222aa2270c4e1155118ee5198aa28c73290c3be433581fa0cd22f6ca53107d178e3fb8aa4836f03bc0db42a185422a9a2e0c8851645163e06a858e862f27b418b45a992fe18fa0abc1e502ad160605c803c80a7220402941b1900606c22b7c42f1131148628088608a2714ac37b44c78ade2a72259c805112616a2195c8010655122e38a848a85b7320416d448b92de0b6a20bc0f906e90f7e54f8d1109be17b215bc56514ba1c4a127c66b0f2619520b4c283117904ce2f18416820b10bc4b8405f94a6017c54d858d0b220f5408287570ec204cc2098a2d154a28cc55141338cd6041602f8a9b0b1a16441ea8aa7020a04cc1f3832e8267041436a80eb1546220c55387e500be2a6c2c6859107aa294c458814f105e2a941278cb5146604cc3a88afd02d214143cc42a7859e0a9a082c05f153616442c68299154e10bc082846f069e0ada082caa700be2a6c2c6859107aa2a8c4418299085e2a9451980530f861f942c48a9d0b2a294c0588057186a258c293806300f60224082847103ee0ada082c963085e00043f282a70ff60adc41883e708d614bc4da888f02ea194c08284b304690cee03d82a6865f1934514432d87560e4a171cb930c250ade00087fb08350596323810b827e22da02fcaa714a62a944ba805f140a286453a876102160ac41278aa3056e059417189750862108c19d42e397862a8c3f285050c9605a20b2caa700be29d408582b1056e1d843a889eb13ee0f7a099c899085d042e3f28a5300be285c19688d702ca23bc43282e314ea1d443b08a7114da281455289750ee202c45518bc307560e443e48b4b13d6042c3d187c3040219cc29089c3026627dc41b41338a0a21542c085128217236414c8a9d0266042c4b98852865b017c53a80b112c60e4c1d542e3954e017c53a80b105c62a9c1f980170ee2212a171c2b70d5e05fc1dd42b787e211bc3cd405f954a017c0f58b3b1545017e5518aa5056e2cec36a805f154e10c43b880b105c600043fd86af07561f22171cb3b0daa017c3ab87490d622a7c55387710162236465a8a9d0552042c2e0852f13d61a64329848b07750ade55289750fca2a9c3b88a5301622a8c4418a610d622cec51986d70daa2f0c02f828f0c962e5c1008667066218e431d82b7098e05a407782e300021fec52742e391b2127c197832d07b2219c4b183ad072505a6441829f076a0b8c0b488da80bf2d6402f433b8c9a0cec4c589368e5307d451b4417882e1ca23e4c46f07211dc63b8834f0c26258c0588aa307b202242f8479991f20f7a3b8caa31106294c058873101120d3c2f84747905e206239ec6fd16011ce64f580c88e4b28cc55246ff95461f0c55246f5954628cc3e181988d47203c66f4081953a23640404681948e3112331c58b16ba0ec41cc464b905e1f340e44627954e11042e646239552220c52b84bc8b1f03ac209858e8c2b1dc459a87728c23385437e88cc8bf32aa40f8847a8bdf2a9451a89750f920a7c5a68abc8bd32a74283879310c1138e4bb87a30466276a09fc13f10a512e640084b88937258c24d87e50826138a2f3c6631535161e37f8c728acf227c554454f8ca20e8a28cc3e708fd13fe6398c0b17ba1bd2239c3ab07d9105654e8903109a0a7a1abc53f0b61) (ReplayFast.packedGroup 6 0x2a8c08082ad0f562a744fb81750a5d04065538aa3154a04043bd8125022905c66888233153d050e0a48142823f0fec20e41158a160f92080c10103da2a92080c689153e0e9c55485950ef6143c0b882a90202142454e8aa30a8e047c34b80a3022a021c553852f0add08ae1988aa682e305c45528919121627ac282834706162fca0b8c77b0d2a16543ba86bf0d822f1c5d189571512248c49c8aa50fd2181c389868f0cfe27ac2828bf30cca08ac0b8829e874f0e9455242a5854a02f413a4171898a05c441643a58d8629d43f841718e5a1aea09ccaa907ce05c2092caa50616291c44087c313ee229455e81390769015e2ca805680b7049402d405794ea015a1bccbf506f109560cd82548657372c19543798cfa174a1b8c5090be908ce633823282771c0438188d682730fcc1f8813b0272140c54e81750cb61c6c1dd8aa3186a17421a3cce315450cee4778ca8858304ec160433188921732195c761106d047e49785950ef6047c125403b806e00ec4b3430b8dca27da160c13907650aee07880f701fa17ba0adca9f0032056a153c7ff0f49015e44a8056850b1e4c468427b92ea1f2203bc14b00ed09be1f38b091549099e54f8d1109be31da08fc11f0ab9095664386288477137c21542339a32089626f8b8c843b12542488ab2839b0e9454f41b98f2e1e3411d4183954e1124458417b9762314a0b2cb931335057e30f86371782375c62f815f037105763618cde8013002455240eb801e0fbc0a1406b92c20d1a02bc93506550026004800100ae01ac0bd80eb153a05740b2865a82bb2a8c441898114661f0c54f82af0002294c0b2827b153622941da81e90e7e21f40ae83a681d707341f3846f02f6015c00489810fc22a8c4418a5303061434075418387320ec437a87d3030626fa0e6c009113210ba0d2cdcd0c1503ae55184dd12c60354075849b001228cc3e1817b13021f843e981830d6a095414f817708420734251417b93d605ea0c1c9ed0b9905ee0358a9f00ae00243f081a5046608945518a3302f62a8c51981a5044a08cc02b800913021f840008159027621544b1826f04ce2a6c2fe88a5153a060c268821d08de1abc11e88e912be270c262894114da19c210ec001071e059432d417b82f604e40a8885512c609bc54d89f70b9a1e44231847108de111c0a7839907620e7c1d48b83059e33020bdc00900ae01ac54f81a5154628cc11989810fc2000402f8177085e27dc2e684210f221d14231847108de111c0a78069153612ac149877b058205ec15d893d164a0a120bdc17b138608f20bdc46f00d22a6c02f84ab0f021de42388a33043a12bc0bd8a9c850b0b3c10a426f92c60f644b08a9c843b2a6c02f847509561de43c084e8834b1ae4551406b80d603ac06a841280d7295402b80090fc200045518a3302ca01ac54d89f70b9a11c4237802902f6119454e417b8cb605d41c78c350a5e258c153416587e6157a035c83308ca09ec54e40578f722a8a004c057153a00240358aa50f722a8a035c3e7000201ac0fb814080d72a94551888307ce1f840008a330abe0504458865b069e0e3c1928c3514a6258c19d85b080af015c02f800907ce27ac4c080e701d614343c9874906d62d84226869903be0e744d3806b0d8628245518aa50f8619cc35a828504de0cc42a883bc80d727ac3c9850d07ce2d8434c89a7073a017c226821d08ea26043b48a05142e29b41f380010abe05041a7806915361bfc3398aa3114a09bc1a9406987561a1a02bc00907ce2dc2004c00916e2015c55187c31549015e3f0898113d6100c54f800900ae0dc40f484df1452191c529889b1a7605ec62184170f361bac3678c811536059472882db185634446618dd70002163c3ff8ec31b862a8c7098757175612ec034889b00020fd41a7814080d333ec6818d19171a372c6ef87711966157c0a0865b069e30d41c7806b06160de45c58c63034a175c03443f5844a2b8c1d88b8282cb1f844c080d501d60fd440489eb14a628a44ab81648807295422d437180ae0dc44b1895707b3028c196437180be27ac3f083d90a0a0dc44c0868b14510dc61b88a17143e25b4341876886e326043f0837087b3015c00489eb13021f8407380eb10a621545e3823305ca2d845518865090228a447582550112194c32885a70f2e11b21b8c9eb10ca1204514823d0c8e100a0bdc00913d61f84286879312c230ec42a823316c22a8c5b588bf14a62ce202bcaa501ce27ac54e850d0e920024000837113d6260411e80090002015c1a7814080af039c4f58a9d0a1a1d2400483d912c625544b48057085e2dc43fe879302f50f664e387e113d6125c54e850d0e790dc654d8371069e05021b8c3ab107905ee663844c80d305ec6e58ddf1d4633ec2cf84df0b0e387471b874d18be1bf430885e11c960dc40348373079e3a643bb83d8907b157c34346b991061ae2004c0e713d6002454e850d0e921f84552849707e626040008a5312c21f6c41e88330e7a2a6a41ec46f07220eac49d8a9a8e7b1e4c2b943d99d562b7463440098dca2a9c1f389eb01aa28a411e846f08d611c41f98aa50c8e27ac3f180010012226c529880912ae042a004c65b1136194454f8a5313d61f8c075805f05ca0e441c7849b15462a6c1d689630fa628cc1ec8a670a0a16ac47288550f2e20f40048cc68c23))) (q (ReplayFast.packedGroup 6 0x55470983e50e96039c6e18dcb1bbe39447618b1503fa02cc69d83b91c3a2f045718ccf07622b2c53e8373077a317c37e88291922094c1a540b39a76375c6618c2b02b602ca0eacaa51546001c5a4851682bf20e46818d19171a1aa469d415b9966187a073c8e30fbe039a0aac595125e1b1202dc6dd02b5001e00389751549001e54d8aa302aa07540038dd719f630ac41c8d0306ea02943e385231a22346454f84df15362a8c5538b151a762e340cd83fb06ce10942158aa50c4a220c7618cc31d46120415389eb14a6145459d8dc3047a29d45388dcb138a32cc7288ddf02b6187c70980b30ee2310c70e874b02be333c37e8acb10520dcc1e78c911d7623fc75b8ea704a63a62003ca9f09322a9c1f383cd162a07a4441842f08662d844588255152610dc5c98a7514e229b45058ae30a320e7c241856912962b64003805a84a731e41b741d5954624a4552415b8fca27ac54d850d0b122584393885504a616cc1398571053e250465c4155953e2a8c3cb8795167e1e24552849b110607a424a815514ea29b4505805a82ab2a8c5528a330ddd016e54f8aa7031607a424c815b02aa0f9c1e68433085e22c412a8423086e2e4c0bf8ae30a320e7c24185691296022404382ef038a0504329840704ae0b8434f88190536143c17982f103aa016a24ac8830f121e544f58a53167608f453689c309620d4c24a89510939126e55189291549125e1ec8e1c892b220c3cb83290fce16ac0e2448193d625d45f944138c8e2e12201cec31ca23a440c643bf8b121e4c23a41db98562a6c0ed863682bf330c615861f153e137c6888cfb0766057a153c9eb12ea2fcc11e89c7127607b454f87e5065e06c4153841308ae100c24f83bf053e0f4c28284f710aa2c544af8951198e197453684c509621ab429244758ab617ec437446d9bae370c6e58ddf153e137c6888cfb01650ece54f84df1a2233ec6158a9b04ce2f040edc8f10dd21f0407d85d682bf330c1d981db02bd0ece6eb8cc318be322c0af422582b20eca02ec22519660172145c5d70dd10896112831282672f040998a830516310a1a5c787069504ce67d8bc10bba04ca189cd0f1a322a7c5c683130f4511963a886ce88b72a9c21387588067263c555803286f721fc1bd431986320a7a220c8e7091d10ae22a880b0c362aba035c7e500d502160428aa4831b1d0c46185df031910966eb873b078a1d5a210c7df12350f3e1e7877e87f71b9c38a400b80161c521cac7110e290e4e776860c86e33bb438343359dde1832198ceef0e0d0afe1988aa284df1b9413742858fea2a8a13cc0f7109507960f282be84af239412b4271850a2a72073c0e70d6109564cd8aa680bb044402e424384f22a920fec1f504e1071e0798334828719bc410411584aa0f92088c3550c79032e3c7858907f502160428aa6811b12ec3a540858a6a2a8c0428aa90d8624a2042c085153a2a8c52389f70dca0fc41f983e706e21f940bb864b157a02344fb86e507ce2a8c523864b157a0dc40428a9d12c221fc06584bf03f9032e43f864b02ee1f9452383ab006e10bc2e682f910621f1442a8909038e21e427984e6811b032c04689ed0b99032e3f28961075600dc217868705f220c44438855067221e45df408d92c20ffa042caa3010a2aa43618928810b021405182af011a0444556871b07ce0dc429780870ada032c2698242822302140468115155a05dc05187e5028627c41dc83650c2623144ab818310a5032e4b18961072a032c088408d9546192c5568177148e028c0e483ab006e10bc313824305f20dc43f2830b10620e4c42a8c4910a621e44fb808d157a21fc48488468727255c1c9441789421a8a198c8eb0a8a0cdc32a8887129d090e02482ed07e61a9a042ca9f04862a8c1988aa914ae0212198ca9f03da05dc2684243953e090c5518baf1539090e54f81ed04862a8c54f86b712521c741724243923a2a7c48988490fca064c2e683710f890456198811483fb255c4008242828707f40a14403865e238a1fdc5030bfa225a125ca9b125e092a1b8c10106e103ae1f980ea837729bc0dd43f58f96162a1f2cdd703360e5a1eccdcd1bbe161a084cd2702123492010c021003e16121dec0ef01e232221d4c0fb01fa32221d3caa3076a0e9a1b8c11515520ea444d889d06e10ea608a828d955225d41464397990e0f1419543718d1e142c3f941bb926618e20c6cacb1dde17aa08aca9b0a1e063408a8aa70f762a9c4fb808d039104562828aa3154e1ee408a89f70dca0f9c43f8371097e18cc1cb829f13be27b42e6411595462a6c54e8aa7008a1ee44fb852f055a04520cbc83f1539047e08f8898832711041f38346831b2a9c2828a9b15460ea41de87cd148e063427187e50f9a291c28487ab06e21fa40c9863304f206ec0cb89d90bc60ed43e985450ab6162c409881d17b6279c30283d90b89063654e818d15360cdc44382e4831b27dc3728abd03190f663968582877b112402481830f9a291c37283f107e61c6c55e85990d0e0ed43e983ad0a8a19521d4caa31256291c43f84c1148e1f340bb88bb157a1b9435743a78a7e22144ea434782ee1092198c101154e05dc26842a59552294c45641bb954a25e40dd426d89fe3872119c1830d3609b20fdc1fb054904963618aa882032a8c0808aa90d8624a45524101954e) (q (ReplayFast.packedGroup 6 0x2a6c2568aa7085e151c0ac83b1186a309438d8963005e09cc3eb82f882b31f945518a47153612b42a382f51832127c0ac432795462a6c2b8862b076a09ca0cdcdd703360c9a1edcaa30a8e02c424f8c2505e9016e640805a87b310ec2e643cf954e10bc0bb883084a32f241b7405b87ca094402d400b801620e43a8422f845e2a7a1e6c9590cc90f1607788508583004c05a8720844b2a6c2628c97096107760ee8aa282a30b0442a815104490ef65518a4707e90ede54e89610a250ece12785f482b32a6c2828a23075a30944b18b4f10aa0be40ac862a87532a8c5238bf3076d0d2e4ab891e864f375c193834b078a245213cc279153906960d2826c8743375c24b42578d5a095a1cbce5119563242122c51d048a2f421c9caa301ee03ec3868c2501910e2607b80fb0e1a03241d6839880bb33ec02e43798b7e16dc296436f9d7617ca1b3cdcd0ec10cd6761833486b33b0c1c9434b88aa1d0a193c4f90e8500e601c8a9a83c70de454d405d864e01720b2c1e302c9010e0218a9c86870eac343427393aa09ca0aac43f02a904260848a9c81d7005c075432790721df2189c36708490bde43f8bb085eb2a8c5238b1e85e72a8c54d892f10fe16545118c1885e327b445840c981922a8a177c3e70e2d0b7e5518a4711122f5a16ac8e512a224f430c409b86fe127c04d42a78af228cc36d41dd8f860e820ebccd519ae075c0ee41b983721c3a151c1b9064d0a2e6448c8684bf2a9c54d870b0cde097a13cc50705a909ce17b869084bf10bc12a40d581aa1792128c2511719094e37282a484672a9c1f388b9099e001a104caa914a625d4519888309790086643832b00420ea455d81708223044468c41fb87a61332093c127153907de281835883b72a8c1a98a3f0d1907563c6876e82e709f40b981fa838f29c43ce418f9392303a0c6c233154d059613e80bd0cbd057e5cb821282ab27b45f9413594be1d92085c9630792042a099c96111361082084c5890211049e2fe8a1282131e3c2ac40f999f6310c07c8d031a322a746158109171a0e24002825f026a1ba2084c0f91a0630ac54d8d19171a0e24084828a82472a7c3668a9f0f1a0822021c12300860a6a091ca9d02462b9a073cc2b0fb22a6a065c18f15350326613829e800f2a9407381ed000e33ec61588391a06330c5538155133a34ec06483131966187a064ce130192375c615837519f6029441c87c71902066c245842508563b0c54d8aa3000e2a940738aa702aa343c0f68aa907ce1c243128cc307ca1d2c0af8e51029e24bc4ab887f116238a40e382cd10360c842aa88c31d220fdc13c83611d6632cc40887770c3e0cd431b804b0662176475d8bc9035638c470e83d9024e032c099415f98560dd467d80a510721f1c64083e50192375c0cd848b084a10ac5538aa501ce07b40038aa30c4a3b0c55483e7029e38a445882cd0aaa3a441fb8eb30319032655280e7000e2aa455381ed07ce07dc45889ed085e1ff40aa8141000203220adc2f5103105560f68aa907ce07a40a78342819307b43c682370192114a073c0e7000e2aa454f81e9154e0f2c0a7c42f02c9039e4f58aa515462a6c073866b0cda2a9c217814f0b2a24bc4ab87b9101e1c8c29e8bf301861f9454d88e511d20ed4282887514461d043328940829f330c6158cb30c3e2a9c55285151d460dd467d80a510721f1c1fd8d030a460d9c2128d111a32001c54f8aa30c4a375c714814f033610ac20183e51c25053e26f8cfb171a32f469d83db03b5039e55186251c52375c67d8c2b1072340c1ba80a50f8e148c6888d19153e137c54d80e70b2a074c5538b151a762e340cd83fb06ce10942158743154a145475180071c260f94461814f035638c470e8cb31bae33ec61588391a06344468c8a9f09be2e341ec8cc30c3e11b41d9836b1885053e76183730eee0cd402583311d222a32073ce29154a14544f58ea318560dd467d80a510721f1c1fd8d030a460d9c2128aa30c4a001c6eb8a9b01ce30ac5538e29154a1454751837519f6029441c87c707f6340c2918367084a344468c8007153e137c5518625162a384c69d84bb171a0f9420140e7953a16243c9836b16d611d47098dc3191212ec5d58c870805035601083a91575016e6eb8c8117560e5c6438b8d02122742003c007154a07b44ce8a9b1546001c55386cd1106016c5528a330e121e340f683e716c22a4c53a8afd085e09545c98ae3076222cc5368a71116227b40a7882f114a239447482de80b72a6c5518007115603544ce8aed13da016a06acaa7085e001c52b8a9b154622ac441878d154a28cc322862314a229b4372872312fa25fc3d388b10846127c285844d0d321a743bc8257114a20bc15187050389016e19786510e7203541fe4007954e016c5518883000e2a6c5528a33153a16243c9847512c2143443089eb0012081c57e86f681672584289405b9546016c5a489291549016e28b8aa4800f075454f805b09322a9c1f38a9b15460f3400386d70daa220c0f58b4902aa10bc21988b104aa10dc5c98ae3073e2c942058a3c80b730ac67d8d11000e07545088a09143a2e9454d8aa316921b5c36a8a290c8e175c44187e513d626fc55289c500b6310c4a48aa70012115c15486531d46375c41c8d0306ea02943e38523153e137c0af819b07f60d9c212842b0c4a) (ReplayFast.packedGroup 6 0x151c3bd80e7153a0aec5a184b917aa050c1bf8bf315fa0c9a01dcaa51536039c0ac81d5153e216c360877b0b2a2a8c0d685470076092c43f892f154e10bc25682df148e15ec623880f05e609845e284b90eda0ae418d83850f2e0bfc02140e7841a2a6c203815d01ce2fd42c4834d057a2a72073caa501ce08340ae8aa311d62a9c2038a9b0ef6150421784ad148e12340b882bd07920fc41a686631162067e417826106060b220b8caa301f603bc07b8a9b153a17ec19385e906fd05760738b3515361dec2a0890b122624641e8819f02d60f72073caa5153608343bd84071546151c24681db01ce0aec15e8001069a127c16d40e7841a22e4553842f04d2039c5ea814317e5039e1068a9b154609a4048864703b622e4553842f01ce09cc372841b1726285414240e7841a14d40ac8d3b185620e46618a9b154609a40488465190223c40ed8e51001612b46e1845d11720e9475186251c262a74073815d02e20cac0468d3b185620e454d809108ca320419586251d22177c0db8acb1c52230a16dcae30762288a15ecaa706da1be45c98be885772a6c54e858910ad0a163ea86d90fca0fd2139c8b9154e101c2178bf302aa23e420e83f117260db2134c1db153612b42468aa3148e151c553842f053e2b1c1da825915fa0c8c1de83c9110a22041bf83ad153a203c24f850705f220ec57f41db9546291c54d84ad041a1dec45c8547154e10bc59a892f10fe06b45ec8a6f14e60bcc2bd8a23128a131413488e90c8e098455883230cd21cac0ed89e30752261c15e426395362a743c982630986139414f86d10fba177c3bb833500960cc41b78bc91596230c1958dc313d60cf457d42599546291c1068a9b053e0ed457e87cb06a22e9a11fca9b01ee0f12106caa304122a9202ac0a700aa0dac54e41b7954a3a44483839880ab2a9402a81ed03760aca02acaa30c4a34444b58e29014e186c6eb81bb1ca205a40428d3b154a3a4402a81bb05650156751836b0a2a32cc62182e70f36119416d8c810e76015470984ad0da230b42ef82590eee1ef419a83e504e501563f289eb154a12340538a470f9a028c441805514a60aec4ba89bf041a0a141b2823f036d0ace0a782e4847f0cf4458865706ad08864f58b6b051906ee55280a70e3e06ec336866b047d06ee55180a710fe1f341be88e5066e1c7c29d81bb1256088404283cd091a12cc18284eb14f613c41af87d30c8e2ac4350866913c61cac55a41038566040a182c48d047d08861108aa485b304545ee8c8683570d840d54221954621fc053892b0f2a1e2459f848d096606ec29d871f0f9a291c53d823f09d6188411084f1076a270c4eb86350c5d0a36400895707a61e82136ca9d0a0230444304253954e0504045882a814f094c0538aa9113e0a3455240a7954a09b4553842f014e094c16c83e115450b665538407085e00dc1d5834f069a20cc17c8105060a0cb2139c8c3081509b655380a7153a2c1c20386a6814f094c042826d012b0d341a78aa7075600dc21781c9011e053c203810505f20b5c419809505b20cb422880a7089d09b655183a3154d035660e80d504d9053e0a78aa683571ddc0d58272880f2a9c1f9855e879b29cc1e643998eee09ce5e48335080d094e5538aa304e60eac2118037085e0be41cc8aa90d86332412988b087332a8c139842315520b9454e80850a1a27ac1d58793085e00dc17c86c308420e644b18c490a261c8c152442384e610841d5808507320e441728963015202b454e852f0f262d8401b842f11f222c417c8cc90a1a31242894421875602c41c8427384e62a9a205cacb1792101e1b78331009509ce551840704e611ca203caa5085e2a741f0c7ab0f72203c3d5895b0b42021424689eb0fca1ee45e3850d076603a61d580e8874b1d5c64081ed08c90bae3368ac284e72a8c55287b9091a0e94554887f0696255c14c82ad0a7e0bac2178aa5148e09cc1d685b10cf60fc408243a3954a1ee4246887f0696255c1d582990a7e0bac139c7e5085e00dc5528a4713d620ac17c8273105e2d3c46583b50c8e2af411b83a2874b0e9455243a786961fa43894283953a1404131828310c102064b183c9153a159404042838c1e036a138c96312ae0cb20d0c1a107c105a60b48aa503da2672106caa3148e141428583a70f4e1d3a0bdca9d0a1a05ec48688d482d32a7c2038283154e02bc0be8b75153a0eac01b8a4f12c208340b480e30b1209c2059ca9d0f2602ca203caa910b20a345524271953a180c1384403954e109c21b867a8633181418c403980f6171c01c43fd93d608dc22943f594be0e8a1bdc95711690d7e1bd8aa284b3310c088ccb3022105ee54e895d04b10596554888b02f613b40b243118c4a333a0bdcaa9111614ca0b2c6c70bed05660ac89eb154621fc54d892f0a8e1dec2ca8a2315362a8c2a38b71133a1b941fa4159954605645548a3911062aa4529881f097905665528159133a07b20acc15902ca2a7a0accaa502b22a8c5238a9d154e2a6c2a382a116e22bb43c986e507e605542c48263076a05ec188870d111e0a7c1dc894f0779056654e850d12c227ac54d82a116e226743c9877b0dca2fcc1af844b091a056446987da82cb2a9c0be816487f727cc3e987f70b950fde0e6852e87eb0ea455241518fca2a6c5118c4b02a105663f28aa3148e)))) (q (q (ReplayFast.packedGroup 6 0xd341a7846f0281016e0058aa5007625d4010800715362a8c4418a3315fa016c0498ae304e60ec453e4093954e016c217803b1546220c0058aa512ea017c5298021000e2a6c54e879307121f4c2648a630b522fcc0aa87e313c627a447c814307e2113408287790f020ab41a9829906f217a2048c78d027902361e48aa70206019c203843307e2118c32d83f9073e2a9c38c8537164a10e4082405b80762a944ba8a5300b61f4c3f28a6280cf101c043405b954621fc54d892f154a03dc07d80c88077008400580071a7630ac1ba8cfb014a20e43e38c81154a07b454f84df1a2222845c6848b0e5e016c01d8407010d00ee0058aa5004207b454f8e91000e2a9c69d8c2b06ea33ec05288390f8e320426f8d1111422e34245872f00b600ec1e48aa30c4a384c2178ea30a2a101c033850511fa03bc0788aa30c4a384c6158375001633ec0528d3b1072122c3e38c81153e137c68888a1171a1cbc6618aa50a2a0a346e1832b011a32cc30f8267034a0c440d58e291c61019e021809115c60e3c33d832b017202d4033403b954a07b454f89eb0fca3a8c2038087007627245f986470dca2ddc166403b954e101c55186251c2610bc55285151d2200ec15e804301222b8c00a80110cf6019c1954087954e2e4c5f84067861e056c6e1403b95462a6c497887f12ae00ea02dca9d1536258422c85610a1a1bcc15d800b154a0efc3e9824f000e2a8c553842f13d6101c033835117260ee420e82a917ce00bc184874f17e623cc17c83b100b5019e54e8a9b12c211642b0824f077e162415d8e13154627ac7518e9100ce1b9439182cd16d6297c714890504c621fc728406785762a9454d8a9d077e1f4c2868589154607b454f89eb0fca1fdc40a809c80772a8c5528a9b076a32bc60c4021954e2a9454d8aa300421f9401d8a5300be220c519897502ea0f3c194823d0ca627240fe83b913ee0fc4238852f0cb6019c1568c3505fa09ec327818d058229c44598c190012258c08582d5053204ec66381370899019e23583f680cb055c1dc403b954a1f9401d8a5d0a9d016e5528a9b158e306414f85b310da21ca01dcd3b1d462a8c3128021045600ec6218e2918560dd40058cfb014a0e541ef8c8106262a7c1578d11154e3a446eb8aa50a2a32cc4fb85cd039e1e44219817501f2111c2978e13022a066c04388c30d5606ac0948e3106ba099c1d0403b95462a7c7098c2b06ea002c67d80a5072a0f7c1158d3b19020c4c26f8d111d22375c3128ea3154a145401d8aa30456258454d858900422a7c15781e90fca2a9c552892f10fe12fc4fb830b02ea019c1e7852f189e09bc19d80870ca6297c11a403b812204545c688a119660d52010ca9b153a16245518aa7154a1f944b08021153e07a401d8a53110628cc4ba872715fa039c21789f702ee0f3c417846b023e0ca439f87d30ca615c40fb403b9546384c3128c2b06ea002c67d80a5072a2a6c41c87c71a763204115831300422a7c26f8d1111422e346eb8115011a3a447518aa50a2a32cc0e7898504ce0e8418881ab1c5238c2010ca9d12c22a6c2c48aa514ba22ac093859b021214243f4818f0d0a210c563400b80422a8c01d8021153616440058aa30a8e02c4552848d093e0dfc17a814f1869002e55180210076002c0ac403b9552220c51c8aa914a62a6c2c6859107aa12f2005cd3b185620e4615800b007627ac0108a9b0b22163402f80651d462a8c2a386251c26375c5528e910a2a12b43f481ed17e612346e18465093e0dfc64081dd06262eac475828b012100860108aa304122a92010c15915361dec553806500420f9c5b08093153e2a8c2a3842f029e101c4588255021e1d9c204817f04be2a7457183b10b620d245ad81ff0e8e162a010cc2b0202330c659861f1d46016c0ac8d3b001620e47098aa300ca2a6c3bd803b0fca0dd45528e910a2a12b40f68dc30c2e3204189802114a61fbc5368a7112ea298c11284c50f12196422683ad16c211bc571402180ca189401d8dd718560dd430b8c8117560084048ce51011a308c728833500960cc41b78bc9159638a4461405b8202056469d8c2b1986002c41c8aa30c4a384c0328e510076375c1ba8a9b153a310415d886913461af41df809106d6344430b81110986370c640805b062602343de8915196603541888acb06e61ddc19a804b06620e5c1b74101954e064c552803b03da2a7c4f58aa3148e2a6c0808547154e01943bd87e5061627dc2e6840717e60fc40e181c1013a05d432d83b90a5e0fbc0a88721186a021c0e689630cb20fec0b582d2813b27ac5f98a9b153a027415d893b12c21f4c57e81950885027654e8961047d024601d8aa715360024361841680cb2a6c2ca8aa3012201945524091955229d40b2406595462a6c2a3887f125e14b44758a4705be00ec4f5834b154e1f943bd82f31746123451186350122191c04e89c903de0e0c04d826f16ee07a40448b6100ca0a8a073c0290b9900ee01d8aa480872a9c1f883f3057900ee54d8aa7041a00ec24680e71546291c25685470ef6010c475842f080e05c415e83c907e20d3433d819f174d039e5fa858906a22a741e483da80872a6c5518aa7041a00ec0ac80e70c3a151c3bd865d0d6e10bc45c840700860f2415e800107e20d3462381e309de0964323828480872a8c523848d1536) (q (ReplayFast.packedGroup 6 0x15e41d58b99062a0094098851d053608e403a821a811b0234446875b00ae0144007802f153a27ac5b58b3905f62f4a049c48916d502360438a9f154a0144372805707ce27ac5f983b50fca00bc54e89610a1a00c400781f104fe02bc3ad875d076e12dc3e589c7011208f43fb81950be21fe440a802d0ea9021e017875d10d1015e0078185005e2a7c5d78a9c80a300bc0078051030a2a7c54e82ab12c2065a028c00f005e009c54e80f101e609fc05780510c12036a028c0510ec600bc54e850100622182028c02f153a1404018839d001e05f435981d8806300bc3c98a9c804f009c0178a9d0a0603cc078896102fa003c13f80af005e2a743d88572804f2a940138051006200bc00780af153a1624551864b03e20c8461a8087053e02344bc8056812310bc12a408d954607c4190817d00cd021e5518543011a05bc2c540678d5e2f0a018c051004e003c551864b02d209fc0f8817d005e2a742c480af0f261b941f883f300620fcc1f88051004e2a8c007816904fe07c40be80af0f5200bc2bc8a3308f2019c328864d153e088c4908ab90a5e0ed403d80d3055230d4061868680cf0f9c3728a9d0b121e4c03384750fa5019e52f84ca806330d4048829700da17c4044808d053e00145e18381010e10c40a680310352086c03387b4811b2a742fd8199011a129a048caa3129a00ac2878087053e15cc0cc808d92c6243c5d8408797860e0421882c480af2a8c54e8589076a30642c5837f0b7217a2028c027001e2a8c32581f102fa02bc3d4802f153a01441f38b7080a3272432380510dca0fc41f980570af228cc23c8a5f0995015e32389c9001e05a413f817d015e1ea40178a9d0f26080435a8431029a07cc16281a913fe03440da82970be207e40448a9f096a1d6c46040518c8e2a8c325817d015e0c8461a88f917e625e420c81c3061a0dfc12087e8804f009c02883e716e10146551802f153a003c2c4817d015e1e4c5b88a9d0c961b9438d8bf3129a27b44f489e30a1e24c443082010c02251a013c351001e2a8c325802f153a16240be80af0f260ed4452857908ea136c2f6871b129a143c43085b90b8614b2007caa30542101c02b8aa500a2002c0038aa7001e0554576400f80ae009c5528053001601440038aa7153600bc54e800f02fa2a9a007c4d90f262dc432185890576021c1da87d3053e13245aa87cb14be29743268a9f011a0ab4442852f114a003c40a408d953a162414c8681055217a42da83b90b7620542c5408787261c3417b40578dca2dc2028c02f153a009c1ad822a805f0d8c0488aa7154a00bc0f8827f01760eac172839b02fa2c544038037085e069c3e78341153e03d408b85e7157e07b4028820b00ae0b42017c34d069e00bc0c48aa6810b27b420c402f81422a7c01781ed154900be1a7834d154e0f9c0a04027954e02341a780270a5e0ee42af40278016024c0038021005e009c54e402f81260234042800f954e008400580bf0f26003c003835115462a9454d8087085e09f4496802f0c86280c28785770b120aec0a684130726218460984db0fa62b1c2ff860115fa1f2c52c857910e617b413580978dca19e2049c08d010a2a9c0108093012e1c6a049c093011a0d340428aa3154e00840f8842f04fa0d1c0768baf045d025e05f827d125a00bc3d481b30aed024e010836315390236049808d018e031406080ab154e008404b843b1741025e55380210016001c2228ba0812702140058093154e109c04284390839024e22d8006811b02145538021001602340498007013a025c04c8277050227e4376409983e209d414e89f90dda026204bc0a5153e297404b8a9d01262104553802107ce190c09040a58126025c54e80850016001c1f58a9f14ba210426c8120813b02f40104099956615ac3524093812e2a74551802102e62ebc54f408d812e2a74551808d175e2a7a046c00b0906025c0428aa3154e00840f88aa51536124c12480930e4a11fc4ba888307e20fcc5608c35116605cc003827d04320aec0a68b1716e6023204bc02106c60242049c02103e2120c2498478811b2a943e98aa7004207c454d84d9083a055460c808d14021322048caa5154e0084005800705de2c540f68a9e811b2a8c60c80c90af20c843ee813508f10216553817d0041020e041809701322aca03ec42f0aad019e03e8be080b70214005403f830e00fa021c98f0762264201dc42f006e068a014c28f006e10bc50d80510dbd0086010800b046500860058aa5007625d40108007154e016c15d83c9085e10cc20380671546010c0058aa505762a6c5518a3311062a9c217800714ea0bf44978b3b153e02443378b61083a00a4167808c8123002c00382bb07922a9c5528a9b15460bf454f810314ea2cec36b86d503d624bc1e6888300ce101c219842f01e603c44ba805f14a6024403d808d11f222c420d84390126000465a84ef09fa209c488825d156e0e7c592871908be15a451e80890ca606f446e8b550196239466340938f7e0502048caa3154a2a6c511852d0ef21e0439b835313c6051a021cae3071e010c1b683b1073e2d8447c88b10836048c21c84450122002c59281e9154a28cc44180031536024c149802905960b3c10a854d08be31442b4409380be002c2268a230f2e01ec10a845f090615a455980e50512164a02dc03b00b6) (ReplayFast.packedGroup 6 0x192c25985790aa60c3453c80df0532058c2524033806605fc015809f007a03fc083851f06d6023a019c03114be003c2cb803314be00c40098a53059a0dac1c3825280670ee4166888d14ea1752011c029153e00c454e8023160e00fc0178b93077200c454e81bb160e165c1e4810303d2254c147814903fa245c2bc8aa50fda01ec214821b0aa6087c0284023953a00c454f895312ae00cc2cb8aa502fe00ac04f87e513d60f74011804715460ed45a7842f07560be2019c029085e00cc20d402f806200bc1f64051844e274a01fc031153e2c1c2cb80a303d20a3c21783ab006e1a9c01982f9022e05141bb403394be2e4c52982cc805f00c41d54029954621fc398401f885a0a4200ec0ad007d000e552800280330054635400380062aa40c9801903da2a7a001c0030b4a168c00c8a9f00be1b3427d4003800629d423e8aa28007006454f86cd14ae000c54e884512b61e3c0144003885e00c41d58037011e006454f828f02ee028c08b81cb035e2a944248be500050066552801903d607a42704019954a05dc03684d1003a052c0a687e500322a944ab817700622a8c104864b00ae000c2bc8a41006602b43d98049155a00fc2878a9d0536168404783170c82106449888630ea6025a00ecaa51546015c4fb8aa500622a8c325887f003e0a3c00e80eb02ee1f944ab86e507e220cc03288eb00a205dc01887b3155a2a740178317085e1072028c0330b2e2a74028802f10020f5c21787d3076a20c4476867680db1f940188aa909c2225427686d50dae115c20085390391000e0188aa30c9621fc0a4814b029a1f944ab828f02ee199c21889310d5e20c422486e507e21ad441989c900ca0ed4001813f0536200404740578f7229d42768cb4803f00c402d8177154a1f944ab828f0af22f94109803300f62a8c15487b300922ab443f864b147629042878a9d0b42173c017880112560c5c32083d70a5a106449888630ea610441da86e50cf21e2c3188a970ac2100200ecaa917ca015a00cc03100b60a3c0bb8019003a007c4c68059029a0524552857900ae121c2418aa30c96199c3578aa50062015c1f88833006201cc14783ab006e038c097812d07b1019601b875480a315e40188aa30c9601442be4057955229d40164051889205dc0a689310ccd00b60168aa88067016c1478aa900662b5c297806480672aa4036834f015217c410b822d08f100c6552802104122a8a010c00f004100be01b808f014e0a3c217818502ee06bc0e5898d03d22384554402d912a18fa00bccfb06ce07b4133401594ea00b40288011002a29d4554852f116227b459a8a7314de00042178aa50ffa00bc21f803303d22a8c43f830912ae1f941268017105e022c166832114be127416980310a4e2d4c47381610c8e193414f8299178e141452280e8802f0c3c00b8011002a2b6a028c021155100ce0088015155214bc4588aa5005e10fc0f68a9e805f2aa41a6895700220054554852f13ee10bc3fe8aa5006e22c44f68001059a297c551887f00a2004400a8aa90a5e22c44f682cd14be255c43f83ab00ae004400a8aa90a5e22c44f6842f0ffa27dc40084c701460b3452f8295154a0a3c00082b9005e0b8424c8491106a00cc54f81b10f1a2a6447b4057880a23ac2ed405180620eac17c8051093212743f28b53169e0b0a028c87f12ae2a7c3c682eb153223dc435850500a21a7412b81c480a31e342b1841f0d3100c652f8aa911d621dc0e2402f80220054554852f002e0ee4400887f116227b43f282cd14be2d4c3238804805b29d40078aa880532a7c44a85650341001e0058006801f2a9c0078aa2804f23e40ef4025953a2584183887107fd008e37283e713d62fca007caa5004600bc0f8803100a2021c014800f004a0c840f88057154a008c017803100a2021c014800f004a05f404640258dca0f9c4f58bf2801f00bc54e89610a1a01440188027001e05a40f8827f015e0ed4016855b053e00143e58025001e21fc5e94025893a20541d58b99004a037428e884f0436135c03a829b072204c448682e8805b003c016887f17a500b60178a9d12c200c402883b5001e127440a848f053e05ec5e94029953a25842868a9f0aca07b41f3881b03c206742ce829e8047021c0178a9d12c22a9402b80510062009c00781f104fe02bc1a68351069e0624011809306a22a94028802f153a00a452f8499167227ac3f2819080532a940178a9d001e02bc13f81f1004e014402b8087069e0d340c4802300520d440178a9d12c2009c007816903e209fc05780050f962db422088e70112127401683ab004a036428e8239043601bc01583b880530d440188029001e0eaa014c2a70051024e54f856516da1bec47d8579075600a654e89610a1a023414f82b5060e00a2046ca9d12c22a94286808516d615d410386af0f8604aa016cb990af22f9436d402386a2258437283e70e3611a442089eb0fca2fcc19c83b5053e27cc46f80050ca6213c1d583c1005a008c28e4087805e2a744b08aa500ae14340188027001e07c413f80af010e2a7c046834d06a20d3c0c4875b0eba218425b808901261c6c23489eb016606e4002851d075600b44124093805e2a7402b850d0062258400781690eba12dc044852b10c21d6c54f8051004e07c413f80af01260ed459c829f093a284400287cb0bf2))) (q (ReplayFast.packedGroup 6 0x133c45889ed00462a945198a9d07ce133c3c9850d110622c4003843d13da0054329849908621abc3fe8b6b172625840f4847f090e006c0798005088200941d58245109d008e54e850d07ce008c4b08aa51466220c07e80f30b5a283459c402396c2006e54e89610f26017c2894019953a04cc01a401587ce00544f688b0802b2a741f3801507ce133a00acb611591000e0018aa914ea2a94554802d0c75000e00a8a9d000600642d081d280332a9400a8a9d0046000c00c816700360ac40fe83f30ca600a43668a11153e062c47c830d16a61f8c14c4029805215e401881bb00362a8c32583f3029205e400c81eb051e005454e803f0046159401e80310052006c1f981fd0026008c00c8167002a2a7401f85650ab62cac54f8229059a0e1c1c6803904a500f654f821b028a2ee440b89908053006c1f98031037607f40a4801903d60a3c00a8a9d00461ca4030851100f200a423d82310c9100a603d8aa3007e00c443388168037008c00c816703d6000c00a8a9d0f2616840188029015202b41c688330a5e0004446880f0aca156c5958a9f007a005454e8023003200c401480a9015a0e344198565153e156c0b380030002203c297888d03d61e4c2d0803f1546011c0188aa3002a2a740118019005202a40568adf1066159454f81670002203c29781eb0112117c36a84570c5a141c047801b0a3a23e40dc4047827223e413684db0c8e0a1c19f403d95ae249450e8ba511f21052014c01903d600a40018015153a008c2ad801902ce12cc407850d044100e61478a9d0f2616842bc86750fda2a8c4538039079a12cc407830102c61fa426a89d907d21ad2014c015153a008c2b28a9f165600c40dd828f0f26168401f81c9011e10bc1d58037052a0a0c417801b05f20c7418f8aa3006615e4241875500520ed415c829b026204b41748ab30a1e0f1c0178c2880671474147854b00b1006601881bb051e005454e87930b42008c00c86e507e20fcc41980330cde1584407855b108212cc0f481c9011e10bc1d58037050620bc50d82c500361f4c35a857900b100ce00c88b9002a2a743c9800f0b421da45398a6f1226242c3b983f100620fcc41986e50046156c1f4803d006200fc01188cb0a5a00ca01eca63119200c401f852d006701ec2e486e08033000c00a8a9d001e00c43c985a1007e008c45888f916c216bc3b4890b122615842ad884104da07a4551864b00320a1c3f4815480332bcc1da8a5f187e135a00acaa300a22aa401880a3004600cc2bc8aa500a6005401e85630032203c023894d160e143c19981ed07ce1d7a023caa900620a3c1dc814914fd00f60188aa903760a3c54f81e9007a00c40dd8a9f03d20d3c1c3828f014625342c08047011e094c234840c807b0ee438d81e508f500660288aa9002a008c2b2856300061e3401881bb070e007c1a6838b00a62a9432580330af2028c04480190ca2143c28d82c70e360bc200cc02f022604341dc871b18d60474158814908f60e9c2888429010500560298051155200c40dd80230112028c2f880150a5e16044a680330af20a3c00c8aa500a22aa400a83e703d9006654f81e9008e023c03f8058802b00c40288aa90046022405185f1154a00cc2bc832117f216f423b8a9f002a0144554803103ea014c051800118d61a4c4a6850f010a0cca00ac0150ac6203a00aca9f0f1a0144554800f00ae000c54f878d00a22aa401881f500a6003c051864d02da005454f878d02da1b4c06b80cf00a22aa4007861500662a945208a3b006206ec0518595007900563b48913123a005400c88b10d2625344f6850f1589015e53d8769002a0502029c033154a290451d80310af2014455481bb001e028c01180890cde05fc5c985f10ff614bc56b8001002a2fe42de8477153e1e344f28735152618542d18a7b0c9a1b4c0b6803d8fd208441a286310f061e14254873304061b82019caa500a22aa401980150062008c04480a300ae17c43fd803f1216247401e80530a5e106c2174057806200fc0288aa90066242c48e803d01462e4c217841b0e36014e023894c807b192c4c8828f0146023c21783ab006e101c370811705f2096c2a482b9007a2efc4f58152807b2c1c35340338062192c0288aa9051e028c01f802300a6023c21783ab006e045c01482f90236047408c8057006600c40288aa9052a0f9c0a78403007900ce0328b0708e61a9c5c9803280cb06ec147806503da242454f899103d21532032c9570f5a1b845cc816f1192121202bc037075624344c887ea80a7014c01f803100a22aa43258a79001e028c3cf80570dc1014e01f803100a22aa4325892b051e028c011816700ca24ac36484f500a5019654f806500a22aa40f583cb17260242032c06d160e01942cb88cb119223e45a9864d09d6014a036c16706960e9c52489eb0fd206fc121850513e61eda029c0310c960a3c051803f0046014c53d8923118e019202bc5950b921972014c031039200dc01480da80a32a8c02b8aa4807f21fc5514029848e038a011c0231552225452987308047008c52e8028807b0874166403380ee07f2011c023040900be0bf80ad1299008e0118031153e07a40148a5f014600cc01880a300462a7c0f4802912a6000c1e48b07020600fc0178aa30b2e0e1c5c983b908521abc45882b103fa2a944f689170ca6) (q (ReplayFast.packedGroup 6 0x7a400440018006002c0108b9302f200041f883428003006c000801300162e4c00e85790006003447c800f004222a430983c3078e258c57880150cde07a400f828f000e2a8c00b8bb90056003c005866f000600340108b931152184c4b188f9002600742bc801b000207a455180170032297c552817f02f2008c003801f153a1e4c62083c3078e001469d80110c9a1e644bc850104ca2a1405b80250b1200a2012c00b1726004c552800303d205fc0bc8023003e0034007802111522a743c98c410c260f0c1e38d3b0e1a00a2008c00f001619bc001800d00422e4c454861312c623e4009801d0af2006c00081e91546005c00c8a5f154a05fc0bc8023000e007c54e8c4107860f1c0028d3b005a03344428561002233ec5528003001a00844548c410f36184c1e183c7001e34ec365802480230f8c04d8011016e009a016c003001a003c010800b172622a454e88f90cde006c000861312c6004c00e857903d22a8c00b8cfb154a05fc0bc8023000e007c620879b07860f1c69d829906d20092015c3ab006e14a43b581d1007500a60088027985a00c2012c0290021005e5528a9d0f26123446c80170dc61bc43b9401b801605e4010800317260d0a00bcaa5007e2a74246802b0f9a1eac2fa80270cce141c14380fb158e208c4068826802b002c009802103d200541078aa5006a2e4c0bf801b01520c9200acaa519f6000c0098aa3001a002c337800f1a76008400a86e5046e25e44bb8007002e2e4c00540178c2622a400e801912c60f1c1e18a9d1882121c52f879311b21e6c00880290ca209e454c802501020dfc15b89a911ea103a008c00f1a7633ec0068cc3086a1e6c3e38c8109162a8c3128e131c521cbc3688cb303ae004464688c3002e0b6200ac003001a004c0f48aa3029a008400a800107e20d3419088a9070200f200ac0151726002a00ac0030042002c0388342801b05dc005c00b005e0fcc01083f100060d0a005c01303d200bc1f9802107e220cc002871b08c2002c015800900821f42005c02f07e6118438d802d002607a401083f110661b94551800513b6002c02087d1001a2a945518021002a00e458380328017002c1b58a9d0b021f42017c41b085d004e0098003005e2a74010893e805f2a7c5d78aa2802300bc56583730021004e5518a9f0f1a008400689eb001207ac0098b61154a0f9c0f640138fca2a7c52e801300c62ebc54e813d11ee22bc1bd802d05c900160028aa4804f123454e879300862364283803f004e3172021c48d0be900fe54e879311f209b2002c00d007e00340108aa30006001449f803d09c6023a01fc00903d607a454f81ed0f1a0f9c5b083fc807b27ac54e89610f26143412788d9040e0eda019c9eb153a2584286820716d600cc01e402592c62df2008cea3154a3a4428a80248017002c01f8011154900fe5518125054900be0018e5080532a7c688823a803f00841d7801e804b1ddc1288024801b008400183ab001a00a454e802f072202b42978aa305da00240f48baf153d00be010800300522a74006802d00d62a7c0f4800905da0124297402980420114172893f005e0022005caa700aa002a012c029004a0d6201ec05b076500e615f802a80130024010400783d2001c5ce4035895a00aa019c80303f500c6661818100b900a6014804a805f07d41dc402d86a2159a015c0a7001500a61b88007066100260038008804b001c19a4023800e04e200ec00717f1006e0038ad68033001c166401192ea2aa2004c01b153e2aa4001800d0032023c05380130fca008c0048011004a0fc42978343003a118401940259552006400987e5004600240bb842f083500461f9815680132a7421783ab006e0be4001808f039227ac2868855189215fc00880090049004600880ad111e0b5c026804f05b9009654e8793001a14bc1dd8b610162144a011c3ab0006008c172401b9552000c00c83ab00362a741728023880e198404a401b975e2a8a00ccaa900260dac54e84d30a1e028c001888f080e0eea009c9610a6209c2003caa71546004c54e8007175e2a7a009c0210006028c009804505ca0eec5ca807d0041004e55280210006001c54f81ed07ce0acc45889ed003100260bc87ae800f00240098007002627da003cb61154a001c02f802280130024009c00300420fc41f9846f00d100260038a53154a25d447c87db0026008402a800700122a8c552897500be23e41978bf30036142c282829908ae170414f401b8042006c001802500420a3c0f480a3154a2a8c3258a331106000c4ba836508ce0b8c32b86af1322057a012c3ab04a60b92009c021000624fc54e800714a62a8c552897500be009415883f303fa055c32989b900261e4c47c8bf3061a26f44da89c3138a1f8c65a8457053229b42e083190a422a1a012c021051e2a745528aa30c9628cc441800712ea017c0128b4b08de2e4c1dc883300ce00bc015850f0f2623e44308bf30c1215c402180e0804b00841d5802100062a74626868700020fc45518883000e294c54e8901154a25d402f8025124e0554458402594a625d40c180f3153a1e4c47c8501040e1052011ca9d0f2627ac4ba8a530fb60eda00dc34f03cd00560dd800a800f22e4003401394a627a40e34007954600540018013000e0aca009c17709a10036010800d002602a41dd401587ce) (ReplayFast.packedGroup 0 0xaa3154a082455380130002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x48000808000080090000000000004000010085024000020200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x48000808000080090000000000004000010085024000020200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x48000808000080090000000000004000010085024000020200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 74, 77, 84, 86, 91, 100, 122, 172, 175, 187, 207, 215, 231, 234] 0x48000808000080090000000000004000010085024000020200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j14.mp hpred)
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
    exact (j13.mp hpred)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
