import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e63ac728e3)) (.fork (leaf 0xe21a433849) (leaf 0x1398c2))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xb4d62234)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1021fc3b83f) (leaf 0x1488e0))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xeedd63aa)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1e61d439853) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xc611421803) (leaf 0xd45a1246)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1528f4))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x10960b414)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xe21b43282d) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x11f80e)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x79072)) (.fork (leaf 0x1a22c448889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xe214426811) (leaf 0x12f82e)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fe3bc758af)) (.fork (leaf 0xfa1d432855) (leaf 0x146685508))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x12789e)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1722a453889) (leaf 0x63e))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x113e2043e)) (leaf 0x1ba36c6589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(inc h 1 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 17 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 10 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 25 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(finish h)⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(prev h 28 4 (by decide))⟩,(up h 109 [110, 101, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d2394718c5)) (.fork (leaf 0x1d61ec3786b) (leaf 0x13b846))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xbdd742e6)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1922a444809) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x12d8aa)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xdbdb024a)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1a233c2884f)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x15687c))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x10e615266)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e23a4738e5)) (.fork (leaf 0xfe1bc3384f) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x121892)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xda1341680d)) (.fork (leaf 0x115195) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1035ff260)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1021e434839) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xe7dc8250)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1da3ac668cb)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xee1bc33827) (leaf 0x118e2a452)) (leaf 0x1c237c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(prev h 3 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(inc h 15 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(prev h 29 7 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d639c718a3)) (.fork (leaf 0xe21a432829) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xb8d6a236)) (leaf 0x1de2c45782f))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ee39c6b877)) (.fork (leaf 0x14624c41803) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x12c828)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xf61cc29833) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xca13422843) (leaf 0xd7da8248)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1722d41c835)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x1338b6)) (leaf 0x3d86c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ee39c53867)) (.fork (leaf 0xe21bc3384f) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x120810)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x12620c09803)) (.fork (leaf 0x16a2644a893) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x1005f93f0)) (leaf 0x1de33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1e638c59873)) (.fork (leaf 0xee1cc33837) (leaf 0x14968b514))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xe45c124e)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ea3cc5a8b3)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x116e2626c)) (leaf 0x1c23746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 2 4 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(prev h 22 7 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(inc h 14 7 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 29 3 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d2394628a5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x11e80c)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x87)) (.fork (leaf 0x19a2b44688b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xfadee25c)) (leaf 0x1d636c678cb)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1e23bc758cf)) (.fork (leaf 0xfa1d439855) (leaf 0x144681286))) (.fork (.fork (leaf 0xb212423809) (leaf 0xdedb624c)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x2023f44087d)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x110e1a432)) (leaf 0x1b235c4c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1021c428831) (leaf 0x13866927e))) (.fork (.fork (leaf 0x10a13f) (leaf 0xd0d9a244)) (leaf 0x17a2d459835))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x13225c4a889) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x105e04406)) (leaf 0x1ea3746c8d5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0xf61cc3583b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xeb5cf252)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xb0d5a2b2)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x138840)) (leaf 0x2023846f8dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 13 3 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 27 5 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(inc h 9 3 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 24 4 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 0 2 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 112 [111, 110, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e6394718c3)) (.fork (leaf 0xf21a433829) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xb6d66234)) (leaf 0x1622bc5382f))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x20220430841) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xf0dda256)) (leaf 0x1ce35c63847)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1e61dc39863) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xd5da4346)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xea1cc1a833)) (.fork (leaf 0x1662ac51883) (leaf 0x1538f6))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x10a60d418)) (leaf 0x1ee3646b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfa1b42682d) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xc758723e)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x640a813024043084)) (.fork (leaf 0x13625c49883) (leaf 0x14d86a))) (.fork (.fork (leaf 0xe615429813) (leaf 0xff5f725e)) (leaf 0x1ba3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fe3bc678af)) (.fork (leaf 0xf21dc39867) (leaf 0x148689510))) (.fork (.fork (leaf 0xd613425843) (leaf 0xe35bf24e)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x17a2ec568ab)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x114e22442)) (leaf 0x3e86f0dc1b63284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 1 7 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(inc h 18 4 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 10 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 25 6 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 6 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(prev h 28 6 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1d61ac3182b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xbfd782ee)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x19623c45883) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xf8dea25a)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1da394668ad)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xdcdb2362)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xee1cc33863)) (.fork (leaf 0x16e2bc548a7) (leaf 0x15787e))) (.fork (.fork (leaf 0xe619431823) (leaf 0x10fe18268)) (leaf 0x1f23646b8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1d239c72869)) (.fork (leaf 0x10616f) (leaf 0x13766727e))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xced96242)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xba1540e815)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x150870))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x131832)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0xfa1ec3983b) (leaf 0x1468dc))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xe95cb252)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1da3ac728e3)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x11ae2e26e)) (leaf 0x1be36c6b85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 4 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 20 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(prev h 12 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 27 3 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 16 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 30 4 (by decide))⟩,(up h 111 [109, 107, 47] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1d61b43584b) (leaf 0x125e44486))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xbbd702de)) (leaf 0x1de2bc5382f))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x2023e4748b9)) (.fork (leaf 0x15224444809) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xf4de2258)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1e61cc31833) (leaf 0x142854))) (.fork (.fork (leaf 0xca15426845) (leaf 0xd9dac248)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0xda19426845)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1558fa))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x10d613266)) (leaf 0x3d86f0d81ae34863096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xde1ac3382f) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xcad8e240)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1322240c809)) (.fork (leaf 0x1aa2d44c895) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1025fd260)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xe65c5250)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ea3946a8c5)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x117e2844e)) (leaf 0x1ba36c6a85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 3 3 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 19 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 26 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 23 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(inc h 15 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(prev h 29 5 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1da39462865)) (.fork (leaf 0xfa1b43582d) (leaf 0x12d653278))) (.fork (.fork (leaf 0x104139) (leaf 0xc357f2fc)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x5b036)) (.fork (leaf 0x19e2bc4780f) (leaf 0x14c868))) (.fork (.fork (leaf 0xc214426849) (leaf 0xfbdf03de)) (leaf 0x1d636c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1de3ac738cf)) (.fork (leaf 0xea1cc2a835) (leaf 0x145683504))) (.fork (.fork (leaf 0xd212422809) (leaf 0xe05b924c)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ea3545a895)) (.fork (leaf 0x1ce2bc53827) (leaf 0x2b9))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x111e1c436)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1d239454869)) (.fork (leaf 0xf61d439853) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xd259d338)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0xde19c17827)) (.fork (leaf 0x1722644a889) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x10760740c)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xed5d3254)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xb2d5e2ba)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x11ee36270)) (leaf 0x1e639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(prev h 5 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 21 5 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 13 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 27 7 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(prev h 9 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 24 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 17 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(prev h 0 6 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 31 5 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d6394718a3)) (.fork (leaf 0x1d21c434867) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xb5d64234)) (leaf 0x17e2c4578ab))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x12b8a6)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1d638c5586b)) (.fork (leaf 0xf61dc39853) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xd55a3246)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1622bc1882f)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x109e0c416)) (leaf 0x1ee37c6c8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfa1b43284d) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xc658523e)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x610a212422843084)) (.fork (leaf 0x13625449883) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xfedf625e)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1fe3bc738af)) (.fork (leaf 0xfa1d42a835) (leaf 0x1448d8))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xe2dbe24e)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1de39c578a7)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xda1a432825) (leaf 0x114621440)) (leaf 0x3e86f0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 1 5 (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 10 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(prev h 25 5 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 6 3 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 22 4 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(prev h 28 5 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ca38c62865)) (.fork (leaf 0x1d61bc3582b) (leaf 0x128649276))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x11d88a)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13623445883) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xf7de825a)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xdc5b124a)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x20238440861)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xd619431823) (leaf 0x134838)) (leaf 0x1c23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1d239c728c9)) (.fork (leaf 0x1de1bc3384f) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xcdd94242)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xde13c1780f)) (.fork (leaf 0x1ae2644b893) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x103e00260)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x14d693524))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x129822)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1de3ac678cb)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x1378be)) (leaf 0x1be36c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 20 4 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 23 7 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e639c718c3)) (.fork (leaf 0x1d61b435863) (leaf 0x125643484))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xb9d6c236)) (leaf 0x1de2bc5582f))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ee35c5b877)) (.fork (leaf 0x18628c41803) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xf3de0258)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1e61ec39833) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xd8daa248)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x20230440841)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x10ce12266)) (leaf 0x3786c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfe1bc35867) (leaf 0x133e604be))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xc9d8c240)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x18620c21803)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x1308b0)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xfe1dc33837) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1288a0)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ee3cc5b8b3)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x11762744c)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 2 6 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 19 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 26 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(prev h 29 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ea3b472865)) (.fork (leaf 0xda1ac3284d) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xc2d7e23c)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x4f01e)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xe214427811) (leaf 0xfb5ef3dc)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e23bc678af)) (.fork (leaf 0xea1cc32855) (leaf 0x144e82502))) (.fork (.fork (leaf 0xa212422809) (leaf 0xdf5b736c)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1da3345688d)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x2b5))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x11161b434)) (leaf 0x1c23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f23a472869)) (.fork (leaf 0x1e61dc3a873) (leaf 0x140850))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xd1d9c244)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0xea1941a825)) (.fork (leaf 0x1b22644b889) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x106e06262)) (leaf 0x1ea3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x104a07) (leaf 0x1478de))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x12a8a4)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xb1d5c2b6)) (leaf 0x1da2c45682d)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x11de34270)) (leaf 0x2023846e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 21 4 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 13 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 27 6 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 9 5 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 24 6 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(prev h 0 4 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 31 3 (by decide))⟩,(up h 112 [110, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1d21a433849) (leaf 0x13a844))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xb7d68236)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x14622c41803) (leaf 0x1498e2))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xf1ddc256)) (leaf 0x1181c7)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xf61cc31853) (leaf 0x13d673282))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x124818)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xee1cc1b833)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x10aa13) (leaf 0x10ae0e41a)) (leaf 0x1be35c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1de3a473867)) (.fork (leaf 0xe21bc35867) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xc7d8830e)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16626c49883) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x101153) (leaf 0xffdf825e)) (leaf 0x19e32c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x2023c4778e9)) (.fork (leaf 0xfe1dc39867) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xe3dc024e)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1de3ac578ab)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x115623444)) (leaf 0x3786e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 2 2 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(inc h 18 6 (by decide))⟩,(bitC h 34 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 25 7 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(inc h 22 6 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 14 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(prev h 28 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1d61ec3582b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xc0d7a2f2)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x85)) (.fork (leaf 0x19626c45883) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xc214427849) (leaf 0x12e82c)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xf21d439835) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xdd5b3364)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x2023c440871)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x110619430)) (leaf 0x1f23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1021c437851) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x122814)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x105603262)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f23d46a8b5)) (.fork (leaf 0xfe1ec3983b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xea5cd252)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1de3ac738e3)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x11be3026e)) (leaf 0x1be35c6785f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 12 7 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 27 4 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 24 3 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 16 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 30 6 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e63ac71863)) (.fork (leaf 0x1d61bc35863) (leaf 0x126e46274))) (.fork (.fork (leaf 0x820e41b829) (leaf 0xbcd722e2)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x10ea1b)) (.fork (leaf 0x15226444809) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xf5de4258)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1da3ac728cd)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x12589a)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0xa213c2684b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xce19431843) (leaf 0x10de14266)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xde1ac2782f) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xcbd9031e)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x19222424809)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x102dfe260)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x10c177) (leaf 0x14c691520))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xe6dc6250)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ee39c6b8c7)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x118629450)) (leaf 0x1fa3746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(prev h 3 5 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 19 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 26 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 23 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 15 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(prev h 29 6 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1da1b43584d) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xc4581300)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x6a054)) (.fork (leaf 0x1a224447889) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xc214426811) (leaf 0xfcdf225c)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1de3ac7386f)) (.fork (leaf 0xf21d432835) (leaf 0x145e84506))) (.fork (.fork (leaf 0xd214424809) (leaf 0xe0dba24c)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1171a7) (leaf 0x2bd))) (.fork (.fork (leaf 0xda19431825) (leaf 0x11361f26a)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1e61d439863) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x123816)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x620bc1682b)) (.fork (leaf 0x1b22e44c889) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x108e0a264)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xee5d5254)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x11a804)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x11fe38270)) (leaf 0x1ce394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 21 7 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 25 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 17 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 31 7 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d6394718c3)) (.fork (leaf 0xe21a433829) (leaf 0x12163b272))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xb5563234)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1021fc2f83f) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x12b826)) (leaf 0x1ae31c61847)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1d638c6586b)) (.fork (leaf 0xf61dc39863) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xd4da2246)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1622b41882d)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x109e0c264)) (leaf 0x1be3646b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xe21b42682d) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x11f88e)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x2102202402803004)) (.fork (leaf 0x12e25449883) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xfe5f525e)) (leaf 0x1ba3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1de3ac678af)) (.fork (leaf 0xfa1d432835) (leaf 0x144858))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xe25bd24e)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x17e2dc578a7)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x11462126a)) (leaf 0x1be36c6589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(inc h 1 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 10 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 25 5 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 22 3 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 28 5 (by decide))⟩,(up h 109 [111, 101, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ea39471865)) (.fork (leaf 0x1d61bc3584b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x11d80a)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x2023f46e8bd)) (.fork (leaf 0x11e23445883) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xf75e725a)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xce12423843) (leaf 0xdbdb035e)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xea1cc2a853)) (.fork (leaf 0x1161a5) (leaf 0x1568fc))) (.fork (.fork (leaf 0xd619431843) (leaf 0x10e615428)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1f23a4738e5)) (.fork (leaf 0xde19c2782f) (leaf 0x13666527e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xcd593242)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16e2644b893) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1035ff3fc)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1021e42c839) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xda17426845) (leaf 0xe7dc838e)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1be36c678cb)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x13783e)) (leaf 0x1c237c6d8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 20 3 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 23 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 15 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1d639c71863)) (.fork (leaf 0x1d61bc3686b) (leaf 0x125643274))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xb956b236)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ee39c5b877)) (.fork (leaf 0x18624c41803) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x12c8a8)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1e61ec39853) (leaf 0x13e675282))) (.fork (.fork (leaf 0xca15422843) (leaf 0xd85a9248)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1722dc1c837)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x10c611266)) (leaf 0x3d86f0d81ae3484b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xe21bc3382f) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x120890)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x14620c11803)) (.fork (leaf 0x1aa2644a893) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xb215429845) (leaf 0x130830)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ee1dc39837) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x128820)) (leaf 0x2023045e8b1))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x17e2ec5b8b3)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x11762726c)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 2 5 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 26 3 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 29 4 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ea3b4728a5)) (.fork (leaf 0xe21b43584d) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x11e88c)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x4e01c)) (.fork (leaf 0x19a2b44888d) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xc214427811) (leaf 0xfb5ef25c)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1e23bc758af)) (.fork (leaf 0xfa1d439835) (leaf 0x144e82286))) (.fork (.fork (leaf 0xd212423809) (leaf 0xdf5b724c)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x2b3))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x11161b268)) (leaf 0x1c23646a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1f23a4728c9)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x10ca17) (leaf 0xd159b244)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x15a29416825)) (.fork (leaf 0x1722644b889) (leaf 0x151872))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x106605262)) (leaf 0x1ba3646a855)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x102a03) (leaf 0x14785e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x12a824)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xb155b2b4)) (leaf 0x17a2c45682d)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1388c0)) (leaf 0x2023846e8d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 21 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 13 4 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 27 6 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 9 4 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 24 5 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(prev h 0 3 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 112 [110, 108, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e6394718a3)) (.fork (leaf 0x1d21e434867) (leaf 0x12363f272))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x11b806)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x12622c41803) (leaf 0x149862))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xf15db256)) (leaf 0x38c398670c818e30843046)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1e61dc39853) (leaf 0x1418d2))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xd65a5348)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1c62cc51883) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x10ae0e264)) (leaf 0x1ee37c6b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1da1b42682d) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xc758730c)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16625c49883) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0xff5f73ec)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1de33c5786f)) (.fork (leaf 0xf21dc39837) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xe35bf37c)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1da3ac568ab)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x11562326a)) (leaf 0x3e86f0dc1b63484d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(inc h 18 5 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 10 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 25 7 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(prev h 22 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 14 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 28 7 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1d61ec3584b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xc05792f0)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x5)) (.fork (leaf 0x15626c45883) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xf95eb25a)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1da3945686d)) (.fork (leaf 0xf21d439865) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xdd5b324a)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xf61cc35863)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1578fe))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x110619268)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1021c43786d) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xcf597242)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xea1541a815)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1318b2)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f23d4728d5)) (.fork (leaf 0xfe1ec3986b) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xe9dcc252)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ea3cc728e3)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x11b62f26e)) (leaf 0x1fe37c6d8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 20 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 12 7 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 27 4 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 8 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 30 5 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1d61b43582b) (leaf 0x126645274))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xbc5712e0)) (leaf 0x1de2fc5782f))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x19224444809) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xf55e3258)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1e61cc29833) (leaf 0x1428d4))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x12581a)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0xde19c27847)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x10d613424)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xfe1bc3584f) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xcb58f240)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x15222414809)) (.fork (leaf 0x1aa2d44a815) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1025fd3f8)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x106a0b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xba14426845) (leaf 0xe65c5388)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1be35c678c7)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x11862926c)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(prev h 3 4 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 19 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 26 5 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 23 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 15 4 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 29 6 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ea39452865)) (.fork (leaf 0xda1ac2682d) (leaf 0x12de54278))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0xc3d802fe)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x6704e)) (.fork (leaf 0x16224447889) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xfc5f13e0)) (leaf 0x1d636c6584b)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1de3ac738af)) (.fork (leaf 0x1ea1d439835) (leaf 0x145e84286))) (.fork (.fork (leaf 0xb214424809) (leaf 0xe05b9370)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ee35c5b897)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x2bb))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1358ba)) (leaf 0x1f23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1de3b4758cb)) (.fork (leaf 0x1e61ec3a873) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xd2d9e33a)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0xee19c1b827)) (.fork (leaf 0x1b22644a889) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x1328b4)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1021fc3d877) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xeddd4254)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0xb355f2bc)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x11f637270)) (leaf 0x1ce394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 21 6 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 13 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 9 7 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 17 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(prev h 0 7 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 31 6 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d639471863)) (.fork (leaf 0xf21a433849) (leaf 0x12263d272))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xb6565234)) (leaf 0x1de2c4578a7))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x2022043c861) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xf05d9256)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1e61ec3b873) (leaf 0x13be70280))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xd5da4246)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x720dc1a833)) (.fork (leaf 0x16629451883) (leaf 0x153876))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x10a60d264)) (leaf 0x1be3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xda1942682d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xc6d8623e)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x2402803004003004)) (.fork (leaf 0x16625449883) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xe615429843) (leaf 0xfedf63ea)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1de39c678af)) (.fork (leaf 0xea1942a835) (leaf 0x148689288))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xe2dbe37a)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1622bc568ab)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x114e2226a)) (leaf 0x3e86e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 1 6 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 18 3 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 10 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 25 6 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 6 4 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 22 4 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 14 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 28 6 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ca38c52865)) (.fork (leaf 0x1d61ec35863) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xbf57723a)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x2023fc7b8df)) (.fork (leaf 0x13623c45883) (leaf 0x14b866))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xf85e925a)) (leaf 0x1d636c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x14267d284))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xdc5b1360)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xda1ac32863)) (.fork (leaf 0x16e2a4538a3) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xe619431843) (leaf 0x1348b8)) (leaf 0x1c23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1d239c728a9)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xce595242)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x420740c815)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x103e003fe)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ea3cc72875)) (.fork (leaf 0xfa1ec3986b) (leaf 0x14685c))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1298a2)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1d239c728e3)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x11a62d26e)) (leaf 0x1fe37c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 4 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 12 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 23 7 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(inc h 30 3 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e639c718a3)) (.fork (leaf 0x1d61ec3686b) (leaf 0x125e44274))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xba56d236)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x2023e47b8f5)) (.fork (leaf 0x13224444809) (leaf 0x14a864))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xf45e1258)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1e61cc31853) (leaf 0x13f677282))) (.fork (.fork (leaf 0xca13424845) (leaf 0xd95ab248)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0xba15426845)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15587a))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x10ce12422)) (leaf 0x3d86f0d81ae34863056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xde1ac3384f) (leaf 0x13466127c))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xca58d240)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x12222408809)) (.fork (leaf 0x1aa25449815) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x101dfc260)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ee1dc33837) (leaf 0x14585a))) (.fork (.fork (leaf 0xda1342580d) (leaf 0xe5dc4250)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ba354668c5)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0xde1a433827) (leaf 0x117e2826c)) (leaf 0x1fa3746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 2 7 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 19 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 26 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 23 3 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(inc h 15 3 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 29 5 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1da394628a5)) (.fork (leaf 0xfa1b43584d) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0xc357f23c)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x5602c)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xfbdf025c)) (leaf 0x1d636c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fe3bc758e7)) (.fork (leaf 0xea1cc32835) (leaf 0x145683286))) (.fork (.fork (leaf 0xb212422809) (leaf 0xdfdb824c)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1de33c5788f)) (.fork (leaf 0x16e2bc53827) (leaf 0x2b7))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x111e1c268)) (leaf 0x1f23646a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1d239464869)) (.fork (leaf 0xf61d439863) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xd1d9c336)) (leaf 0x17a2d44a835))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x7e0dc17827)) (.fork (leaf 0x1422644a889) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x107607262)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ea3545a875)) (.fork (leaf 0x1021f43d86d) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xecdd2254)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xb255d2b8)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x11e635270)) (leaf 0x1d639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(filled h 21 (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 21 5 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(prev h 9 5 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 24 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 17 3 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(prev h 0 5 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 31 4 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d639c718c3)) (.fork (leaf 0x1d21a433829) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xb8569236)) (leaf 0x1622bc4782f))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x18622c41803) (leaf 0x159eac292))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xf25dd256)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1e61ec39863) (leaf 0x13de74282))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x124898)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xf61cc1d833)) (.fork (leaf 0x15a2a4528a3) (leaf 0x154878))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x133836)) (leaf 0x3d86f0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ee3bc73867)) (.fork (leaf 0xe21bc3584f) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xc8589310)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x11620c05803)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x168eca592))) (.fork (.fork (leaf 0x103153) (leaf 0xffdf83ee)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x2023c4768e9)) (.fork (leaf 0xfe1dc39837) (leaf 0x14968b288))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xe3dc037e)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1722dc5a8b3)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x13683c)) (leaf 0x3e86f0dc1b63486505a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 2 3 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(inc h 18 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 6 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 1 (by decide)),(prev h 22 6 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 14 6 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1da3a472865)) (.fork (leaf 0x1d61ac2582b) (leaf 0x13c848))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xc157b2f4)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xe214427849) (leaf 0x12e8ac)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e23bc758e7)) (.fork (leaf 0xfa1d439865) (leaf 0x143856))) (.fork (.fork (leaf 0xa212423809) (leaf 0x12689c)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x2023e440879)) (.fork (leaf 0x16e2bc538a3) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x110e1a268)) (leaf 0x1f23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1021c437831) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x122894)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x4207c0e81b)) (.fork (leaf 0x10d197) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x105e04262)) (leaf 0x1ba3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0xfe1ec3583b) (leaf 0x15069928c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xeadce252)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ee3cc738e3)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x11c63126e)) (leaf 0x116a2b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 27 5 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 24 4 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 30 7 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ea3a4728e3)) (.fork (leaf 0xf61bc3582b) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xbd5732e4)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x2023f47a8ed)) (.fork (leaf 0x19226444809) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x12d82a)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x14167b284))) (.fork (.fork (leaf 0x102145) (leaf 0xdb5af24a)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0xda1ac2684b)) (.fork (leaf 0x1ca2b452825) (leaf 0x185703604))) (.fork (.fork (leaf 0xce19431823) (leaf 0x10de14426)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1de1bc3584f) (leaf 0x13f84e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x121812)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xba1340e80d)) (.fork (leaf 0x10e195) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x102dfe3fa)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1021e43b839) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xe75c738c)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ba36c668cb)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x118e2a26c)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(prev h 3 6 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(prev h 23 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(prev h 15 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 29 7 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xe21b43284d) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xc4d82302)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x73066)) (.fork (leaf 0x16224446889) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xfcdf23e2)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fe3bc758cf)) (.fork (leaf 0xf21d42a835) (leaf 0x146685286))) (.fork (.fork (leaf 0xd216424809) (leaf 0x12781e)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1da394568a5)) (.fork (leaf 0x1622a453889) (leaf 0x2bf))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x113e2026a)) (leaf 0x1be3746d8cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1da3ac658ab)) (.fork (leaf 0xea1cc29833) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xa611421803) (leaf 0x123896)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x152874))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x10960b264)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1021fc3d85f) (leaf 0x148860))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xee5d53a8)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0xb4561234)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x139842)) (leaf 0x1ce39471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 21 7 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 28 4 (by decide))⟩,(up h 109 [110, 111, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 25 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 17 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(inc h 1 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16ee3ca89dd0f2516e636086c3129916de499807f0185168e40a881707ad16863b3876107b9162e48089408b130eac268849c8b0f1f843f3894c8afb134c48a89388aef1e742bb457b8fae1f444a64579866e1dec2bbc7a107b915d616483d48ae724e42688571811208122b7c083127915b62ad8933018e158607580ed07b5157e4c886788abb23dc47484a48aaf24e4107897b0415153604489051271152e3ac893a866f24f43bb83370ef51526499837d00ea02fa041c93306fa020c05f454786920d1c1ea454587161f2a2a1c32306520f6a2a0cdb11b81126624c8c0a8a7f1264604453d8932301a29dc499180914b624c8c0281af035c58e452b81ae2c6a294c0d71631149e06b8b168a4b035c58a445588aa2c3a291c4551619148622a8b0a8a3f1154584451d88aa2c1a233c46715e1146e2338aee8a33119c576451788ce2baa28ac46715d1144e23f8a968a2311fc54a450f88fe2a4a286c47f1521142e13a8a7488eb11d4532450988ea298a23bc47714ad120e23b8a5488d3291c24184691471141e2418a348a0724c43854501926216ea14ec92b0539047e495811e89ff1c1442944fd8fca1f1227dc627136e189227bc933007e02fa22fc45708be24fc272c5ab0c49138e31585990bfd13861f085550a9d137e071893489b730843848c2289332ffc0008c0088fb16d43404471809e24ea237c07500d911ae40c881b07ad119e572841915cd11565818b05026716dc2dc8939026624fa227caf312e62bd2226cb1f1642175a06bcb11083e2c4a005c00b15822b42005c49901ae11fc54c846d151611f453d847514d61154227846708d611bc226800b1b7e36f44fd400b80162822226c44d142d11be2378a2088d711ac517446788ce28fa227c44f149d11562388a5c81af11fc236827508ea11dc5558aad15362a7454b8a87151229f453b8a6514ae035c2348455146e28e45198a2704ee289206bca471482035c49a4499955e2af2241c48314460f7c512448388aa289a23fca8d083a2a3a236c27508fa29e213ac47f090611b423484551492292c5218a37147228cc51382751449120e23b8a5888ff11d4533447d88fa11dc2388a5a88fb11d4534447794a2000c529447594be0f845304471889e11b4526444f88ce113c51e446788d6119c516446b88de11ac50f446f88de11c46de8dbb13f111c60058a0688df113450a446d889e11a451d444f88ce113c515446788d6119c50e446b88d611b46dd8db913ed11b60058a0488d711345094469889e1154514444f88ce113c50d446788ce11a46dc8db713e911a60058a0288cf11345084455889e286422a84671b6a36cc4f84467801627fa22ac44d1419113e22784551b6e36d44f9445580162802227ca0f089b24bc505400b925627f2004c0091366002a225c0091362002a221c009135e002a21ec009135a002a215c009134a002a003c009132a002a002c00512ba001a20fc00512b6001a20ec00512b2001a001c00512ae001a000c00112aa000a20cc00112a6000a1f0c00112a2000a1efc001129e000a1eec931125a25221edc92f1256251a1ebc92d126225121eac92b125e250a1e2c92300150f06490800a872b245c0054393919a002a1c8c7f500150e3e3f9800a86bf1fc4005435b8e32001a19ec717000d0ce638a8006866f1c4c00343318e22001a190c6d500150c46369800a861b172c00343078b92001a182c5c7000d0c0e2e280068603170c00342fd8b82001a172c5bf000d0b8e2c5800285b7161c00142d38afa001a15fc57b000d0af62bc8006857715dc00342b98aea001a15bc573000d0ad62b880068567153400142b18a96000a157c54700050ab62a28002850f150c00142858a82001a141c53f000d0a0629e800684ff14ec003427d8a5a000a13cc527000509de292800284eb148c0014241800e1484002423f800e147c002423d800e14740024225800e146c0024223800e14640024221800e145c002421f8006145400041fd8006144c00041e58006144400041e38006143c00041d98006143400041bd8006142c00041b780121424005419f8a0200220cec4ff0011066e27d8008833313dc004419789c600220c7c4e10011063626f8008831711ac0044189872a00220c3c38f001105fe15f800482ef0af40024175857600120b9c2b90009057e15b8004829f0ad4002414d856600120a5c2b1000905261578004828f0ab40024145850e00020a1c285000105061418000827f0a04000413d84fe000209dc27d000104e613c8008826f09d400441358296001208ec1490009045e0a38004820f0514002410582860012081c141000903fe09f800481fb04f400240f982760012050c1390009027e0838000813b0414000409b8206000204cc0a10009025e04f8004812b0274002409381360012048c099000901ae04b800480d30254002406781260012032c0910009018e035800080bf01a4000405d80ce000202dc06500010166031800080af0174002405580b20012029c057000900ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x10f42394061800601822c6c4190b19082610489388417082c49c4207840e24e213dc00704f508361068938862f0c5c49d49298896249218fc31f12750c5618a893a8013002449448d391a625024d8c8db1281235e46b8940932323544a040e181c224d206fc0df1269127e24f89408a330f842a7450580121412203c401080e252a287c5d5114617f223bc51908ee2b7456a8ad3126603cc49a44778a1e2afc4c88933155e2acc23b8a9b01562a724d7c1bf135b098412948179986205c66249a59282240c33389268f771f144ef87ca8e432d4c3198b5489df0024277850481cb039449a452f87be1c8429b852e89cb18ac27247b58f6a1eec4a649a3911e2784443495992b22912287c50f159125464a88d84932b25446c149918a1e2b2a4a4c94914e124de49b8a80915f22bc44748bd9abe358445e8465127d25d60f7897503e5262e2308451129522f66af88bd1ac1261e63a832b18ed1a565d28695174d25f666187a3198925e65d28699174d25ce04489348c830bc40a782f2837719040dd83dd000a0f6a4b5cbe504d22f8a4b3cbb3176a2e945d38b9913262e423b4cc750ed231da33fc67f1271257649980bf12de02f24adc907120224fc15383f28be30be44af82f48bc3227c49845db825e1b2c49c45ad8f3e1e6c4a6455b8ab6144649980c712be030a285c9390426083223fc5db0bc20f5a134c269126907860f081df07a911b62da861c88cf057412444558b3e07c2227c3730f4624f218dc31b12750fb62f785f107ad09d61f6893e81af0f7c29740cb8bd617941eb40b7927216b434786828017113c4ad80d708aa11d458084670a22142c005827508da11fc5708ae3155e032c54d8ad314da02dc49940cb94ea2a244ae8a9b15a629f4065893492bb2a5c5428a9515522ae45608acc8a17142c5528aaf156d1446557851115722b3c0058ae292b71134595444f967e2cf44ad8b2d089d256e23a8afd0a4614ac28dc44d165111d628d895b0a1e2b3c23a85111575256e56f850f15822b22287c475155e2ada23bc469154111d6234850b154d11a6287895b12ba11d423b895908d125764a48a7292b724dc5414959926a29040288a4292af2fc40038bf292ab30bc0028c3092a730f439d8c3e8fd333d43f48cf2915735544558d5692a3360425d8d7e929f36842258da28a2736a40048daa8a23142c5548513126e11b4543450b8a22253c4a4850a929f24dc542494994da24cc0408a6e89b725246118c2109b60aac49f4949927630843838c22928f081449c494587ae1cb43e24235974a08d45d3494392821b74469493794fa022c53f48d99282239432b88d88eff1bbc3bf4931911e2794444492d8e3e227444644059a72101469d42858c420b9414283dc868b210c4ec884485cb1874172862086770d1419d83da925724e4094886e8a031874310813305ca1402493c8d31281083e1078938924722244e688908947128c4a049219276150c1ed80450c9d247e4a08901101a234a473c803100a0f5a25dc8e70976250248ec1c103860f5248cc8e30ff2236a48bc433086e252a485c7050f2d23de10a811503e523462b083db0072032225fc4bf043207ba467c12f04091cd60e1806c878b1cbc39a83d687230fec1fe83da86430e4419083c51299233605680af07a923261dd83b907a9220649d831b063e258c49a4197927a1bc43ea88e30eed063e0028197031e0b0243fc93d0ef627643be487d927e03f409a83ee90f7150c17947778eee24f2437c215041921b6102820b01fa21ae10b83da90b301fc05f483b9a7221a469d47b98f721ef41ee463b8c76253241bc26502a216fa29cc3f312f20fb2028c0510a7224ea419c9390936122c102477399321dcc64d464d8c9a192c4a6482f8e460f5a416c7230f8d205e3d887ab07b92056435886d1299203e408880f07ad0c6618c893a900f2d645b747f5974a086c5d340e781ce24d23f9c77f12791a8e1d086a28fe31e5c4dd87948fdf17643f5c5950b19117e22e845e8fbf35a421e8d6a8f9b262c12440e9926a098407447c98742129a3d9c71d0f991e9649a878984d603a23b8c0e912691dbe1ee86eb0efd038e49a896d01c51d962ea888c8117022c49a4763992e32aa3b0ccff085634023a3cd8b0e8d1d7e49a826501c51d6e4d184a48d131a2449c47598742127a388c7111b291d1e3888d928e330e6c38c47438bbe223a39fc93b08ae0c6a395c4b9038a128a392c6590b191c664a084d10d451bd648786f48e2f18b431247158baa230c44547138c5a18c44a643ff9a720ffc69d47119b1e110c6c8470f8b6a214a385c66f0cda0f5a384c5a311a51bd62da867e8dbf0b4c1ee46dd8cd619a41eb46db8bbe223a123c1d7048d1b5e2ea88928c3f18744e3861e8dab1c2449f46d38bf2271c2fb46af91f223fc4a646ad8dfa1d52351c941038a1a8a352c6f111c620fa2bcc57912791a8e25b84a48d371f943e7469791461754461871f1115193e49d831d13360c62324c72711150c7618e893a8ad7199c4a0408b811615ac49c464384ca094231ec4a1128118de16382c307a918d649d83dd0b421be43ad4575859615d2302c939120a19fa2fac13107d1172e4a0865f11d223522e4c93300e6030a2e3c6450c9615da2e2c1cb0499170e20c85930bb616322e0c1bf04a116fe128898f0495) (ReplayFast.packedGroup 6 0x1ba4370485990b224ca51cc28f13a128de4a084b903a2128a395c72b128128d64998073017d28ce14989d0834b0ed41d983d48347068c0d283da946301fc1b24a2f8532111c1784a2d84be054412945398a7224fa2f0c5df0bc128ae4a088e310022642514c03302da26da513c80910160f5a4fcc80913eb1bf448d49f38e721f121bfc7d906fe24f24f8c7d90faa24cc21d803d05e5279649e87d50eed25a649980c712d203024f1c12f07d1278603d80c293bf346469749dd9a3234aa29ecd0f19d614f24ecccc719b125fe64f8cb892d7327c659495998f6323a4abcc4f18c925566278c6a92a7255c4a9494f97562efa492cbab178922b628e8b9491572dfc5ca47ef96fe2e6a283c50716dd11362268b4a8fbb2ccc5a54725889a2d12368cb33168914b629689f3199114b629089f11969148629089e51941148628689e31921143626d896b18f9136e26d895518cd136e26d850d0a4214b460a44db89b63142286c6390a1a27845ea46398b7a277c5e045bd8a4a27745d645258a3a27645cb451d8a3a25fc5c0451d8a0e25645b8450789ea14945ad44f5889a14745a3446f87c2004c2a3846e889b14542268b34805b003c00683df009618dc01641bb8c7206cc0dd44f38bc61ff420c85b10b2e1c92225c419101619b43f7438d8d86112c3ee88ad11e62492139c6d10b7904861398120811f0e34047423989ea08e214fc4f3053d11a62348ac50a0e253c56d451588d214544558ac692a327d44a847df8fbe27e2512c9f513f1288e69a8d46944334dc6a24a1f9a6a351250ecd151a49286e68a8d229433338c3f44a17997e335250accc119a5284e65f8cd29423325c6564a0f98e2321a506cc73190d282e6398c88941314ec62d449997961262503cbcd093128165d18bb694072e845db4a0197462ee24ffcb771715002e0058b6693fb002c5b2446993fa11a455149fd953e2ad2289cd990a2514ae6cb85128a4736646ce451b9b2e367223ac475169d142623a8b4c801711d40058b5088ef142459b447593fa146c295852308ee11d457f49fd8a122cea4fdc5091671144e6cd85128e23363438849519afa25424fccd7b12a126566bc899493ef35dc4ca47df9aa61f7a4facd510fbd25266a78948926f35344a449199a9624da3f4ccf1123114fe677853e8ec333b43b087e919f11d863b08d0493e732c44f8cc9d13cb32344f1cc7912d7318c4aac4db189914ee60e853a8a53306c2944527982e149a4a9cc130a41136e296895312aa304426d8c2492ab2554619495392a6310224ccbdf0931147e5ed851e8a2f2f5c28b495797a61432296c9e10a5a255c5e8896b17cd255e4ab8bf493c32ef44efcba913bb2e4c4eccb7d12ff2db44accb570a4b2d0c28ec44d1661145656c8506889b253c22685250a3a2bdc56b8514889b1134591494f958622ae54f8ab0890728cc24145419462120a289c5410a26253c6d345138a2636ba2a0c5411156253c6d248ab8a2636b23efc7df1ace22ac6ae47df8fbe35c24a4c9491aca22ac6ad49498fbe35ba49bc9371ac622ac6ac49378fbe35b248cc9190fd233f248cc7611a1114fe29f87e919f514fe3b08d068a7b14f43f48cf68a7b1d84681453b8a7614f426d8c2c8a7b255461d453b92a63122294c5290a76136c615453b92aa30e2294c953188d149e293852909b630a2294c955186d149e4a98c448a43148429384db184d149e4aa8c348a43254c6214499893214844b58bee8a43255c5fe451f8a7e147c4b58bec8a3f255c5fd45178a7a145c4b58bea8a2f255c5fc450d8a7614344b58be88a1b255c5fb45098a1214a423b8afb0a4114262268b268a0f141c293851f0a2e2be2283c44d1649120e286893712921424241850712b11ffe01f893287630ec43ff893e90db202c2cb865f0b191fb66748ce70fda339c1bf8ce88fdb1f6449e438b926a0e2c3f6893a8c771e7c3cd863b0aed134e26884d3121624fa39ac86d127104ae1f080890e69042620c816502560422370c0010e5a1bfc370477b82ba09221c2c37d127a0e143bd454f87c2154c2a7406d87c201cc03649079262223c232893a822310641cf8111021123561f080a5011201b2437c89f0b3e17fa3e4c941096a1f223f5c4190fd5162648c8940824b24e4092886e85130004148839d05110f9620c8163025a04221f1c901127e241448385f51271081649c83e307ca0812137c26904dd11ce4a088e51012235221ec58912811006228843d08020cbc23944e18b02196c27044a7849225fc12644a19282129c4c784a081c7038c07340a3883a028a252c4a51281127624e8940925f129c4a043e987d224fa343c68712711a0e34189388d0b1a1449c46818d0224e236cc0070db10d961b2893c92370004370485590aa24fa42ec85d127d215e42b893e8887110c48d471b800a1c6a429c853127d216e42d893e8eab1d5449d44f9889613e2061c0c3126515fe20e857e8efb1df449e47798ef224f2046c08b125e02324e8c0010511271e3bd893c8ebb1d7449d47578eae24ea215c41902110d8e1b1893c86cf0d9c49e436986d224f21cbc42b072d173620f85cc938b0f8403640bd817a24ca063c0c7126502fe05f89328183030449940c5818a24ca4dbc3df00590b0600282c087d70fac49f43f387e624fa1f8c3f1127d0fbe1f7893e9367))) (q (q (ReplayFast.packedGroup 6 0xcd619a894a93e71f144f98b5896b722ec5674b598e6e1c2a567c727159d2d5e01c82f292171f944854b5180720f6a5a7c723123516162c28a97018d2d36077827a969717442ff4b478ff2240446e4a97952e24ca033c4df00ce037a055c0ab12692d1662f893b18fe32043b48c4b12ad2d0e4a08a7311ad2cfe05f806b01812cf614c843505e104160f5810503dd2cee14a82f8967303bc078894a966f0434091842a946f167444f85f88eb3250425a87588e13250448187088e0f250451b83bb0e0e232251bc9410972129449781cf0a8d1c1e2a38a3685571c1c155893a8a2b11a428a8ad3157d2ad613486cb0419267e177899f05ed286625c836492a30dfc1c587ce917b107c1ee47258ffe2d044998ab5155e1c9440387208a8315044a847ed8fda286229ec8bd0fda14f248cc54112311d863f6876093f71ffc4fd495394fe254a293ca7f0a4d16f63ff84830b7a2f12294ca7f0a51282653f8a088a131ffc28444778ffe11da226c4830ffe113223ac7ff08e914862418a7f0ffe148465944db8ffe29fc24184da915b1ffc24188ac8a4b1ffc24185248a1b120c3ff8a7f0a1a323a59ac4830ffe1c9231cc7ff090618e2599c4830ffe16f45df45078ffe120c28344f58ffe120c27a45158ffe120c28a44698ffe120c234451d8ffe120c28e8b9a93ff002c4ff4a258a8228923efc5410fbd25262a08948926f150449b4a1d917a287250dc8bd143514fe3f6853e8fd31fb467287e8966322f46884b2f917a344a595c93301da00dc0634b29825e10aa593c2610b812c960b1816707a92c8e49f8b218262083258fc16f02e20f5258ec7f51765275e3bc89d7138d2c6e0af83da963318044df85fa962f00cc05f4b158066293a589c2690d9624e40e2855696232e941198ba6961f0ca401c82f6920f241c4478b0d917624fa585c93d00fe131c1b14b099282199c48288d2960f159c3c84b058b3e16740f94b039a720e0469d4b0184c202a41264aff89061ffc27a8721100d2bf640089b095f70c94193894a95f324ec10b821512422bde2a182a5063d2bd603f80810eed2bce3948af18faa1f1a577c079042e07ca42cc933007a0df442c4ae78e2227dc3a38ae695db12dc0e581f0939f1a044e7867e95d721a4207893e95d322744484ae580fe24ca4fec6e9107d002e3ff89fd15d22d040d48ae500152ba6284800a835306a459648bd9a160edc68647ff95e6167c57a4541917a24ec4618d608907120c3ff854095cf367c2894ae588ee11d2375c6eb12792b8e033806501852b86054815b15b52b7e0ae8ad588ae10c243cc45707d10d5e1ae8357017d0e0643c887707b90dde1bb8381129520de054883695a72b540798ad2958b2b1442d4277855a09dc1eb40b181621f1a287c62f0baa143a56ec3d7101e16cc2e14adb809600c256cc80111b92b5e4618754806300c44db435b86620d6a568c45908612b3e45186d6959b22a42ce86d295970a4c564c2a713a12b1e01a89b6958b0cc44294ac382ba092a313c62b0b52189a55ec62b0b5213ea55dc62b0b32138c4da8600867b18ac1ee42b98f1e0cf43cb82b907b92ae66968d3c956f2e9434e8ba68983111426084f888d32abc2344ab58a8200fc2414ab398fe2ac66298c68955b34e443c8d3a80ab030c02a80be83532d4c0d48b5494f329e449d454b92761d9c2a54aab85060f72554c5ab10b60c1c3124aa7927e09d44cd83f0954b346c6964aa38d3e0f72550c9bd0bf909fe23685b504fd2a7e5bd8b82860b24e42d48625060a1a2254cc9390b521a1c1828624952f03b449a4a95974a1a7c5d347b999861ee46624a9385720ad44e342d385a60af44e342fd8d0a0bf433f4a9191462222547c7f3057e1dda0eac1d303aa0f520e4c1c703920f52539c90109ae24fa1fcc3f914e52a363cb82b90f1d163e2c7858c951716d445d846d04ff09fc3124a838d1a2a0a080c55507ad03ee56a8ad301f604041ed4a898b1a0f5a542ca8512692a1e0d689b2950b099406f4a838d262532540ccbb199d01be03789c4850b08941108281050929fe606829b181d0aa615489d094d326f4534433d92761be43cb833d0eb9298e53185770f25091e130824694c726ec2b38a62850717e414185fe94fb11fc444454b8a9624ea287c50f137b26f42fd4a7b917611b253cc70511721d7253bc44f07b529d6460800894e70fdc4a54a718d220f72537c8a30baa22ec4454a6d8b9e174c1eb4a6b97062e62534c5fd0bae16fa2a5ca6913b624ec29a88c30a9529a649d853511861d5a533c5550a310d6e1ad879494cb15643c04a638aee0f7437c8796860720fc181884694c324e42d4868f0d0d0c3618683010d0d1dbe49e85790aee15643b746eb8aee0f74375877c94bf25040e58a5d8972127a379c5ed04910a6e379829b1279296e21d803d05e125de10489770415296635d85e78ba21ad22f1c5e70bc60f5a52bc15907a922d645a86310c41295612f825294a717742ec83d6903b14c406b4813873e0e741ea43b7903a25041db8813127d29462f488c3110d293e179899905ed293649e855511ea2922525c5d90fd5292649e86f113c90ce64228339107d291e3fd87fd07ad2916373891a94871aec2ef86b494771fec51d4a4190ca219c1ee43b187620eac4728990947f12e425d8990947b177c44f88929477) (ReplayFast.packedGroup 6 0x301413c84a70b8a09a453d893f126a122c0a08143028a000463c8c4508ae0fa41f980ff0a8603723abc90518e62b62142c93b0fca230c3ab82e5050a298a39fc001120a31cc36e8ad881bb1cfc06e831e98f324cc0758bf2975b0e0c5d64c73868e238c49e4c718e4e2bc2635c935126602a43794c6781561bca5b0cb61127d3196398869a98c71194209888e98bb24ec3e2838b062a1194231845d127e20344434c5b8e6213f25b0c4630be92cbe4a0880113a911d65978475130a2d2223ac47516c126165a98b55130a2d0262cca271511315e2ce86f1107b20f44f3883e98a307041d78b28947f200451f42a38546274251bc6bb146d17d649f84d10be9313e39387f7117622744494a5d9282151c52e4acb82c22b2a626c93306fa00f44ae446f976e11ba351c6a312813126400870b11b909d6009800f127e0694268812f04e9311e1ed886b00fa272e035809317ea028a448c8911396221a622c8011401310e65d8d31199e305c5d547cd8f9a092a4e3c93d0fb2271a372c6e512351b5600081fd03c207544a086d512713106065861c94ab06fc52a4c3f92fa332a61ec8cd049130ee315859b0bfd01460288934987324fc2da88bb10a530de03f81ea986b15dc1ee86fb0f2d304e5d2822f174d131626284f8980b1cdc39c86dc94fb22ec36b4a05849225c412749d591c62752500c89f14f9264e5028a01174a2e9c5ce8b9113262e3a250c3a7096a12825f6c73911112d8e0e582529663075c58049d5928226444ea89b095f3044c1f24a1d8e4e2fb250dc7e515f11fb63f68a1c8fd31fa450e45278fd2286a28bc5170a4d14262848b60965f11d45b14a1d965e28723b0cb2f1a4114ee3b08cc719b914a62948a7f0a76317248ac52918b1232e2948c568ec31d84598453f99c214fa232c465117624fa26bc91509ae24e2232c465119624ea5e0c8e718252b2600a8ac893b307f44ec4aa9955224fa5a1c1fd180913fe27f893e946324f42638a30964713445a14afd920a24e44808a7316452b6e57e89409597029c56d439d873a2b2a379c5e90de528a61658a2888df00342374add843e2b7245ec3b3178114be3b5833b0eda22f2205c5310a5d101669c8d3b080a102a4ebc9d7127913061bd84c08bb319642c985d90b190a7614d829c8fbb27ec3ee49e193c224ca619c72718522fb25fcc65517f130c61348261139f273c49c4c2f8cc2197c616c7390e6e0f5a615c901136130a6222843f1295309e47488d6984b241446b4c23875e0f52610c65d1321307e05989c4983b2504464849e983723244e84c1991c6250260bccdf0a7d305626b89b08b97250440d85ca809b01344db4c1387ae032c2d78653181103164998033018930464a0873908d6234a607c0a912652b260d28ac8946728cc1ea4c0d9002238c4d84c0b920a1e4a604c5970b19301e56283dc980b078c38089d88c4718bc3114c0391e624a2600c6fb15160f722c7c5a50b1d2ffe0e581ee97fb23a432b8b9297f72b741eb43a7874e0ea41ea4bf98aaa25e256ec1e503b2194c56e40ab815624ca5fbc8e7124512463f68a1a868720ec49f433f867e0d0c4a5437586ea25f449e4479892211e40358bf3126a02a449940e5926a03944b1877097eb019403481ee97e724cc03c851097e31fdc45c8a3c97df332c4bbcb3119b61d823afc935009e1d7a04ac9771271024e049809903dd01ae035809503dd1cd601080191272098439a433d8c5e0cf25f6c73b0e620be457d893a97d7199433183d6860f0c1c1ee437599860dd46624be98042007c07d893297cf23bc494434398ea0d0c63b4be58fae16b24ecc8e70dd2246a19fcc77067e31d24d0cc75134231da417c9d90a791ca6394882e97c7160c2c0880e8d3f24e42b3869f17c31a144e1868297bf24fc1fe8129154d13fe45c84fe97bb055c0ad83d497b7167444f883e97b305d41ed4bd783d602440f84bd592722e3c34a8bd397322eba28ac933155e1452435c21510d5245e57d891697a30fa40a683f0979b18ac2d48624979722cc46085ac8deb1bd449c4605927215a43358604978b1cdc3e349798ad21462350cba5174e25e4350894c97830d1c14782c31591265e0b8800d059600cc4cb4bbf80660bc25dac0ef01e2101c2b04967976a259c5c78b988b1324042c44ab787161eea4cbc3d5119a26da2e9cab7152a0f72205c40b129514be2e9852e8e13043c0c846d58cae1c22155c2ab0da91b7e17a899705e50bf617e86850dbe1e425dec43510f52ee60da81b912952ede05280a707a92eb61bc894a97572cbc68f48a78d7a229c494482d905a1f1c394870a832f01fc0cb49178866245c59c8379070e0e5a5d4c99706d12e8e0978aa6974324fc22c83e890d324fc22c83f0881b1034434893e93cb160c2c083d692df01fc04089e481c3037c4b780e09737022c3c74b978b3e20f25cac7e50f1d2e4e48288dc97170dfc3e34af987162be449a4b81808a038a040c081126526fe1c0800307b5210642089bf108d2dfe333890311b921ee162887a96fb043410a81f081cf01140734b79807203025b8c11303d52dbe00183dc96db041c13a4b598e02246a4a2c4fd0fca1ccc4a2480990122d62381c7010e0525b649c820d12da08225b3c04f12692d9608781ea94b70df452d4b598e462912381c70307d12cf601c837d1679)) (q (ReplayFast.packedGroup 6 0x26e43b74d218996347e25684a49a33255c4ac4cd9815224d2494c6c3125130e649f890f180230e264ac6530caa0f5a645c6ef109103860708934984325044748c20979f1c4c30045c38b62170a366c6cd00112e3604383da8b1b16bc2c64b778baa227c61d4b078f422c1a5b4c6cb0d692cd63fb8a3c9567318449d8c4b130e2aca4fac5e50b5e32aa1e2c3c50dd2200c4fa4ae78dd227d254dc94915cd1c7e44e871f112529fe374877693f31ba44fc49f794e613444d847ff974a08bc5d3442b821e10aa020c883132100be01780408a1b143449f476b8fc21e3454186828a7b1dac1ee452d93ee1d1a28aca9b0a29120e6458a9b16d22f3c29e8a7f09061ffc2968cd88e4b2a6c5b4872495ff2da454d8afe92b3322c4ac45bd95362da42de4a11991628423b1cc8b0ec5113654d844c8a43322c54d8b69179e1482456ca9b16d222b2292ca9b16d21492599ca9b166918e654d8b690c7127fe54d8b691665141e54d8b690a0d13d654d84f488d32a6c234480796d2201a28ecb69153614724b3cb6913fd002e5b4800b16ee2e32388c9670e211d1e4b387469927322c6494b7596d22dd25b9cb6916e526de6458c94931b046c25b83d2808301044db492f928224bc4c6849e94e31a3c5384035806a00b2286c90f1871136e5b48c8b1536136c4ac8b6b0a192b9e4b387df15cd0e063fa8b8e85c72bac20e838085b70b6c171883e9a2b2ec45bd88aa993f344464f4d13913e177c4444d1191c601fc49e4d0f8456252a492c9250a2d3436099861c9a1725044728c209a13044c6504d07913a20044444bd982fe04d41ed4097812e015c5ec4d058a660f72091c6f119bd042e091810b0855340e22382ee9a03309c4a04b6b98be2684630496792ce24fc6c389111b11259e6c384d71b1121465cf8966846704cc26b8851154d08be119822f07b52da65b481cd16d52c7649c8b91173a2c7267fc86b12e933066968ccb198133f601d887a99f72eac69847338e5a1ccc1eb4cf9847e08945204bbf86fa2efa3b2c8a30ec90bee1be82fa94af058452b4cf78baa223a67ac94f12a52ef61ed8039177933ce14c82f885f700e417d4cf192d620ba677c26102ba02a4278825299db2a6c49a8ac115a613d248dc91b07ad33ae49d845d058a0c52674c1130211339e435820e953b145454dca9b01562a7264bcb851732325a672c8cb18d9338e32c865b07ad33862a1822915f5337e49e87d50fe533760b48a5499b7020403f8778911b22ec3fb888c87cb06941f24cd58bde1632669c2bd10fd119e0e58466996324cc0768cb0867731d419d8c769993145c5d78bc28a5f31d42978c76998f126c2498248998325dc68d4cbf92660304063837f15e9044609781108a2f2f3c28b4953979e254a28fcbcf0a3d281e5e78a0689332f3c24c44db979e136a286cbcf0a1932e649e88e90eed32d625d89b09967072c50244b1896213e2658c933006e25a2656c4d711b92a1649a804f150932ae4028c08953f2ecc4b38695153d178640285e09943131c0f54c9f897623940f54aeb881a2bac1ed4c9d86fe1f1a311c5350c452a6648785690f1d0c1649c830513762a623b6cc750eda31da64bc7f5175d26fe57589be860f0a0c18385fe99231e8415a8794991f12cc27c49e78e6614dc3aa4853927e214c4f38854991b1f5438e87ce87b3349c1ec8d2899131e8415a8792990f238c5a34c7d98ce17f263dc601136b26d42ff4c73844a08fc375465f8faa197a35fc6b90d7e2532635c5350c5e18824a2c1d9037a160c4a24c678c5a18c42c349bf881a26fa62ec06b17e531162c18af2988324e4130820b01fa251a07fc0ff07e50fd622b83f4986b15dc61a85670b75302e05489349743290437d885c90f321e449f4b7f83b207942e785950b5e31625b6c80b0fd51cd604387348f6724fc0988ba08cbf1f943d941438432084c4a540dd800203740a18b6d092624e439884fd0156197c49a4b6d8e6213f44f2881b118628f20a1c143126929ee20f854294eb021c0724143828622ec499880d01ba24e42498a7514f61ce451e4a7b8926037449c893314ea050c480880d068e24f4000870b11c6237253ac0a90cbd050e49a89330152126c24580dd127e1d5c0a089391276124c0a186f3100229d42a180870e6929d649f893b0d361cfc44f4963927e04a45b649078bda281244bc5650a9d1d5e49c8215025225b239fc457120d1a6e49d831f12c60c6a33dc92106fe151232fc2610b890a1644b88b31125051632f866107ad037606e8933015224d206ec49b092631ac639890501ba301456c40dd81ba316c49d8141028624d4142849304f203743e2838b18b631cc24d84930282050c0a28051062a119433d84651276115c40088868cf724fc406888716fe1094124414581ba316c0a187c706fe24d43e2838b18e624142498141000229ec49f81451266241401f80d70dba2b620a2c1450b8a199c56c466b8b321a3c31585cc8c7f24ec231804f06290a160278c5c84f309a436585c4828b24ec060889f01a60c5423284571115037663989050936124c1a3893d000202ac633873f0e72160c13c84a70b8a09a414280dd0d361f5c3f28c67015624140de858304f2129c2e28269118629d417286211882298c31f863b181619ec56c40dd81560004249849b18ce1d5c33586dd0cce) (ReplayFast.packedGroup 6 0x2c825e9cb8317a62f0a21bc4371a5537263ee872116b92d8e27880a916c529d649a80eb14e9371e49f812707fa2a9a6e1c2151b85053e0a3814f0d3537164998bb707aa01b402c81050ac214420b2c16507a9370e08c81f096c705a41328b6293df235c4f78990975f2ebc28f4da79196369a561ca9d158537064998aaf19d936fe64189b69b7b33d434a8cc09b7333044568db89b771da46254db98d2a33d2561c7dd16b91d2e378874a856f24e449f85b504fe19fc15b8686861b02a456142b7856e0c326dbc0b513d106ee54a8b11037536d61db892c9adf12dc0e5849e958b24ec63089871add1b3e134824a80131f9c48686cf001127564a08a2713a90c3642d8ac5061a0f72291c5d300061ffa289c5230a2535ee393888a93b71e4c4ed879094c307845304d1f81160382554c0a912692a261ba882e94cb24e4365865105b129860548d7a8d1f245463641dd83ba235216cc9390b521a3c53042d585b20b544ae49bb8f4229924b8c5e3151112ce2598d1e8d1326ec344446782ba119c4b88aa89b67078412945378bc60f5c29b86cb08d9291e2c1858113ca291c3748b589b6302ac63c89349b5f194453886788a57157c4b6451b8a3614aa690c93f0b6a3482530c689137629825eacbd5178515fe2ac85670afd36b64d4849e9b5700d445e81e095cf200c5734d7b82a235ea6d4c4690da1369e6368da599062dca6bcccaf12d535a66bc8ca29abb12e403f81ee9a3f12b459c45a78992347a285c2550a15164640286630b22169c66a4d359a2e2772017c02f07a932363f28c8c9a4324fc487870510a53456045868a9a1f2bd40f54cef8556214a030c04500c133865bd8b830fde35a2667ccbd199d33065bd852519ea0e044ff4ca783ba329a4dcc9b90ef932a63d08794835f06bc13d422799c2089c57d43c58bde0f141f64ca7927209ac2b94bc9974a2e9c11a8d0e9727357449c41bb83762d4a5bfccc11a792be65ee85be942334e44df8d3a940f241456c478b917a15241ea476b980a2e4a1f2c78b0fce1daa0efc1df00260f92237c013002a11ba372c7230dc919a610f866916fd0e7e1cf81c715f1265e008800f132d14a65038528893312642944a09940e2822388c4991411148e38885228a371c4428d49b7936e28425bac9b719512dce4db8ca68a1314245ba447588ea2dd228fcbc90a3d2d7e5af8b72922f10dc48b4c97815226b2497c92f1281128625089408dab078c36a4c739a4225025b3c1d719dd2b261208c7294531f9449d838b16ce0c624f3c9e7127527660f189d893eb004456449d593aa25023fec7fd1451194e32989f48b9f029c69a458f8b9e163a631c89f18c516ce33187fd0b66292a08fc59f023d140e155850297b3325c68a495381322f6201ac15b0069253e4a789529b4724e433285690d961bd25c0c93501da2e026d0c08907a9367e0e88d9d80e607aa6cdc07311a921b649f890f10d936666678caf1975274615089d0825701dc0954a678ad2299a038c08500e127fe4ff89529b2f1cc444349cf9272243c36589ce9b2b1b2c32886b49b27251c034820c8d9b2424366453d8a7a1c6a6abcbaf1249325e6ab8c969b2332bc65b471b8aee290438d83dc9b1f1c2c64345bd87ba001443545178b7a145a6c6c89d0de220fa497c4b50a8e24ba61cca4110b929e63f28a789553072c127486d955230e2187c5b110d9032e06585bf0ad230c206fc30b061e037a3b5c76b1271362e40387ee9b131f641be887e992709840eb824c929f22b43fa894e90571f5439387ce905320a44154b438e6e2d0a38dc6fb0dde1c6a4e7c5b5139d32066408c929b0f24cc01e80c09b0b0edc1cd8c20935b2f744d64d8393d236062c08c2c9af3314c6b74b698bd22da26abcd79175d07561ea81d516512ace5598d569aff04a41ed4d7d8a8617c205ac7390e6e2f0201ac0b500691f8e3e887e30f9d35ee13282529af31a545c84c7598ea254a6bbc59f107d35c65ee82489a631cc44f44c778ec234c263ac919129d28a63298a28968b312c49d8c61130e34623b6cc7518ee1db429e49a1992626845a24d6f98d231fa6b6c2570392094a6b5c9e518e135a668a87f5175d125624a847b03d5359e3ea87270f8d096649c82590a152f1e5e3851e9acb34e45758d3a931b0e6c1c8898c9ac70fb4473888e96bb2d745b949e9911627a4443415791ce032c447411182ae044259dc323167535864a0880113a9357e0a181ee9abb09842df41bb83762d5263fcc7f1925356e03c85428ac7158c2a7451588ee11d45ba8b8910a22e1428a86d1100d2c9e0e781d107a926560548b2692b30c8c1604835900e2e123bbc839106a1dda48cc80711551d1e48c89950e8d14be4ab852f12b1343662a8c68841334341044d5998fe355e6498ca2980f09fc6034d558ffe00142e94d15970a2e3c5ea8b991a29354e65b8bee9aa3238c46e4bc39786145a6a7c3db0a860b026a6c807170a2e62038c071138900ee01d832905e9352e44f888e95d31fdc5744d479566324a4b0c2f912c20bda31cc63912a5301e5548c06905720ac3f94d458d962af269bcd3905c634ea604c9e518b518ae315859b0bf928a62d98c08809301240538a289a6b00cc0164d2f8fca1cc43e74d2b8706323a692cd1912d526be05489ae9a4716c42ec48f391e623b44a646eb8dd6)))) (q (q (q (ReplayFast.packedGroup 6 0x2abc499893515822b4c66044318fae2f9a15dc2bb057a1b621c0ca9d13f62d245ae86d1100e33845bd85250a2e0e0449243af88762b7a19ac2850b0d0bfe58f89ae846308c469a8d3e848b14cc58c4041858a010209dc4d10c7901062b8833500820edc61040418ae20cd44e9857112820cd4474865d075e04ec22e893f05fe05a402082ff127e15c419a83af08ba24cc49a804f04ca2adc61384d71b8e02a42714041886a10c412288d70082135c3e387c51b8e24cc1bf838b0be2150c5718a8489c724d449f806709be03b42b083a587220e8e15283f285ff24cc055893f0ae2250419a865d075e04ec22e82ff015624fc19a86bb0ae225041d7845d074624e40988c2714e60f8c6e38bd110d20aac49a804f04d6158453a80e30f4a0e44199838b0116000c3ca85771146174427142ff886a17c419189351a02135c6e385610ebe0bfc1f143a38ae2250419a88e9041d0cd62b883af0276117449a804f066a09942a683b707460e641d289a7127e24cc4d28939126a25045db85a314ea24042f88543124e26c408c8215039a19e22a6c5710b1215322d1c94112022bcc3ea8ab70cbe20b418a80e113de2104155808b0eea14622a6c3350a9a1cc427e454d926624fc1d7854d0d4a24d4132804f027611742d183350e4e2bc22d1c435009217c42d183350ae2250422e838b137e0bfc1f188828b470c5407082a71b4115362b889411272238c1074335926a15c44a083af027602ac2c0858312660cd41db8399134e24fc4d2893904d629d44208901039a1c2c4d8870109761b946e18d7c866b24cc2c18581126a15c44a083af027610d46ee826b0a9a160c2c089410b46117419a454d8be20ca4191886b11c6289c2a64ddd8ae224e42c189410b0211ac58445a38b46210438587010dc90cd62c185811282238c51389f7066a1c2c15586e493ef250447189f69ab701cc0634883928227cc44189269a3f370c4e54c45823607aa196cbc9065a08aa4fbca27132121064a085a31081254e08981f0901324d42b083db010a0392038c3d5164e2edc03841498632052418a457189e215c23a7c2ab0e9e0c52381c1191ab515c61d783a108ba05a421a84308a9f1fe449f454d928226444d881cd15f90ebe4998935009220244a088e30b12083c49f8939026209ac2a783b7075e0eb44d889f7123a15341ea454f90122504471820f1272162449f8131126624d4024813b08ba347c2a7894111c6083c49c8589003a0ca45148571065228a400e894111c6083c49c85890de21c0c3dd4571961e1f643e585830e0616043748de68a9f254c4a088a90ae231142a749539bd2084c10b8219042a21ac2a18bd1054a17c426a8ddd12a6245a6f4c94111c6083c49c826b15fa30322a6c54d128d379e5138de58e16264268fc941039a247446b82a707c531463b18a129013202449943e79a4e0f9c6944ba788662e9619385f0886f139c21b49bf87161f12404cb631269089e1918329044d1ece5938a5c8a9f2504471820f127224d4135804f0faa162449f81310de2117419a82ab054e0a9440489e50e160f5c2a28b2307c2038443481650116021c0d0854f137e04745cb856118a2347a19ac20f127224fc4a087b307c627dc46b866f144d0cce0aa823583460682115cba5174e08d43ff822b06660cd26edc6bb0b3a17fa13dc59b10ce0d120c9c19304f516f62de84548cf312ec0f8422d8ab219e2113c22d044d36be2ac8dae9ba70aac4404d1f976e137a674c8eb0f3e048a654c4cf07121412176cd1f0f210bae17582ed12b9315e31785fc8c031afc300464d8f3e19323bac7750f21308e47a8c22984b2cdc15283da860f0c1c422413b858a04ea611c8a918ad27566168b3493a7250432e88e913dd272e43589cb07b5210648089268d4b070467445719152165440586a4841f25043338c24827704ec499414784d615c209dc9d30b1204ea09fc2151bc9011e02383188277376c4e98941127e04c449a826b009204ec1db813f18462c2404488e3123a27dc4a3413b93a6210422e8ddb028e24d4024826b009e274c4a0893f026204ec148891d19d22edc1ea80890f4a158410a8dc315fa083c25d866711ad04ee49a80491bb609ac4e98941127e1174471813b13aa286c57e8c0c93ab117414d89d31bb6051c4a089350092238c09d87031bcd21064a0865d14551c0e4a088e3126a09ac027893f026202ac2c1858114ea27545138841132226c44fb870b15fa2a9c6e98703143626fc0458ca89bcf25044f98a2a984704fc6114de5842e2ef26f1c89f100220fa09dc941039a247446b813b07c519363cd85770a661932613c9410cba309a2c4c5891281051e0b981471bb9378645b894c981b30344a04ddf828607ba6eec93f02620fba6edc9d3128224e4482866711c6235a10ec21d15f52fe62c08bf8957318cc0d049b990062792118c93f1a520ffc55c416d8ede15dc4dc416582da0592116c231045a0f6a208c4111365375e3ea8dd69bb323242184dd78e4e1f3a6eac3ab0b4d374e49a8939012a1e94076886a9ba324e41358d2a835706ac4d9439781e20e5a6e7c1270341193632685fa93a724cc5b189348d071a0434189d3127137360e8806c939701e44e54bf18e622fc26e5c2ab0e0a0c6a1a6c36106b2127a14fc29f069934ae49c84d10262251a590c93909a2) (ReplayFast.packedGroup 6 0x27524e8c94109a212721b7cbeb16d10a3614689d08307330c1b78cc481472cb40c140479276150c231804715ed02462a182a5063501f649e809300fa024405149c9864627226fbc93d00fe12e46fb4e37916622544474a518e62294271ac9410cda14e24e0c9410cde247a3fec8471382210a301c59d0c0517be2f787fc90e721cc4a047a78f4e3312719c3230652311a1dfc3bf078607aa718c0f9032138be2f488bb110d38b621a8ad49c57227c21a888e976b04641e94a2f86fa00f4517481189ae241425245c38cb220442e14409896e2dc2201cbb50806102459c4e298e4e341a536c8cd0f991636536858c93930a5417b45f7939217da713c0ab0f892b1e0898017164e12dc5eb446789e2119a165c021004624ec1628543054a115c34d416182c20b2c56347298fee2f6a2eec1bd0e521772682cd05154115fe53885770afe0f72712c26904ca2a2a3ccc5670f421e62711c93f121e1c1442a404d815e00cc0264e21838a07c270fc5df1369387604085189c37175470cc80d1176223a356c6ad1275385e4738a3c9c1b29c43434873900238323dbc8f50d261edc43984429543175419e8aa09c2b205c0018a769c27167444f833908fe0c1a708c7e51055092e13486cb04951be62bb86f917cd1bd626b890509390c1649c86f50ace243c2da830504fe0f7452086fb10bd1c7e461871e9c1f01fc6904759928207843ac4e0d91ca264238fc8e70e3d382e23589409bab06fc2c185811baa1ac44fb8df31279375605584f11459190621d803d0c812136693884d1a510ce62ce889f067136d63bc8081017d36b649f84d107362f7a57bcaf707b5366e45d84e49af32f741244d5195fa1e3a666c977103b35e466645dd8bba2072680c5711302265246cc94110022362573c90519e11cbe3978ae699ef25046d684a299e320046a84ce98bd2249a5aac5d5124d294e52985f896a709ac02781a094e713445394adf9266158456f83da95a3136c678415582aa2b42488c1bf15dd135e26b8911127d2a564e3829b05e1260e49e8221047a15dc3bc49138fea2a5449c45098a122d4c23a8477165a260c5aa44d9927e24e448984d885430a8449d4a7394e625024b8c1d912e105b60b6893c809b00440264807927e24e4094896d026a2a9a283c507100d1d961d083b707362c343b24be1918633da3fdc7fb1a0126960ae89a495cb1aec5724ba7858a2e9a594cdd5128123161d58db48b4f169c4a046cd918a1b32091c12312791d6e1da81db165112764a0875b0939236e5f089388d13236c4a041dd8692077218ac73b06290a26161828880df0294037468792721a243434acb99d224f23a7c38b0e9d070e0e18d9a859f0b3c56541df801e077a53bca77198530ae61589409c1300fc05f4cb9853632e2703c8011bb9342e4008d0a9c0b318c179453f8a7e332c666897d193625aa701c4bb06c937de6fb893c8afb1fe4615454f8afa13442a788dc8cbf197c4a04e01883e205a475c8eb11de25326ffc465111d29ce5398b2313d6234a6f2cde51281259649d831d12ca0c7a087c59f021e1b4a54dcd3d1ae62a6a6fec93f07e625ec1f74a77998a0dd453b4ba1847e089449f88bb174137ee19e85fc946324f414c8a309bf3024c4684df7851e0d924f0c0eb13c10a8e14682a28dbf10ec36f42599272071412c4df5838a050c0f84de99bd224fa448c8b90fee22426cbc8b917c6365a4dac9b511152c2658489409be702ac42c49d39276118c02789d30c7d37c64008d1288e313f423889348a7b14f449d4ce799ce24e26f7c9411613083c4f58b089837306c1ea41dd80ea077218ac2ab0e9a0c52679c43519e537b6045855685130a9c1444deb927e06946f4c2a516c1379e2a1822700fa07ba548c5df1521377644e89229ba72d7439040ff81fe0fa26d0c4b9039630da69accc519861b0436187a69a43072c25c81048f5f374c3c847a78f4e1ebc4a64ba3927e13445d149278fee249a680c6e716b10e8e2b08bb5074533f61bf8c26814324e4050801f1395053e49d814f064617c2241c521105e120c670c97d19350e9649f83a507b5028649c886b07b607c4050896c984f24cc01c80ed0181201e4038bc297cf1f943f84b9b80fe24ca3b8cb9b0ee11ab63f286ac97b333344bb4ae595ca07aa150c69b0632011402583db05420f52154c28f05512ea63ab8920973f24cc1be803312b92bc649d875715c70f6c2a182a50d35026621d8019003633f2048c09101312b7e03d80c2810b0e8c1ed406f810a01ba4ffc8e5168d27be001857892e316c44b8413b827625024e9c99d062d273632489b593da22224d3c07d01260daa4d2c5ed124f22ec447482d876e22444e68774809b2c940264367927a2ea41b34099927a02645d4882c924b2e0c58e8b9f153d220e09985b5128d21a649f88c71a41210649d87e50e621c143aa482d813202441b34807953a27ec5a48b5d170a14745ec83808f4b196c28c4775913e22222cbc08b0f2504062cb81008e032e444ff46e580e63112352c93515822b4c59946018e26174430086bf136918062e887130c0119e61db839b1b19197e33388d28a73250448088d284bb11fc44940f5927e204c29c4043926a0e441fc804304ba03d426f45a3928213c452f4571837e2c022a6cb7b12722e443fa85208a2f24cc03f8c4c89c7)) (q (ReplayFast.packedGroup 6 0x14c45664c078da224625e1c7e50f89173627785cc97632e3c48c4b9d92721b2c33f433388b20cca5c4c93917221fd45c3cb99175d2b5e3988ad688d311a45ae8b5f130a36a25c2ce7f1ca12b0e596872115852dd641a8720925b259c49649ab94a629544c98e7d13552dce5298a5513262c744d543a3874624fa226ce7f08992bfe6428b7295ef32145ba49b7990a26da505cc8316e9245648a8a0a958f245463748cb9196282a54fc8cb18dd147e5d8851e953b2ec45e145098a122e1a533c5091711002e284800a88eb11d45c34a5588ea2e22529c47500151fbe57f87ee91572bfc45549fb95fe2e123eeca9d0fb9276e54e89fa88d311a43ee4971980e24fa371c6e307ad1ebe57b893a8cc7294c4a0458d992a163229bc6650cc614da35cc9db0f5d1ad610f89708857174436386b90d6905660ac842a8afb15f44a04a0d803e393a29cc539128127865068940914f2784499474390021d0a3a4c8f1114d1be612086f8809b0b1c02645dd83b21772251cd0b12811126251894086f70dec2244745801e2b1a32ac65514cd05b629987490e8a05b23fdc7230ff524b64c9892c9413396c5dd8e79171212645e385711cf926ae5e38498925b26ac24c4725918624b2388c5e91a61083e1078475153a27ea107c00b1ba639cc6ea8a09153e2dec6ea871117762e74504872514aa083c4728940953f2e3c6e48a9e9ce739ec5048bb317122a7473a4dd3970e264c5048925158211a44fd8dd3155e39ca73fc46913f539d64fd8dd3155e39ca6e4ca9d13f639d46e94a5582d213c46958a548e4b37245c48724973b37543888bbb0bbe34c45ce47258e4a2e144284dd59cf22b0423489fb1ba62abc7394dc98ca21aec73f8a9d1b922cb46ea85e69cff394454e89fa976724e45c887f517652e765ce89349cfb24e45c78695176539de153831a973b2b4c5ce847708ea2b042348dc91cf22e245048851170a2abc57f4e71852e17c25ceca9d13f611d40058e7d1ce239dc49d8d2b00822e7449e4e7d9ca22e244c98a0910a21c945c24e7b972224e400587f5140539e60058b8913252e7642c8b2c953f2e245ce8a9e9cef39c454e89fb08ea002c73b89fb1cea374a73bcb89132628244928b1d16f61aec32885e70b06160444f891a9ceb2abc739c93515822b4c2264e71953a27ec23a800b165a2eec3888993171239440a8893517761c440548e7104c21702738cb8f1272002c50189930d2a2dec5c34701985a224a292c5250e01188e46386229913160c2c085b1117630b470b45b18b62112a3becc890ef92d662c089e5185a2d62737c1c51b850ae614082b89cdb231c63584e507b936f66fb83d496cb01fc25c8b648ee3137c1c5877096cb073c5b247019b7a1c0261bc561017604125dfc299177d1b9600a800d164e1b9201bcc37022a0f6c2b08036915f22644574e6b8af6161c3e74135826a07c261fc97f187d39a646385369c7b1b0436c4ca1804200644358079037e25d253ac9350152098453a4a5f9282151c52f45f9926a02a45c040c5807e00f42fc407b92662edc2b0807b01892b1629985fa903b326c4bf881c9343194435b8e3c8eab1cbc604428185021d52071cac5134231fa02bc07f1941014e029805701c5399e4a084b70736071409d4e65926a02a42b080e88b1b0f5c2c9858c9cc712e4254c4f1075612a2640c4f105fd255e63f8c8116d6255a730c07f0209397e1c4850588c2141272bce571279025e04b8b14946324f41be8a309cbb0a9c58f4b61927e0a9c5b045f78bee17f272dc475153a27ea58bc93300fe0df458b442b877610aa25fc07f097d294e48286dd11a5270e63589c30c45078e0f181bd115214c4529412b8d760932059c0b302551a7626b8901093913be34e821b127113561308457071213542774e5998c224ec4c38a0e919f24e426888ce9c4304547104e5786fa37da01bc037019139560e4806c9ca72edc06447cd82ba1f32728cb410e4238ba4d5c925178d128e25189ab0c7933563318cd49c9f00640108c469c9b338c52c4e4b876e135c24486889c9317a4700c8bb1125352e2f48c4e98db380453b4725958224d44998ad30e49279e49d8705118e279a3d3c7a719852e563828b94896324fc15283fb1bf9112627484490961283625b839b0949282e5058a0d16d631b2368ca9d0da1219623288bb11862f4449d81a316a51ff645d85e91a951bb637688650ff938be5a48b5c961b0edc444889307562c326dacc2d101e38ba65ac07f03de357465a45398ff214e23f9c4c71b85179e36585e6841324f43f987d91b69025604a8208832f02040cb4e47920223724f6c46508b21744310426384aa098c4a5485793ca13f242ac93f10ae27b442a4e2d91861cc4445491b816a2fda37bc2c51c591b8e37b86e3123539161528e3e9a63230c6984bb3973a2eca6eec8e70ee919ae3938ddc8b5316a43354e43926602a449a4e419282075c4e84e3f92760c7418b8465172d38f636286b49c772dec3fa863896af2d5c43547138fae1f443894e3986fe1f2a42fca4110bd13161bd84c495d31c9c57446db913e1b6a3a1c89f0e85386644f8e18972f1cec16289e89087167c5cb89eb108534ae49980a912691d7649c81311a56251c26b88d28e6b1cd449c463f92760a9c31f428185021d72538c3dd14e2159c3454b699176) (ReplayFast.packedGroup 6 0x1944516408380ea352c0b28083034e020c49a826b02aa013c03a8165127e04c422c89410cba23944c887a508e6202c19989e5010e2adc07040838bd204042c0858312721b2c32880750aca227439388e717820a1452288930c32230434383e501062a0a080c155126a013c0b282cf127e24e46f783ab00ea34ac132872714c204043e382cd068e32c41bf82a3114e226c56f415580ea24ec38e81e30b0616040aa871e83c701d449d87e50f75069e278885c82031c9c44e89390ca2159449e8a4d11ea1bc44158a4919be359c3f087e70f061e143c3858313b20af447383ed02022a0c44983931091059603a86bb0b3a078c39385df18f618443068e170cb63a22041c7d30f9d01d603a8083126a05943fb88bb0db50596388893b12720594138893f09a208d20d0c9390262329a0b2c5e9113e376c308860d111e27a440188050e7236047264153927e06945b083d4810719440b2803d0ca634ac04180b51b022fe42b78978810724d403a85e913d2230445988bb0c22186404187111276118c32886cb1a56194c0b2827102a624f447a86bd034227944ec82ab13a60e2c4a887cf1b0e1f440798a830d1a1a1c73585ad026223f4221887507dd068632885e90d9634ac4d089bf1cd62a1447e86931a29054e2f489e911761c4449d8d2b04e20df46c380ef01e222f40a9804f08c600f40a8826506f636cc2a4878b09da06940968403154e06840d38c3a810724fc2f78165007a194427b8c2d1b022fe44bc893d1a56020a27bc93f00ea22ec4f441658ca201d435d85df113e376c32985e70c22360a03ac07504e105562f186130c2a1ab203ac4f100ea275449f893500920eac21d81550592298203ac9d5127e24d40b2816909ee13c402784590bd2227c6ed8075025a099455c4075875617a444f8ddb008224f445e89390ca201241ea854700ea078460f86f501161b2c304867e89ef24ec0b289390b3a1aec2ef889f1bb60a0c27b873117861f9462d86bd0fc61cbc60485830b22385c45888bf0c5a253447e8a6289ef24f42ef837d1a5628dc03f84f682cb1aec4ea893f075624d402484590262183c0208b610ba224f40ee816507aa2d4c3ad863310dd183e4ea893f08b20eac2fa893b0fca0aac2ce86bb113e24ec3078ad693ab1aec4ff89411d1a275472489390bde24d45238049058a296c1478a60948f24f45fc8c2d148e2e52530c4f114c139264ea893513fe2d9c4a049d58d76167444f85df0bfe1fdc27988bb0c1a39244ea8d810cb62962746cbf1127536f61118c6c880b24f41be85471b7908d649c81d7127e04c412f846302a2013c01a85731bd608d207bc40501ee2842198c33110913a2e55786a49b2b2abc6dc421d843a150a085c3b502151d2662f893b0d1e1d22634c75b07a91f8e39887e2972b17a46ca40e398aa31a4071476d8046008419d42238442088c3b64a798032006c19d47a5927e250446b83b109ae2f423a4cda51b762bfa138c9410cba21ca047c08f04e115963ed87488aa315942a887a49137049c199415382a6173a35ec6bd113610c2517ca7912751b6640b8bee8d8b00f41be8299145e267468146b7921e15a45ca468d8d6e1b1434686d89d1316045214bc38b022f0a6e9c3b71002127211acd9304690c1e2ef889f0b3a0ce41834d8b9b1625da61cc95719452d265a48dd2945b2a0c343485d83ae34ac51644ff972230e449c4301927e1c1445c885d060213fa4ffc65d13fd2d2e5c48695175d183e3078b4a971320d45c44e8799363692742cc7f15ed0e76166839c9cf3227447388889b8f371c1d24e7592ee27ec5cc46478c8e205a503c8e5140d310649e837d00ea3102629c68f1cf12bfe6298afe987320d473a4b87906a362a323c6470f4d2a3649f8a8d187113765c18b868243048426e4d259a4a20ba57fcac715fd16662cc8c7a913322c444c888a9b4f261c6d34c41927a0a6425a836485a7075c620422d927a0b4c1164e838bd21c7a57ec93910d62bf2443c46508ae221a718c1151c6131d649c8b910fea31d2740cdd51a3539ee25b8d1e9cf3261c6d24bd38fea2f4a73acb9912ef1fd4664481d903a25da287c5330a1d225e32d889698771334264894a8dff0e2c5c04245915230ec19e824507b90a0649d86ff0501286603f8a18828f051c49c420b84d21b2c105484191722102738c73b07161f12443c5e9110d351639d837f0f8d30fe73e8b7b12492a7e6298a9e919f014446749a98ba235124c0c721129d255662a89548e1f240c387481d987e20721f7c93f07d626a41f74929899212b425448f1915223c43ed8928882306c4208425184a226041264b8d92722e34673476d8eda261c49d4d5b8e4236a448c4aff9b4a2bfc5b58c6896bf21ac673808b1aa11e2649a8089009e15840528788930b01341ea468598fe355c5584683864639c2129c379177105760ae825285eb0c8c14b82f48c2f356c49942bd8d0a185c34142b5856a0af434147dd8fba2d745af89850da1132e26584cf15f5322e1ee8a41191539ce2a18e638072293a72dcd8b19922a74727c7f5176137564bb8e151995374e5ae81a908d13726232845d111d342e1d682a710f1233e027861c83b7076c4674c858a8e2b323dac7b50679320e2bb879098df295458e47ad928213c472047a988861eb43d483dc959b13440e28e628a63))) (q (q (ReplayFast.packedGroup 6 0x1dd2021c16900ea3364021825f0b81010e02189391282241446c41cf926a2b0456981ce82d70a6c14c859d11ca378a0b4c16b02d2010c4a083e9900221cc617877482ab34d43d381550c962b12199c52d0a250c566a486ac85a312bc27c405987a20162167c59d113e322a142c90f0f2d07d644f8b54835703045f98b50835302a432141a183521f720b3cd49126d054e25d8c1c824f077c0a940f58d2e318205bc80313f901964a4806480e334dc6368b7e80cf345c55240658bba1bd202ec3b70ee9010e03a893504ca02a402185be80b30f2c2f8404380ea24d441b804300ce13c40b580f51896059c0b182d119ae25f4657878915822cb42348e7f1776261c107807112722e446378bc71196049c39887370e7231846728dbf1426017402c84d71a9225f4657893515a6167444f883b0fee223c427884b1a4e0d1405b8c991b4a2a0460b87e9143e178c289856f126e350463b8bef196e328c1678d4680b3049c038816b0e761e2403a893914ea0b4403384e909e2010c49a804f106e02a42ce889f0fee223c4578dc9116e064c03286f900b20c546e580ef01a2150c26582d283271f5c3618c02824f010c03384f102d6227c4da40b78a8e07742504071913e1e2403a80b714ea019c02182d1121e24d441b8add09e205ac02789b5185a19542b487c30b761e3c3cf879b136a1cec48787f700e2372461a8a7b1b9503d64518727139902de44f8075126a20dc033804305a2243c56e816b09e226d439b8739185a325432a85690f8602dc61a85bb0f3e1e6c038c59d0fee0a0c44788af0d821b0c6f0406780ea24d413280a90b890176474880d028a391a02cc93504ca1d7c072838b0b2d010e49a878900ea099405485bf02c6059c02c8075126a02a449f889f04ca16fc0b3816b16c601741db804280bb222402181a507c202d202cc93f127206840a9404380ea24d441b82d10f1202a449f8b6304ca17142df816b0086171c630898700b201d449a80a90f1224fc16888f504ca171427484ed080a013c3ea8e1110561bc41c58af50ebe0b5407781270c9e0c9c61d40599896083c507851d1a2e25f4657816702c613a42768d4919ae072c6948ac11cfe2cb42348a5515a62eec5578059066621445e38ce51b7e284c2488a1f0bc6144c2b789371a8233ec60b8a811b4a282c64c8d470972151c09d8bd480871e2403a893504ca02a449f85bf02ce058c38f8939096e0e6c168816b0b8a13a427681cb16c6118c202804f106e14742e3804300ce1cec0d580e500e218f402e8985054e03d418d83e907f2089c0c94071896e059c0b184e909da072c2318935009e099405484d7090a1dc414482ab00e22c9418d8073044e07d42a141ab927e0e6c27484ed015203440938485051237345924067927e0e6c0548951184e31e4142848505122c946e680d10b91010e49f839b08c6101449a804f04ca02a43af89d300ce010c07680ef024e0a9c1528c3b164a2024193843f0355171e44f859d0fca1cc43e789e911321f5c45f875117ce01962d686c10b8e17fa02cc463126a013c13280a91a7234ec201840f01ca144402c8065130a18dc2a18e768e3f24fc1cd8463096236b438f47898f1213c43c8893a8f2f1c143f287988f1301d449a80a904ca1712202c93501520e1c078875e85a30b445b1893485a301d41688935132a24d449e82d103ba058c0b3840488df30b450042d1926a01d413280a90b7e24e41688add113e05ac0b18167136a30b41f0840485a301d43cb898f126a1e2449f893d04ca02a42df88bd164a11bc49e807504ca02a42df88bd164a0df40b381630a8e13dc231804f0f16172416882dd01a21e4418c47a586e225623cbc075126a02a413285c48f1301d449a826501521e242df47918baa34c23c4c93b02d634c21b8c36d06e2252a37cc7970f220e2c37c47619a5224fc6a08d431a7234ec5568d2d081e3a0238fc78902a5068e0d18dcf07b51c3e4a2846a8df3022c54241a9835238ba37bc56f0a251bd62b7851a8d6b36044bc8c2c844732dc1118d5884d711a40d4826a8d5b178c6a0851b126e15ba322cd1b0c89166662f893b141e36ec4654155902e05542cc453b999614ea349c9dd1a7d19fe3b08a208cb71d84699464797562882322cbab1a65186e65e8cd08c3332ec50b461599763342309c9671405183e52989928017002c4c9460d92ce264a304cd73144917be6b987de8a5b35cc29645e39aea28922eecd750fbd15be6ba852c86bf1f141af87c68a33020428c407b802201ea041c221010515963d9894080fb2fd4035807c80c7018c49c451d8cae281a169c2d3127113de50c893c88e71c3c49f439987321bda22cc1e50d691106199851c88231104208444d9a1624fa0edc1db1271073e19987ee82b3073c0ac43ed844a1be2026c00d00990f962c185dc8747314c3a443338fba27ea167cac1165a11a45578e74857b23cc3d442a398f223420fac11903e90a1649f84631b8d09ae2268b5c846b22ec2f4888e824f24fc20184630746049c55341e39262227a0d3c763142905963938e7882ab205c322864680c7022403185568203210449d4083847e36ba03ac0750aca0594041866b0e4e09c46a585e9076e200c402893f13d2279430d8619116623043e381510faa1f4c1bf8d2b127a040409884d1126a229c43241019272) (ReplayFast.packedGroup 6 0x288c2f1851b0ade059c39089f91549032e49c804311761fdc2da87fb121e24d40548a050196092c0e6830493f32fbc48c89f88a632e3c49c8b41165a3652186c53318ad04ae49c8567047e08842da87fb121e1d4449a8c310d2202a418681cd192a04ac29849bb91ea1f5437889ba94c309840eb82470256175c55d4a5b9a0224d2065c5ed01951d660218d9b1816092a38bc6c90e2d196e32d8248873b25040b8816f0a8e0e743ac4a53970a2d0459687211b523532526c97d199d291e0548934948b0cbc160486790ce16a2154c547055101c640b807093f333d44fc49039282240c3fc889f14fa30144254a3390122a92516c7211429289e5f5856307ad002e0d0800a944b299c00541a18342299a510c9b714cd28665698932942f2fbc4e04a15970e284e4bb8bb11539282e3b68a790ffd27360e58bd69383305c63b89cc8d0b1a1465b446f913e1fdc70f89c11c6a1cdc237453f995e14fa3a3ca810fbe25f43a3453f91e61f7c65b853e940f345c1ba4a01982e2802366c7e70d99280e54088de94031fa437b43a7874e18dc2a38a3293cf24ec3f289e68c8b191c3228a00862b305c65b87e917de287c63b831489972a944b584cb0a81275650f8c171405237e2488c1706651da649d8c5f11be1da44ea4a0399f628062f189b3060315bc28942b986020ae24fec8bb0fee165a1bace850c3227ac2488c9b143e25f41ba49fb92aa30e21e7c3c3079e127a428c97d10a10a0614083dc866733ec323833281c7317c07143338c1226cc19944af98be12bc49d49f992aa30e465b47bd8f7a01ea2a0ca2302ce15024e6c7e9139927ae7428d5912ae1f7c30d474799363562395c1c509a21cac1a4880a8a831d1c2a0851293bf239c22949dd9a7a25224abccaf12ad275e5c3851e88a72fac22949d598a2019a4e6ca230629019e4b38da51502305c3f48d0d1ab232dc5f78c771446178c033851a8c37124460b861a9387305c3f186f798ee288c2f1851300cf15bc4d9806702cd0dd654085e3182e0dd428941bb96f606ec27a461b99f6191c4da89b30ded0dd667d89b30add01ee65b861b182e33ec29785e30a3615bc4d9816714220dd4552401f803e003c03d41a193b6068425049b7970a39fc5a445ef9a8617ba2eecd430bb9059e6a181669293350c4a449b59a8217724d9cd4102cd264e68e8d2c92f7346c4ef496798aa2b1a3a3cd490e8d178e6a485e28c13352430445419a92150230ccdbf0c31255e4db86188ec71d8c30c494b9b7e284a428c9b7142920d641a8850928b255c57b493792ae3292479cc7f1949213e7048932908302d442741bb91e606ea3a8c6511081195632a8940827f1d4409f477993ae1de2405c80b1281014e029893a920f2f8c5ac48a18ea22ef21fbc4f107ed074e2f4890680bb0eac02e411183a604420c9c8a1032523ce1358b7491bf14a42cc48d9978e24b42cc48d791be23e446e40099182002245fc4b91ae20d2467b48b78e6e3772458c46302622c945a945af900a16bc66a48af844e379c08a81f081670d240594231927a23d453f40659a5234746968d43046201923f5cd3b1422208454744538fd60f5a1fbc3ab10b90d06229834107ed0ebe1d583ae91370a5c4c648999282237c47c89b0812b082c04a4895912a22621b8c37106c52266459870087d70fac0bf83628c87006432147a5852a1e92392c3a315fe31843928c4a91272c7c1cc487587960be23bcca950ef11cb639689f890cb1cd457846579282241432b85e48f6b18b431887b484d709ac250485d858a0eba331c663127d0dd61ba8bee909f194c47386e28687200433542b792721b2c49f87f70bd20ada033c34300cd1fae2d787ea8bcb25042f288d29097250440088d28d13250448087f911c61a221fcc96b07f117964f588d6861f1794187484997de33843f146298b6a231c31442b7927e22ec15b46919272159c34888da9083243c2da86cb14e1202e0d289d090130d0c68b47ef8fee08d23f1c97f19991f7e6c8861a8fa734ac66e44ef89de2a8a3e1cbeb17391ece29184da8f53006400d80468f332d7c49c468792720f5c5f585af0d0d1e5e6948cfa87ef0fdc21f8a868f1324ec15382c3063500be31b802e812324ec04883da8ee32b8c49d4761980a304227acb7b165a1f745c184f516f6396c390475f94f236f23a8c435058a0a5c19182f880a724d4022805306311c7e2b485188e331c644a046f596f634643b68a7906761ffc37a46f9931626ca36bcb410dad0bbe6a282ee8deb2fa426d4643927209840df801f00421cd44bd8b8c80e32fbc3218d1b00ca34b4038869314f2349229bc6cb0fee28ec29b83048a3f2ebc727851e8daf2cb43908c0681c7038c65146858d0a328a285c939037e142a367c8c30baa270a311c5350b6a188c36b85ed0d9d1b5e46385b50c3d1b0e51388dc8d5b20042cb46638ff22a3232dc34706922c7a32ac46b0cc510166a084048c97347432d46439a8220ec3b045c79186200439885c1913e1b5a0ddc1bb1b161c822cbc89f0baa223a297c647144620ec694434387fe0d0a265c82f0d2512be5f78bd906ea14bc4b541bb971e2e6449c8cc90376396a250c9db1ca1097644f825c880b191c54d43f997b2346c6968d430bde144c29689491a7a1a4c5448d6485f72f6c3748e1282d30ca417d40759002)) (q (ReplayFast.packedGroup 6 0x684250879118c207d4694889f0b3a194c49e88f512fa00240f08987032617543908c991776335c53a86a5106a2f1c24c8e5900c2345c05b83af195e31442488a1f0bc6144c2b789b319f6305c5408da519ca312c52481231ace19dc3ce87b504ee180a1d7c0a91aca28442ac87a11b12309a030cbbb0e422abc0d086a5106a2f1c53a8ac1127e25042688d29127a25f40548ad3130e326466b839b17be32bc6288321189633946d28a8114022fbc65b8d591562141c596803d088e26540bc83af197e018414d898c875f111c076889b0ac10e7647e87b6871b2eec0218b4100ca2abc0d08e7d178e1e4463081e1130e12844ed89ab141e2e3c0fa8d29127a25f434a8c9919ae1fec66483a3034e0e3434a8043171e2abc3fd8cc90f22318444f893d11ea002405481930baa2ac46258a49024619242ad879b0f3a1ed44598bcb01e62a0c2d4438d9ab2333c5008bef195e32da190c72710561bfc3b242d981da018207accd7122a03d215ec633167230a437c40f598a2124450f85e30a2615bc4d98cfb182e2a0457f80f50745092e66b89671b4a069c2488a1f0bc6144c2b789b319f6305c6678d5913f6343407ac0f51895079e1ea8403174504ae64c893d13f6092c095807a83c301943c8893a82db12444ea4065928213c403283b9077605b449c81d7085230f20b6c94100ca079c21483b907762334278816d03c209220f3c94100ca0eac434893a80cb019472185a280c300e4194806080cb25040328935019713c449c81d71601019602187210642261c49e897d1932032c625820f128213c45dd8cd71682079c6308a0f057a345c16c893f1a52217459684770da22abc72881a1106a2f1c6728da5034e12446578a81182e33ec5118065171e340449a40659a2e34a466b8c6118961b440d08835178e33946d2897d1502305c67d86951a9a33245588d59196e2fbc032882f12d62d141ce8cf485b324f447a859d113e02dc0218653032600242ea85b50e5222ec3fb87170dde211449a838d10c621842bd85ad0b0e1f2c43f855905b10af649e80430196312c1078321130e079c6308a0f0d2a1c844be8c99128213c45dd8cd716820ebc49e8193008600242ea894109e2243c2da88bb0e2e24d405485c504d2389461884e50c4a30d42b386310fc2319c19e8a83102a0af21d7c93f1a5221741ff8b2d195e11dc3688c511ca2299c41a8bc719ca36945408c170fd2287c38c8b8f1a9a33245588d59196e2fbc63b8065105e25ac5a28cf5155e0e7649a8ac115a622b20f3c043064225042788aa90baa1b3c434885d03ce072c4a041e78b8a09a455e87e5127a298c2bb890d0fe2079c3a988b486430c8449c8d0112690e1649d804318d624e40eb87e5127a1c14272857709a61e54485855d126a022c47d890904c20b4c441861f0c4a0144318862d1cca15ec0028a931cd90c8649d893d128213c40218aa907da175400488c30d9e072c2ce88f5113e1dec124841b085e17141348bcd03ce0f742bb86310ab217f401f877883cf24f447a859d07da1f94531857f07ba15dc47e88110ab2079c2bc83850fa21f5c190884f179d05b62e78934825708f43dc40cb8e4e05b449e80cb0f5a29e449f40cb928205b449e8531075e0b1449c816d127a25042788435073a175449f85b51176143c45187590fee04ac48780cb17423412298c531115225043fb86ed1272219c45484f1019604ac6824531927e390c1d585a28a1f24f44a0829909e205c40b7854718821f2460d84d719dd0ebe4a0816d127a0ebc49f8e430756168a1d7c93912761adc51789e7101e2fec39e86e082db25040b684f114e105b649c8695171e05b437888f51a2e25045dd804316821c84611859d115224fc41f8679075e0fdc4428b2d137a11dc72881a10da230fc4d58d4d178e332448a8043127e25041fb89871a522eec66b89350a6202a44b3897d1c2226ec6308b031a1a3a144288caf1502124460b8a1f19f626d4289856f13ba2a945f78cb71ab2168c64c43af917e24ea123c93b1152091a1c6c0a909e2072c3bd42d984ee2a82123c6350b421d2a0b6c94107421f5427882d901621f3c49a87cd048e098453085ed02e205bc1c6892f02da228c2878a690ede23b463342d9886a0b641d782c5073a29e449f43af917e24ea1cec941074213c41ce8ad485b31f54058894109e2175416c81cd0ef6228c28786730ce219d455d857885b31f540588a6f058a2504278893907421f544518a79127e0ebc28781cb096e171440882690d220b643754a7f85962482537c8bf12751d2e299874a8ecb1754451876514de29fc445461b99322bfc11187630c35088e64c8aff1562326449e8a810c2a088c3dc49bd8a6618bc4de830c950b36a450a4a7f88ca21c2420c9571ab22102438cbdf074921063ef88de8d9324e43658651148616042c185e91bb6385c42086071c19146e2508b411666146a2d4c6c91c7914c6390893515822b4c2984155902e055443885a894f722ec5744a798fee2d6a45fc7e50e3a1f543e746d99282072c1828347117d196e68b84910fbe01ec65b8a01047a088436c45a3928213c42d181cb0cb529c659889348f5b25041d587ac93f32964567858108d7160c23547fb95822e145a086a50a371c846a640cb913a1fdc4d280ca860b250425c81cb19ed092e5408c1719f6) (ReplayFast.packedGroup 6 0x1384616895103ce293a105c00b127a01940f08063128203cc35d8083126a098405484d10bd2075c105800b010617a42c185811b023772105cc5b172a24ec4038a750a8627a439c8737185a338c2708a590116082c07280ed01e203bc2b0887113160a9414b818e816f23d4388889f0b3a24ec06280b714ea27945ca8807040a27a43e389bf08ca0dfc2fc877107b60b0c1638bd1025e28d41ea4205913e23d42ce80b713ca1aec39c8c2d19c613841438a590116157c10541e78c6e0c244f141a192a2309a041c93500ca25040f084d1001617a40eb893d09e20eac5b3855d0d76020c0f286590b260684032894103c213c426886a28343194c4028cab05f604cc2ac852a8107002c49a806512822d9c35d81d703c213441d5893d09e2157403185e901060784032894109e213443514083913e16746ed80b70c6630244f2893b172a0b1422b8a7505b2201c3b84063801613cc032893504c2002c49e85e900c6079c49d8a751a5622ec4a081e109a2075c4f48b97185a13845fc808b01ca0b4c10280ed0ee1018e4a0806503ae078426883ab127a13c42ae88bb001624d45b386bb04fe002c49e806503c225041d581d709e224d40d0826109a2129421e80f3010612ac15b839914ea09dc26a82c5086a09845f18d23120e279414d80010be2224c10e806284ef316c13b812907fa15cc72e83f4856f07844a083ab09e222ec00585e912760e143558c5a84ff1fdc2798b3516d20c1c6c0889684ef0b1421a86830cf62282104c03d088e1a0c14b82ee83c324fc0f081f483cf365c62d41e1926a019449e894100161aec49f88bb0bd22d9c47a8b77113e1fdc279859d166a1c041418d810aa20b3a0d0cb5b17c6359a041c043001617443658065127a22ec5e6846d04fe01442bb890f0ea224d461a86fb04c20e2c1764065927a002c49c86510d9601942e886bb11ea16740418a430ca6227c2c185811b0227946ed88e70dd22764198833c81e70e0c22284e905a102d655289b513ba0c02032c935001601942f4803d127224f405488f50d7a194c5328bf9001202d46db88b301e627944d0835f0b5a39ac541820911fa110c44f8821124503ce4598009127a1af447a81a10dd203cc1048bcb0c761a320aac5830b02246a032c9390ca6002c49e894100ca0fdc3aa893a8217290c4dc8a3c80cb010c00589390ca224fc48782b68017010c03282770f2231845dd810b16822cb423b87211c5e299c58e8bc7158207843478b91127224ec53a8935130e2dcc507889f0baa079c0058e4319ae32bc4a081dd15a624fc45e89871a520df45578c27129e35940aa8d0d140d09de0058e4310b1079e03281f482ab24fc268839b072236b44388ba30a86119431b83d50c922c52085cbbb00862d045608b85144a1c84510806504ee2abc3528835178e12643c88e591282002c0fa893f127622f44c38c6109d213b44c7893515a632bc72185d506fa042c59685070d1e055403282770f2224d44a0800b0baa07d449f8e43131e042c1be8009113e16740f3803f018a18ac2fe86c10c6216dc33b80f30c5e23d42bb857f0dde1e041ce857a83cf01fc05f415599360e8c30c81551b722e3c0ee8b170b6e06940f341558f22318400481f51a52227c2ce85d519ae34343a38d59182e1fa450089c3196e2d145f788f1061a0552085c37d184e229c49d88bd007a00d42a489690f162f7457c80d501a6042c2a18e4515bd09de5dd8ac1155e010c5a0893515a61c84005806503ea390c4a0893f085e22f42698277165a141c5c28a210d4a20d45e38cd7130e282448a879118c21a3c6578d29113e16742ea837d1662229c1268c27171e359413382571b72343474289570e8e305c3f489c1143e178c289856f136633ec68b84b50736130424f84a509920bac57d837d114e309c1c8835706ba00fc06185fd01e20af2175cc9b1ab20bac3f189bd16890bae60b87e917762b04557893515a6141c1be8941114e0924613838d1aca32dc50f89fb0bc6312c289856f00fe12e458b85b714ba26cc4ae82eb013a33ec17484f91a2e100c1e944d383962502217c0650f2224ea1d7c7e514c50e364538c271aca31b450b4277807a15246bc423d91461922030c5670d01002e00580611776010c5608b8516821c8427f8aaf0d4901865dd8061165a11dc005804316821c847178b7314ce2c74032893d0da22e446a68b4b122a2abc49c81f51a5225f464c893515822b4c4c0823d00ca1e4211ec93b18c2261c1d18d0d034e3564667893d12fa335c5008bef195e32da030c03d127a25f40058939193201945dd894100862d0449a8ac1015209846498e7f170a28842df84ed09d22c745b985ed178e34c448a893b18c2261c53a83a3047a24f45dd8ac11cfe002c0218b8516e62d045108b1d178e245403289350152250449c82610b7e17b46988c61127623d4030806503e908f668b823d034e335c2488d311276261c630883b14f6312c5588d59199e305c3228bef195e32da11ec93f1a5232bc0b68d391422100c2ac87a11b120302118c73b0d0507865c8893914a625da0d0c93d0ab603041bf8230825732640338cc5092232641d1893d1a1a019c6ac87bd198501ee64c8bc70e9224f4071807b047a08843dc812b0ed2312a0b6ccd7141e0e8c3b18a8102d9002e49a8043168201941c68aaf0016))))) (q (q (q (ReplayFast.packedGroup 6 0x33ec2f189b303b715bc28941d784ae2d320eacd0d0327261c6ac416793160e920aac43f174901ee64c8bc70a52166462887491502305c3f4891919ea01ec07188090629051629689b31466059a06fcd6f1281026e5f789190d09002e065800b13fe05140ea8935006a002c065809b1a5624fc32e8a2b0a3a24e413081d702aa037c24b81a511aa022405d80e481bf05541bf837d0016037c28e893903aa032c04d88e90cba05140ed880114ea28ac0eb893f195a24d4403865d11d2200465687110d761d0c6f8859d0672119439d8205045a1dc42c78b6e82ab002c065809b0cba28ac28e893903ae24d44748801127e32b40a2803d03aa076c1a18711006a34ac0aa8497038606920aacb3f0bd224fc403854302aa1cec702828082ab248c44f40df828a111c49f80cb0016026c6c28935007a07540ed88e91a56197435d81e11272055453a8b2303262f7c1bf854304160c8406f873b05ea17c42b68cb88327002c065893f0136361449a88e903aa34ac0a2803d0cba29d45918bdf184e150c49f8d85074a0f6c23282970326340a105c37f1a5e150c2e58c21103235ac4f282090a8a351449041e197fa2fe42358b9483b724fc32e83f71455026e0a281d5126a00d400580cb127e19744728801195a24f4695803d04e214746d588bd06f61e2c49c854912d226b45ee875b01360ed42768403154d0756065800b12761cc4105800b03aa032c49d81e103b5082e52888191036215a0f0cbfd17f21c3a0edc00b03aa032c32e8145127623a449a893916ce26442e588191811075649e893b0e6205146f984fc828b051428e800a82d713c444941458196174449f800b127205140eb84d103c205ac105816b1272051400580cb127e076c53a84d1126a0e6c0ea420b8e8637c444f82051bb6181c22541d58ba2200444f8dff1bb60874438416b927e051449c800b0196076c0b5893514ea13440eb826101521aec2e8865d07620b1422b81010596201c3b885610a86011416c80e50f1218cc0448b1f10de07520f0c0cb126a174449e837d146e01fc01f895c83b705ac49d41938cba359c35589f882d7171c00541458946032e00580cb061e239445d880d0baa227c3808661168d032e44f800b03b6078449a80a90196200428e893904c216fc2f68dff127e087c49a816b06fa24f40c9800b06fe31940f081cb10021474054893904c216fc39c8737028a23a46568c93091e201c49c87270e7605f40bc814f05b229d41ed41db8016032c400892281bf24fc1cd84d117be257c4a88a750bf20f6c43880df05e9064e0b5837d127a064c2ea800b11d20dfc1c189350152087c065893f03c2200428e889f00ea38dc2cb859d17da24e439b88c1028a235c67881db0aaa3164598855b09da123c201823283b724f44e383370f361ed4105416b82d6227a06fca7504c224fc1cd80a901be0c2c04485f903b618da0b5c27f1272002c13b87390e6e0514573816a8503309c59f877084ff175449a81e1127e13440058277043e072c39887270e7605ac47480cb100214746ff8a7504fe2f6c14d8b0f10c909fe49f84d107362f7c739887084ef002c0658801124505ae005816b0a3a24e20b5c21f0016032c0f08935127e24f42ea8e2d02d613440eb88010686147403a8dff0e762c3c432421f81960784005893b126a02a4698851d0bda2e4a065c00b03c214740658934843b18cc16c420b8b7217fa0f0c00b10e6195c49c81cd0baa0fa449a80a904c209420aac6c50e4e381a085cda5108102de74289570e8e237a031c0a9184d017645286310bf9010e6b28cfd0fd5002e49a8063016e010c0aa893912820774085800b0bd222f4054837d0d7607d42ce889f018a017427684e90486173c0d283d51746100c060405d913e167435d894109a207740eb85e91c82202c64b8dd300ba0f7c2ff86db0e6e338c30586071496360452141558016042c3658651113e055452141db87222e8a085c00b00c6010c05b85e912821eb41fb89390ca21b2c35d859d113e290c32982831b021b2205bc93b001617a4698893b0e62230c005804300c61eb449c86510d96194c0854043927e07d405b89350086018c4a081dd03ae24fc45d800b0bd213c40808b6711921a7435d859d0b861fdc59a8b69113e2ddc5d08d810aa22aaa021c00b008624e4365893f0bd22a2c2da8a65121e1d4467c86fb10a907664a081dd1192075c2788c81002e2972080c04b132d02de49f800b09e6010c49f893b118e24d4031800b12821cc44f387e50e0a04045e180511b6a203c1eb899709e202dc15c86d503ba232434e40b792761f9449f88c7127229946d189cf0b6a388c3998e690ace33e41404083965a356a032c1db07a9018e0418065126a09840f0800b0bd225040eb80b703b2079410f8063076e01742ec8a510b1a1cec099893b113e079c2b98607034a2b846ed4063816e164c00586590d76020c49a80a900c601944a081e109a217a40eb893d11ea1c4432988051956227c49d8807026603146ff896d17a215b42af41e7900a1b6a05bc06512820784268800b0bd2075c49e80b70736081402e40b780161aec49e8083126a02a403180651282078426885e903ae02dc49e808300ca24d413080a900c625040f084d10016082c23288c3127629d46d684b110e20c842a1856100722e04072808b0112) (q (ReplayFast.packedGroup 6 0x13c403e838d00d2199c34f8935113e0df40af4069926601f4029893d086624cc0e584b900fe09fc49f8bff09e209242e2817102de151c25484cd00d1057e2cf807f109e16dc4ae8561030a00146fd407d815224d2034c93d0a8e12e403f810506fa125c1b3807d06ca0f540af89c511a201a213fc93512660a3449c85b50cd213c405482790c0a0c2a029c93303960a3449c866900a624fc49a85b5015209fc302830a85ff041419542cd838a0ca41918438851b24cc49a828d127a120449f8d010b620c1c64342a9965a2d045578380851b24d40598071126a02cc25c8433039613c4154838b12660bfc2fc8e0f07720374166828d13950aa6240893f1176120449f8901058a0aa43c7808b039624d413087f910a6198c23981331106000c673883309120a3419c8932855324d427880b3055226bc49942a982e205bc58f88c9055112062788053127a2b341a480dd12660bfc49a443d87160b140e2832d0fca29fa219c00b1265014e02984330e6224ea219c93509e2115c029873b039610cc39880e705961a6c49c8643065a0a9c3b88c0f1266158417f80390c2d10ce029843300a6072c073832c8867150c0738642873b1cec155874d0d3506862a9898281cf301457340cf896e002c0e48ca11cde35f2036c0e71269014e029893b0b8d014e27883f7113e24cc0e5893501520e34162845700a609bc49a8933073a01b2029c939065a190c680805308661aa447c88ff010a1cb410589e50e26033a029c4fd137e014a067c5950bfd0216162845705961dc40d0892080db13c405485c504ce072c5028457086e002c1d58c79087a2c7c039851101da100c067806d0902122c0828084887b099c12b82c508ae10dc0e580dd054e24a457d85c70d3510ce35885810b0610f21cec89f0fee29f2029c0530f5d0dc60058ca107210b3e49e82cf073a0a54219837084a30944127816f1199125e06e8df688db24f43ce877e88d71c2c4a044598b02296a0e0c1c112a5112e0768b788887165422c443d91c61b0a073c0ed01cd10e64358e21139510be0e686670ead0d5e3fb8356881710e4647415380e6054c4b743fd889a24721e6c5770efa0f7218ac94110020c52137c8e3120a09ba0e4c3cd07a20a440e48d9d07a90fd649a8ac115a609aa12ec7311172097215fc4bb0972292415f812287d324f42a38e56876b072c4a081cd037e0ed42f243e382be13da1ebc32b09ed0eee66b8baf119631442488a1f0bc6144c2b789b319f6305c5408da515fe33945168c611776178460443b5920a24e21d8c941136215f41f182a5127d0ebe4a085e513222384357411f9b420eec08f439d926601fc2f88b3b051e0b3a1c6c5d70ba209221bdcd3119b21bca19fc2490e5e091a038c07112650cc64018a3c80e30dec49a807112760cc449d837b126a2d8c1c6893d00e20fb44d4833f12760e3449e80710fca1e843f886fd048d0cfe36783dc866324e46408001048f1cc44618c09100a28f2038c38d193224f40058b7b06f624d45b18b410a12072c05484f118be24ec66b8bbb0ef609242e28d01165a05c42eb826904ce095c49c8b8f08ee232455e8e51124a23645358bc700e224ec2e34071886e01c449d84f10152072c5b18d011272171413482490bae2af449e87d50de224ec38e87e506621e842bb8535048d0cc649e8cdf0976204436783ae80e3312c672839d165232bc1f6833f12fa31446d28a81182e1fa41cc8d290762088448983af19920cc455886d71a2e356467a8cfb196e14bc03843b192761b3c1ee439d90d224ea1ccc2851cd90e361bd89350016072c05484f1097201fc707838d049205bc0b88b1f0a8e23241be8575051e28e44d3836b029623421c6c00b0ba236841c6893b0fca0e6435487310f890e662cf889f01890e3603f893501520df405f43858fca1f3a1bdc93b0f210cae1b4805501262c6a137c66715b107de57f8da51416355a047c71b065614f2046c543162901a609b81f700d20234047826e84f7290413d85bd0689086e10d84ef12710d76520833d07ba16ac2e643578ba2227c70043398386320219bcb8705710cc626b890f120a278449f432f90021dac03a432d927213443ab4321801612dc4118cdb05dd0c564a089050cbd0c3e0a4804b12690c2e3fc88bb185a1702184c0831aad0b4649c87f517222dec73f847517660b42183c66f16d10c060b7800f002613c46ec42fb85f6002c49942fb90020bec03f893285f724143338d2111a507c6005893281fb24cc49f810507fa046403981f1102603f217acc4b130e083c50742ef83922dc41ea422b865a0cbc11542ed88d22d043908a8485d7305c65b87e917de0512169c7e902890b4623484dc828b31dc5118609028a144a167cb1700aa072462e83da838f071c68442bd91521d9c3a542b996f61c8428f42b796f639fc23a8b85124a2d0459687211b52275a143caaf19810a0e3ee8a6b00162dea075c07901d6030a140c93515a633b4560800b037509fe13486cb04a104d625b86e4820f041c09a40fd81fa2a9a0c0c1811be9076e67d81da84ef0e8c5b58da484e313ac22d8ca881072d0404142338b06102a116c5810b06279447386e7169d076e4da8aa503b5087e4da81db93ba076a05acd17107602d210ec09d0a8d082e3f287ce840b314450141e1834e333c2488c17143e) (ReplayFast.packedGroup 6 0x14c2b2443f95fa250221cc5b112810f8e0298e6687af014c22443b3908625021d4ce4b12810dee02989e086e338a44a0436980a627421b3cd5112810d360298cf6868b014c24e413b80a604ea19ccde312810cbe0298b288657014c1a6430f80a6169a185cd1112810a8e64f89408543014c52e429396da2502137c9f312810836029870683f7256c4a041d38dba25020d0c0530949065e47c894082b719bc4a041279002250207fc8e11281039e029849e81a3014c31e408d8cda250203ecd59012d01ae39c87371bc9014e0298933086602342cf81970e6224ec0e5880100fa24f447180e712722bbc39d81d3127e1344356846500d60ecc15380ff0a861a6c49a406b834224cc04681970e6224ec2ca8c2d07c20f5403585cf126901ae219805300d6200403e893d11c6065c0738b7b126602342cf8731127624e42ca8c2d07c2074c0938b410a122ecc6948cd70e42072c57787f501a2318417a89871722312c64c8d1702b62cb423b8e2f14d62ebc6728da503f624f44718d3b142220c42a9898283f732bc04d897d154a2a0469e8c1719f61d8c2938540813711dc7178a6b19ae32bc4be86d101350686219805300d6200403e893d11c6065c0738b7b126602342cf8731127624e42ca8c2d07c2074c0938b410a122ecc694893f19ae1c840e58aef0fea034463082f5130e2e44625859b1932345c00b875b17ba32bc596897d08ee1b446288e2f17122e1c48c84911aae2ac41118d59182e32dc67d8bef154a150469e8d3b142220c40d04127927e013409341d380a627f20cbc0531002227c49140d180a62004046859f086624cc39381971a0e2a4424a85d7196624d2046c05300fa24f4046880111c6039c491889e811b24e406884d1038a0234029807d00d624f440088e31b1a24cc44f8de30baa1e44491829b1bfe24ec39d8b0f10ca24d2068c053127e27f2046c93500a624cc046843300d6200403e893d11c603440738939132a17b42b8848f090e1fd45c8873112761cec5dd81cb1b1a335c64c8d1716f62b0453a897d03f6200403e893d11c603440738939086624cc04685710926070c23d84ed132a0984054873112761cec0e5838306f21f641668af903a624fc4d2889e83f7227c35689fd068a37fc426893f100e1dc416c8caf032a39fc23a89331276318417a898718962e144928bc719ca36945358cc9156221446ac8491149a305c0418cf5168a33ec4bf8bef0995074e49d89f5054e0a6c34d8af508a2357a073c905180a2372068c0531002248c44f4097995e25f46a9408d80a637c403e893d04de24e449981cb11c60e0c4af83790fb21cec39887390e6e24ec3858d2b0a9e025c3598581191236c46c0893518b224fc20c826102661694196850b011a08344a3821901a2262c0638771010227ba04bc07d127a01ac137893911c61ce439b870b0a9e1cc4624873b126620043ec87cb12020e2c49c893b0bf224d40e5893d127e21942f487850e7e20a41a2889e811b01f449e826f1272238c39c87370e16153c285873112761cec0e5873504c225b44a38215043202246c78543011a0a8203ec93300fa10cc499859f1b4101f61be807d00a601ac4718de3126620046c6829b113e0d14219807f0972072c5ff8d21012e1cec398893b161e039c49c8a0d1c66311c57582f70066386c499893f117a0a9413a8547119a0f542ea8e551bfe07ec1f740978baa01d2049c07f097234840548df880fb10cc49984b900fa01fc49a809700d20da40e58d210152024c468409786fa24ca046c98b127d01f6219893300fe12e424d8105126a014c499849b092601fc054837d0546008400e880112660dec0e9889f124e248c6ff893f0e761dc2035c43300a624cc25b807d127a01fc04681cb1c1e071c04b8727114601ac05589350526151c663802b004a175c05f80c711161c544a88c3708ca0c3c49d429380fa28c449940dd927a01fc1eb40979266072c49e807f14620df414c84970926151c58588cd187a00cc0158097019101ae03e893d086624cc03f808d038e383c0e584b70e4e2e2c06e88cd017e0154061806b07b601a466380250a8d037649e893301ba0a4c27b408d811a014c6f8408d886624cc03e893d00fe12dc39d87270e6224ec518837d0532072c06e83491616383c049808d05dd0c1e5cf8d0907a908c64998465110e318c4d18230851b1dc413fc019003a248203ec0530baa200414680530866072c2ea8e291002238c49984b704fe004c1d4874500ea227c197873b111e24e4737854300fa22ec3ec8ba3030a0f1c2f8427f80a6200421989350396175449980f3096e09fc183889f133210fc63183cb126222245768d9f17ae039c49c8e6f042608642a182a107120e1c5d68c32860f014c21989350396175413f8e291002238c49980a9096e0c1c3ec895f030a1a0c2f88c370652347c49c80e7111220e465f430780a610cc0e585d51c5224cc25b80750e76039c34189391a3e033c1948b14851b24ec44f893084ff014c39d8074830b0a6c1e88d0e80fb10cc49985d5194212dc7378543030a072c527807d0072203445d8d1f1c561a0a0c2c05301ba0a2449f8e1880fb24fc1cd8b15149e0f5401c83711745014e029893480d30f8c1b4405380a62d8c499405380a624f421989331b42072c25c807f020a2ffc1468939120a))) (q (q (ReplayFast.packedGroup 6 0x71473d406b8e6201aa050c93b0e6201aa046c47907b501ae3f287c480932abc024808d02b630b41ab80491bde24fc273893b00d6115c13787e7071602340ad8c2d126a0d7c3e381cd127224cc23985df024e226444a86bf1a5617e40508c6707820ea416288648143227c093837f039a24cc2ef886f0bf60a8c01f83a9018210bc165856080eb312c5a28937196e185460b8cfb080a21245524049824a28ac239800b060a24cc03f84e7127601ac48f893f08ae01242158def1272318403a8721165a11dc7288b7b08ea24945a086d1066e1a3c30785291cb2177c66b8c9b04ee179426b8197024e264407f80a10e4e0cd43dd40a19896261c1be8ab11ab224d43ef8b9f12ba305c4ab82cb00721fa4657886b014205240f4891d1a2e0f0c1e481fa829337bc239800b126601fc56084e712763184596804916821c8403a8b7b08ee11d472889250da20cdc49c8b91123e1a3c13b8d2919ae312c4c3837d156235643a38cb7182e33ec297893515a6257471d8039168a0fe2092ca2b127901d62398049165a002c499872116822abc070406b88e601242ef80750e721cdc235842b001624cc273893b06e2261c44f89271a52049c36d88c118c20bd4625806b1c6e326c5bd8b2d08ee11d472889250e422d0466b83151bca24e45c880ff0fea29ac5d78ce51b4a24d45608ad305521e9c55881a7155e356471d87df168a305c3f187e903a901ae2ef812700ea306403540e1926a2b0456983808093139c49d8049009e24d2024c049161224e2024c1bf04be0124499800b0bbe139c49d828f04be24cc00584e7127603841c58e710f761f1413787cb123e0dfc49f8463026204940f2821712ea020470e86b51bd9049649d84630946304426b81251b260522070c04909ce0382147c12706e201d444f86db1bde11bc070873b0e721cdc6ff893f071638e46f2846b0eba1f2c25d830b01162fd408281eb0a86024418d8b0f05560a6c3ca83b3071e0e4c21583ae842f24ec10b82150293150c7318090821324ec1528323062d03862ef812700ea227c237873b0e721cdc6ff893f029211ac3d4843f1095012649984e7127601042778395039a02340ad856b04de30b42388b8b126a099449c838b01c225cc49a893d00fe24ec22e82c519d6012451481490652150c21f812502120f5456d828f0282380a1cac4ef0016139c49d8041127a01fc22e8305123e24fc1f587270f761f1c3ed81270e4e177c4698991072a10ac19a43eb86fa37bc425893909ae097c09881bf07d6041421f803910f6105c3e944ef89ce24ec6f78a7512710fae49e893f052a0a941f5447388e634ac42c447389de13cc046815b185a11ca279ca2b127913be27784f31266139c53a893a89e70c5449c44ef89de24f434484ef127a24cc63884e712760b1449f84f314560734046815b04de30b41c58c9d126a19045d484d71819094e01e843b10f6094c1ed44f3893e15ac42544ef8a2e24d2273c73109f9129649d873109f907de5bd847708ea2ecc4be8caf19ae24e43fa8b910da2026c71783371232124c5358ce503ee2a02245ccd712721fd45c8897d195e2dec23b847517662f1c6728da51502124c04b8d59156233243ee8a6a835b06b45d6407786fa16da037c03d127a005c03f837d16ca394a01bc1d100de029403b84b900d200da1f4c993043e122c40486931291057e054815e85ff0bfc1b242098646082200ac0ad002a395200bc011002e0fa2247c00b1c1d032e06589328917129424785ee87771294245860886eb25f402983ba810b021449d40b7816e014c1ba410b8216014c4f540dd81ba24ca1e6c3cd127908c622b8230835706ac49944e588fe277a12ec7f704b9114e2e884528393002c0e442ef80160bba270c0530b4513764f28a2681ef03dc499443f893e10fa26ac49f128509fe00d827e86631cdc198444b889624ca251c49f0945102e356894081d703ac49943f180a6297a00fc021003d0ea62688c14860b12e451f89408593139c205427186fa24ca136c26d04e1071e00581c681bf014c06f420780a60c120f8c00b139907560a280530ded06ce0e2805318e506c600581ee8327002c5ff419180162bb2071c19301c505660ea80e2825b002c650411d8016244208bc00b1b4104260f8810d02122df425d83a88063002c5bd89db08e900061bf84d5127a323401e843b018228d409680310002091a018c5d1022a03bc078843b007a10dc1d58a571c6206440ac8117023a06cc0d8857507aa30ec018805101a603341038b130c5227b41f8412d8ac21904164857514ae056409687090266176c31985d109f5135603f8c4c89a72a0455884cb80fa124a19bcb7b066d11364968e5884070804101844c8983285425acd69012d06ee5a08b33037512ae50f848b1366129625285128017002c49944a9801624ca252c52d00a615ba217c42f12810bee17d894083b7014c0ed44a38ec2250224fc9051281078602981e0816b014c05a421f80a6087a125c05304951276029865a8257014c095407b80a601ea24dc0530c3505b6029816c81eb014c07a407580ea250224bc0530db1076602981d8892b014c4e0449380a62802247c0530bb9019e0298066879f014c1e7448b80a6178a244c0530e550d0e1a18940890f1e644a044818b8e250223dc0530e3111ce6f889408893) (ReplayFast.packedGroup 6 0x1242688d290e420e2c4be82f5195e31441918c4b0eda10cc0e284b70d06082414b8155088a0e6c23d83fb165a1f2c6f483f3033a2a9c160837f16820c4c0c382f703ee050c10081b11a5602e4074402d9a2e359444f809516820284284828b02e609d406884651ac60f841ea8033126a2b042a28bb7005a2e141bf892505e62abc0ad817d1659034649d893f054a0c8c34d893481431c9c625820f009210cc5bd8b410a1224d45608545170a0dfc4928961155e2cb40ad4095927624fc152832308c61a6c49a4005810e012400284d1127e07d2002c08700b6008401180d1010e24ec002899b127e227c2ef87f71bfd00162328caf010e24ec02f87270646312c02d8069127a25f464c8c610eda012421987f516f625945a08509126a02540458ac1170a249400286cb172229ac5d78ce51b4a2a04390897d05ea32bc6288c4b0eda00842198cd7182e1fa46b289fd1a5207dc2558b2d19f6082468b400592760c8c18e800512ca01442f4893d0e6e1ce417286210c5e0cf42bb80a10f7e24f444f887f0aa6358a050c61d000a16ec3c987950cfa140c386827303ce140204ac08703ea24ec02f832300b625946308069010e0c74232893d1932012449f845108c224fc2f480510e6e1ce40028021038a359444f86db03ce358c1db83e1158202841c1837902862c4c04a862109ba0cf2050cd29127e2d044be872705ea32bc628832318961db421980a102e60fec4b08d17056e33946d28a810a4e12ac67d8cd7182d03463d7893f0fee1ff2050cd2900961c842f4832318961db413a8aa707aa04cc14588cf12c21b2c59681f68113355c3908918810f017c02d8087009213c439380890836053c49a4089935e24d2043c421084a26bc49a405f80b6017c49d802100461f141c58357127e115c3d7405f80be11942f489e880bf016c02f85e913d1017e49d805f054a22ec49f405f80be0e2c3e2405f92760c8c18f405b92761cec162805b08ca17a44f4405b809224ec034893d0e76016c39d893b058a17a445d89e880b724fc738808702121f1c02889350bd2070c1f082c50e76227c5fb80d700be016c3ec884e810f0b1c49f81a5014218da034c93b009212e403f837d011201a40a6817f02e605dc1b58349010e1cec1628637105a07d405040878d3624d2034c029009224ec1be843300fe12e40e28d6706460a540438ba7133e0b1421b80331676105420b8069041a06cc2678ddf036e245c49a408792760df401480891ace0c8c06880490e760b1c161893503ba0f540438d1281a32724019889f01a201241be84b900fe0a54152814b127e0dac2a380870469034634d8934814324fc268812f17a10226014893b06fa0284014804912760df4219807f097231843b6800500421fd45bd873b0e4e272459d8c4b05ea022401f8033007a227c173818b165a32bc2ef847718c611d41db806906d6151c66b8419010e30b41ec8d65078e1fdc68b8de91682394439086d1124a2e1c19b8ce5016e2ac408b8d570b3e043c48c85f70d4e2e442b1833c814311946b3808913d2177a043c3b70fee2e8a034c07f097207141b6835501ce03440cd81991bbd00a6024893b06fa01fc25c8069068e0d2414a836302ea05fc0a58029071639c43dd82f700660f5413a89350d3602240fa402980920df403f84b9052a0d8c0a5817f02ea01a41a483470052012449d837d00fe12e414a8363029605fc0ba806906920d1c043873b0e4e0bdc0448033113e0f542f4892704e9021e232893b06fa0284232893b0bd2021c22b8357127d028604485e913d100a618b831f0e7600a41ea827511762cd2044c41308462cea043c89d111501ae39887e50f89010603585e9010e01245608c5b008201ac49f8049011101060fd893f11761fdc2e08739165a07d41988721195e352c63082f519ae261c625883b1a4e012421987f516f624f464c897d008231445a082b719ca36945408c170fd2287c07f8d1703b6026c5c885b30d96137443640898fee22ec49a8b670db5021e62d893a80d717a40248433011a345c0fd893d009210cc43580a1024a05243e38caf00d6318466b8935038a26fc4be87d518960bd45578211010e1c841ed8d5d1932314424881c5126a0cb40448c61032e274c1538102832f24d4044843316f62b0473f847515a609ac49289870fea2d043528b87175e33946d28a81182e191c0cb8c8104060d5a108c0a1009213444358935038a098453a8d7f042102360e284b708f60f8c6e1808c83f721ac0e284b900fe06c20cbc9e9077622ec3cb89b2829329d46b2412580d631840508cd7009210cc4358a7501fe0f6c68b8d65126a09840248433038a134409482110112022c6578d5d127a25f439382f51932314424887370e720cb45f5841f130e312c39d8ac1156a05241538c810206049469484ab19f6305c5408da519ca0adc08a8ae117ba31a20a4c93504c207142688129042202240a4846316c601340fa81a50be905262688433038a04a455a893504c2084404587370e720cb45f5841f1aba1c8439382f5189632bc09281971a522d0420f81c51aba1344560808103e623dc5578963165a0adc1d58148832f1ad42d78594820722c44c2810303bd056e49a8ad3158211040708baf02d90526070849a824b24f42da8a8b121e1a2c61a857719061efc6698c0081ff)) (q (ReplayFast.packedGroup 6 0x1e442268c6118a233946d28a810926025c6ac8ab10d4a2852015c39f1309005600a85d50ee9005649981cb029e10cc25b87f71046209457a818503d60f2c1c28433039624d42ea8933096e31145968ac10812064c0828d29148e03cc0a48b7b19ae0e6c1ff8c61005613b43e789e9044e0e2c23285f118ba1444163863701da15841d28109090a033400a402b995e261c6258933041e2eec0e5803108d224945e388cb19ca0284012897d049a092418784a7026e099c1768afb156217c4742802b15020fc424a807d993201f20a7c0250de222743ea8433096e24cc45f882b0f8e24d41c580ab03961754445888908ca208c4b7851105aa041463c80ed0f5d053639380251ace16042c186b31cf1052e3ee872108662dec7428ab11b8228520a4c93b0f2101b60368d4500c501b62528c5b1ace0ca401c801d00360064527837f0f8e2f142a28739124224fc6958b8100da24e4045890f0b6a1f0a0a2c0ab0181050e0a5893b00720b140a1838b0291050e00e801b003224ec4908143028a24fa0a5c7310fca0526713844a828b22ec59a4143808a0ca400e801b00321cec393873106320bcc490889f082633a449f413b815203b401c80c0819301fc1be80c8826724d40978b810a8a0dfc225412f80be0102092c37f12b9043e63c893481d31a6c0f140b7956202da071c93b0e6228ec4998c5b1122116412e40019266316c697893501560002065cd1703b62fc469440a1929618644be8e86810f326c657876280d724e45c88bd280b7124405040298e6e021c251402599360094035848112760d0c4c38c61189600a40248bbb00162cb423b8b7b08ea049c44f89230e6e17545f6805b03a62ecc5e38ce51b4a24e43fa8721172224cc1418cc9156235643ef82f512ae07d46948cd7182e1fa40a287e3168a370463a405b9266009402d893d00fe09c4065803f12ba24d2065c06b0baa227c3158c9b004a120449d8343130e3184625802900922eec596847700162dec23a87dd124a2f1c6728da512660bd4093888f03ea34a44918bed0e4217f4317861116821b4406584ff18ea2ac40718b4512ae1f7c4bf88170a7e1fa40a2853b195e25aa02dc1270b3e26441da82a2805301ac2ea893d004a09c4093889f165a11dc4998c9b126224ec6308343001602ac17a8b7b19ae01fc23a802917760ed402d893300d6009449e8271001601fc0148bbb165a11dc5bd84750baa049c44f893112760d0c4c3892319ae318417a8c4b0e6e02ac13e89fd1a52102c64d81d3056624e45c88bb3185a1fd45e3859519ca369442782830bfa33243088ab10dae255c6ac8cf50fbe2d1460b87e305a5016e4c885e50546127c2cf893917222ecc3fa8bc7195e2cb4499828309522dec2ea8127113e24c463089fd1a52102c5dd8cc9109e1c9431585fd0ec618bc30888170dae016a065c73709a9016e67a8a811a1a038c1754029824e227c49180ab0baa223c3588d8105261654303884f0bed0096012805b0206072c49e806b004a10cc0658b2d08ee2abc3ee8a5516f6249430787211b820cdc2948933039e2b0449a8ad31c8612e403f871118c2227c3f78d290bbe326c08281eb01d2030c02a884f114e057c1a383490ac23594315833b122632bc0148e15171e22ac6ab816d060e345a081c89f0b0616045fb873709c9016e49a893d00d6009449c81c50196390c499807f113e1fbc49f832d022e030c02a884f0b3e158402d86a90da503a625482fe81970df4499407787162e02012c0250196072c721893d097224cc03f837d05fd00964fe8025127a12e4499807f022e227c1a38349091a121403880e91a2e071c1e483cb05de23342ea8103127e24cc247864908ca0fcc49a82a50ac201da081c637177d03a649e834900e227f449f806b165a11dc0658b7b08ea12e4499807f091e072c3908bbb113e0df44c38103168239442ea87911c862494630844d178e24d40858c4b01d21b4450a410b8c92119402a8c5d05aa1dc2081c93d06920d1c49981cb164a06a449a40e9995e27f4694893d19ae24cc2478c9b19ca36943b18ab1021635643a38aad196e3754249402580d62cb423b80cb16f611d43908bbb01d238bc4928bc7004a27f46944025927a01ac08180cb097224cc03f81cb1aba045c24781c707a20efc1e483cf0a8e06841a38349015e063461e8071049a009409b819f13fa24fc49a8969017e15841a88377054a2912081c0cb16f62cb423b84750c1a2eec24c81030f223962081c93d1a2e27f4074806b019624fc103879118c20d240388caf16f6335c3908bbb165a326c4c38ac108d2040c5dd80cb16f61c840358b2d08ee38bc6d48a151936056449e80cb16f62eec390806b165a11dc23a860d093224cc2478c9b021e032c5bd848f0e422eec6618cc506e603ec5578524821f05b469c8d3b081a03ec5578524820736a450a83a30ec61272074c1cb1682390c2534095876e1fdc04a40e7927e390c24b40d1927e0a9c1f740b98d961a1a01bc93d16ca151c01b83d48143310c2554095827624fa043c1bd09a901ae49e893319b22162034c5b512e1017e035800480b701ac002402d8da20cda002c005195e021c02f87271896083c49d83230e6e1ce402d8069127a25f464c8c610eda008402484330fea2dec390802d010e07d2016c93f1a520a94016893f054a) (ReplayFast.packedGroup 6 0x29c06c80a501b61e24032405f83ea026c0638543014224e40e28933127e1344231813104b2017c05585830b0224d4473804f12da051c10c80c9126a2e0416c844b071206b2064c3db1bd60b1c01283db01220a941e280e880bf24fc06380a112720714012893300be316c49a8dd10192351403140c98f52151406c87d90895031e0508939038a08540fa893f04be2c82051c01b003a03ec59986d1157e028c16c40c59a8a018c49a4095804a24cc01c801d0fee201404a893f01761f143e58c2d0fb20f8417b8359027a0a7414f834a81770e2c13f893480bf026c499805f07b502de4be81a68143009402486b1145500b6596847716f611d472889250e422d04016409b9a56043a046c1e9131207ca03bc68f016d00d6558803480bb25f46cc405b995e028202ccab11ab20e8c0f04035804a0cec4be894b1d0a016a015c023003624e443e822f08f9001e4be81a6800b05244c3802512fa32bc21984b712660e6c003873b0e4e1cc46258c61041e283c0028bbb039600bc05c80590056015c49c8c9918a2227c49a85d5124e34a42458b2d088e00d408880ce805f072c27684cd034100ae49a8933029202b405c802f000a24cc0548c79072200c421985d5177605244c380070e4e312c107873118c2283c39d802512fa32bc5bd80bb007e00f44af8033113e2cb43ee8925178e3394050807700fe01cc64c8da515020164015805d004a25f46578149130e001c3938c4b0e6231840028bbb126600c42198b7b124a2f1c6728da51502083c50780a10baa1c8466b839f124e2d0469486d10982124a02ec3d5054e1a6c63188271046209400480c50bfa017466d8af506222f92015c4330baa24cc39080070e6231843938c4b0e7605244c384b716f6335c012839b07a61a0c14887ff01fe00ac5c78b41124e026c04640bb839624cc00387270e76052421984b7149e031c61b80bb0d060f2c0f540c7995e05244c38933000e1c9c625820f0e623184507802512fa1cec527837d193231441bf800501522abc01884330baa2b4c5dd8b7b19ae14440408777158209ac4928bc719ca3694540806d1562356404b8493124e34a205cc0f3096e089c0c88703032502b613384ed099a397a046cd29092501de0e584b7081207ac0e4887480db2b4c5dd81bb106e13d2017cac1195e05244c38933000e1c9c625820f0e623184507802512fa10cc00280a901da00e40648c9918a21cec1948a4f06fe011401885d515a62eec5bd8cd7155e185c063826b010224943bb8bc719ca3694540802f0376249c5588d29099500be2318789005500160038025126634ac0028d810f8224d403680030072112c1be802f0b2215dc43f80810b0900be0a48933000e1cc46958005126a01b402280ed065200e46c08805083217a449c847b0486185c44f802f0e7e1e22036c433000a24cc49a80071b0220142f481490e621cec25b806d000a040a036c9391cde29d41ed82310ee100166958935011a001c39b87390e6224cc012893500da001403b408d98f2001c39b87390e6224cc2198025126a01b4002893917d61c9c39d8149096e0f6c3b8868308ca227c1e58d630ad214640e581ea80ef10cc08c802312722fac25b81cb032207ac117808112f2005605c89388027150c16e82df176900162198933000a0232003c025029210cc25b89330736072c00a8d2b0bd231744f4846500ee033426b80070006006c00e81350a2206ac040837f1b121f3c3e3879d0f0e1e0c35886ab05f9001e0e58933004a005421984b7029234ac62e83910736033426684c90bd227a42328077127203cc689889f0fee200c4028c0913ca1f1c1af87c506fe1f5c1c587e7126a001c49a8025104a1fdc0e58933086612dc0a48d2b18ba0e442f4839b048612142e782890026008c59b8dc480270f6c14b82a512b202b43d18320800f001c1c582c3054e0344146888101f221f408d4007800e0f7c01988e717d61c7c4ae40078736037c0a4893301fa24d441288270fee227c26684c9127211940e58933086612dc0a48d2b18ba17a40798025026e004c08983210696064445987a30f3a1e7c5e587b5069e089c1cb86bf000e1a6411c8c3b0bfe104411b4137839202b41ea413581da24d208dc1d715f503f61cd807f117a071c22440cd926610cc2f489e908ca072c25b8d2b18ba06841218d130fee200c40289e50f8e0dfc49a8c270b9e03f41d24077829234ac499839b09a2344c3fb8803100a21c44f280770f8900560a48933002a0dfc09b889f08662dec0128aaf13b611d45dd814f1896083c4c3897d195e335c1ff85d5111a34a405680cd073e00ac31b88bd161e326408d8b2d158624945e388cb18a238b46308ce502962a0460b87ed095631dc04b8d5905022ac2066c9330866052400a837f026e227c2ea888d015a2abc5dd814f1896261c5a084a1026a22f464c80cc826b005455784a116820524499889f1776053c6258987019a248c64c8773104a390c58b8320823712dc08d844703e22632056c0f3039612dc1cd80ad00e604d46cf85c918ba01540828193109e167c1e583c902720f6c2a185fd054a063c3198d4f0802062461d8166826f10cc5578bbb1266053c6258149130e12dc148829907a232646cf802b16821284066c43316f6276c23a8925178e07d46948721004a25f46578cd71266)))) (q (q (q (ReplayFast.packedGroup 6 0x914062c59f15c902765cf8b268097352c49f401f803e00d405384331736174449a84b9191a24ec627842d127e24cc2e788bd164e07ba00fc0a7173622a42e88dd7126a323449d8035189e359c3938b0d127e24cc2c18581117a0df400f893b117a115c21984b9058a0aac3a7888100960b845938449013a2b5200fc22d13b210642728449003e031204ec09d03d9031e0538df31acd029e646893b014e00d41fb8d4b127d031601a843d1271029e45485d115961f546b3882b0e4e160c2c087e70fc2385c47388b30d7e2ddc218864d18ce1804053894c803724d400d8d00807709b416284330fb21f544f882c9013224cc1918327059a089c01e84ad0966049457d807904b606bc1ed401b926600d45b38934803309b421d82c50866071400c84ad043207bc0408af5149200ea00cc2d9037206d4194801d0036006421b8bb904a62eb41c381230f460e5a060cb63168102fe22b893510f20fcc0ff82010806039205bc7470ebe2a02053c87f0d8e0aec2ca86e304890046640801103b100ee14d803a814b312c6d340a399ae24ec63089870255028649d889f00e234c439883e10bd62fda04dc4bb160a20f2048cb7b0e421eca046c4eb033e068203bc4eb099a0dea032ca2307d1017e3258d17107614bc4bd821e80b310d43414047927624cc03981250415010672184e0806b00d408180a1008e07d449f80051a2e34a42198b410e2224ec4c38c610136009449980650e4e312c17a81cb19ae017c00d8023182601dc6b28c9912fa12842198b7b0a1224944998041171e29ac5d7805901122abc352405f9266017c0fa893f011a1c4404d80910716029449a813b0ee1019603287c481230a3449a407789723982032c0a108660e2c046804703ea24fc04d871100be02ec3d78c130e42008c6b280051a2e34a45bd8b410a1224ec4c38c61004a24cc66b8caf0942359c4928aaf0d4a010462582f5170e0cdc5c7808900ed017e0238711127617a45cb88c11166335c39d80a103ea24fc0028d171a5210cc5bd8b410a12261c6308035013600944998caf09422494557893515821a94569805f0fc2019401a810280cb029c3e38d671aca04bc3eb8c4b05ea2e3c350851b01120ae403b405f8e7600d43e28102808f00d4081871103ea24fc49a80a11276013c2f4805f0136227c0e580470e7618dc4ce80a71ce22c3471f81631849011e01a871103ea24fc49a8caf1276013c046809b00ca028438881f5127e24d402f809b07be1ce44df80470c7e0f5408681de80cb02443328569014634ac1328519165a2cac0a880650345028e050843316f62b0473f847508d224944998035004a24d40fa893f000a345c694808d0e2224ec4c3809b03fa19942b185691a5628440a68aaf1b8214642888c4b039e03b410787711826123c64c8374812317a445b84e480cb0234388893b01360074011832301460194027893480cb023438880350136024418d893f05562a6403240a5804a1f643e540a39276150c514408d8e2224ec232808d0bd22e5a046c4650e2224ec4c38c61006a0284219809b004a24cc05b8035014a1b2c388893b0bd211944f487370e7234ac0fa893f08c224cc01e80a10866028c04d8025017e1f641c1810306de1f2c1c585f30c4201443278543044e045404640b7965a177c44f86db03ce11dc4f48d7b0fee36046168c4b05ea24fc69486650ac600142318a110e42345c5a08e510bce14540e58aaf0da20cdc67280c11682335c012893306fa32646d280b7092212ac67d8c17149a35640708ab08183030464c84b915ca123c0af8934818333942198721168224fc0028d17126634a466b80251b4a02dc24884ab19f6305c5268d5901c22ac2052c7111276118c0fa893e81470204232889f0bd227a439b80350e722fac0ab81e50d69017e1f0803500be1cdc39c88e708a5017e050843316f6017c596847708ea2b042348925004a1c4449d803507c2019449f8935126632bc05280051a2e34a42ef8cd700e607444c38c61013637744f4858315e611945578dc1137e1f1c62582f5039e0ae428887d919ca03b4427805b1aca04bc06b8491171e0144255810919f615843ff8c17083e041404484b90445019644f85b3185a387a02fc935126600f4039812507c200d402f80350205017e3e38bc50e72239c2294035806a1c4449d4035814210cc49c87f516f62e44309893319ae017c5a081f50bd21c44284893f1a5231845d980051a2e019465784a114d62ebc2948e59025e028421989390fea2dec2848bb3175e026c6b281c5172224cc2c18581155e24d43528165065a02246258a9f006902565e3805880cb24e4032873b126600e405380ab152e05144a88b8080cb0ca449980390142017c0fa893f000a10cc5bd8b410a122ecc3888c611a52335c4c389390fea07145c8802500ca201440189e5195e25f425080bb1ace1f2c5358aaf18960bd404a87d9175e12e41798ce51932028c02d8da50112134a053c0c51265019602f81f51a5224fc38885e916820284335893318c20bd4625801b003a03ec194803908662dec2848bb319ae261c49c87f5172224d456080ed008a09fc4db8a6b175e339402d8065086624e43fa8b7b0a122ecc5c889b714d62ebc672802512fa32bc4c3893306fa32646d28aaf15022ccc24980890969019617980c118c6) (ReplayFast.packedGroup 6 0x24cc0508c6105ea261c0fa893f000a345c694802512fa312c5578035177624cc2198b7b19ae2b041fa806d124a0252006c933015224d2004c015177610cc5bd8009001a13c4050866b126600940fa89870e4e25f43ea88bf127e34a40588c61155e001449a8ac1006221641fa806d1a2e31e464c8925125a010c5e38caf02d9003600a8009126a119c3358ac10866002400a893508ce072c50285ed12662b4c0fa80e7015205445a0857112722e3c5bd8e7f08ea0094250892514d600344c38bbb178e24fc0028d17125a32bc64c8d2912fa34c46308aaf18f201b4021816c801b32bc0fa8d29004a25f4393843316f639fc23a860f002a1c845dd8cd71276152c1f685d319922abc599807a801324d44998009015e2c5c00a81cb001200340388933015e00ac0b888a90bda249c49f800f049a10cc2b8893904d22eec5968477009a39443908b7b16821b4450a8475124a2f1c4968c99004e2af446188c50101009e2b88939004a25f459686d1195e012a007c43316f62cb423b8475002a2eec004800d00e224cc0268e51125a24945e38721168200ac0b880250da2285448a88a90bda249c49f80051a2e1f544be8d29004e02bc4c3800f0c6e0f7c27684e90d2e08ec11e81651056359c23282ad162e0e2c271887f19320c6426f824b0f420c9407b402b801a01c42e78934801324cc2198b7b165a11dc23a80150e422eec015893d193225f400484f10cd607d4557893f1a522b0c6768281148e001449a8925125a0cdc68b8c79008632bc07a4009805624f44be8c9908662dec596847708ea22a400a81cb0e422eec00481f5127e34a45238005094e345c5a084a1005a1b444968b87142624546578c5100a632bc2198015039624f452384a709421c845bd8b2d16821b445c38bbb142611dc23a892d0b8a09a401685d512fa32641db893504c224e4028804a80a72f840258c750145010e69d881f0085014655e808080972454628893b18c2261c0fa893f000a345c6948b2d0e422eec2198b7b19ae019c0b68d391a761034207887701f6148c67a8919171e15c455f8286801300ac49e8015039610dc025893f07560cbc0298939126a2d8c65980a90bae05bc2e2827904ae099c004804b127e00540e583ab126a32cc0298939015209e42eb8b63005624f437887d500a201843f28abd07da14d403c40098c4e020449d8061058a2bec069800900e6115c34d86310c5a18bc155857702461fc43f088ea80e724ec16280a916c61884232869b054e0f540398510810324f437887d50e3a1f941f682bd00f30f741e682bf1021018649a8015015217141338257009624fc0e58cb302de0cbc21b893b058a115c57d864f0f1203541ea80730a21014e00a85711269012e015893d0de21f5400a81cb009602040398053159221fc46480610ae224d2030c7a1067a005403987d50de22bd425d88a91272018429989350b6a01c41628433086e072c5b18cb30152188c2eb8b1f0b8a09e431285fd02820234232809b08a9018649c87a1067a00540398071058a01e42bb841f0a8624d45b18cb30152175c58f827908be0e640a0869a80a7014c0a9404b948e00540e588a9005624f43788061009615c449a404b9272243c2da80150866171413481cb071a129c015893d0faa2b2c454804b127a1f5425d82bf08da0cf445d8624809707ac2cf830d0096090411f846d0e3630d4477874118f9026e113869a80c310cc0f789750135012e49c890f0b6a22a4186835d04360182015c015039610cc03f837d022e123c6ae804b005602740fa820d031a029c00a807f06fa123c0258117013a07d41d584e1015224d2053c0a70b8a13840cf83a1023e048426c40a7815224d204ec1cb127e390c103821d0491012e21984b91152072c278869703ea175449f8e43021624d2015c43303963574244893f03ea08340fc824f04a205bc1dc82a0802b00546a5893e802b00ac00a893d0a2e24d2015c1cb002a24f42198035075612e449a804b068a0f5c015893b058a115c499837d0e4e10b40a185cf0a8e2cdc23c87708097012c38e823317863a0a025c015127a12e449a8b9b00961214499837d06ca0ba44ae404b802a24f449d88bd130e00d449a82cb18c213445c7843316f62cb4560846914d611dc23a89250972012c657860f173622a42e887211936335c1a68349189e1c9c4998d2914322abc6e0837d11560cdc05e81430a521ffc72c8d570d1e0e8c02d88171a6e2a0460b87e9143e02740ac8cb717de076c0b58d16813b10cc5bd80c10c71012e11080c8805708cc38e8bc31d05007e2fb80c51631005601a8c8d12760b1405384b91bae24d45cd801f00960eac22b88bd143624e404e801509e2204200acdd7126a031c45480a7173600d4646804b059624cc1be80bd003e24ec45e8457058a286c49c86cb013a0eac1c584b9002a24e449d8457058a1074583856714fe0aac01540158192029c6eb89351736007c646893b009622f401a8457058a286c04e8933086e02ec165822f071612e42bb80cd09e2323449d80350096115c162801f1bae286c49c85690f1a24cc21b8935059602ec11780a707560e2c25c81a1099a089c327805107ca005439189d8819b00d422b83ab058a1ae446d8227039a13ac266808d0a0902f62e8841f0c56158401f80bc819322a42e88225061a)) (q (ReplayFast.packedGroup 6 0x25f46958cd700ba305c3f48c99155e00b45a285d1058a2b4c21b8939171e1b2c00c87370e7218e4272822b003e148c2b4839d01761e743ca4019839610cc00284f1065e0eac49d8009059602b422b8027193225f43908ad316f600b45a28aaf18f218e46098084802f24fc45d8b350fee2d0c39c803702661ac422189e4801f24f40078d5d041a063400b83ab0596115c0568026802f24e449f8da30b662da2009c0011776004c00c893c8027001427881cb1a5610cc0048437097201fc1be800f091e357449c88690756081c0178347069201c458f82c50b9e089c19f8d6d059d00065608b41000a10cc0098001165a1c84271801b00021c842198b41165a138c5608013155e00cc00980050fee005c0098bf0802f340427880a91272188c00b4033803200ca00dc93d09720df401f8b41193624f45968aaf15a600140e58caf003600340048c4b13f632dc3908ad30866335c5f78849198633140c187ab089e1ec4257803b086601fc25c8ad3000a002421b8c4b16f61fd413684db1bbe2e445d3886906a62b3201dc939171e024200dc03b007a0eac00d83688077335c0048c4b001a25542198b7b168214245c28925178e2a7c4a289fb0fbe305c10788cb00561fa401d837d12722e3c4d480410e4200140048c4b08662dec26d89131622304c50886f50cfe032c4508c5e808325ac41786cf102d00fe0e584f10152123c58b8cb301ba05bc2a3403d97e224fa01dc64b00ca2fc46944033800a24fc1d58d2912fa0024625800d12aa10cc5bd8b410a122e144928bc7153e251410788cb00561c845698cd71a02010449c8b8f193227ec657805d012e0fb460b87e918ee1b3c03285d315a1006e27880048003004c28b80011279005e38288c7121e16d4142885e800300142338d2f000217a449f80170076038a00cc72f048d005e49c88c70a6d004e5a080170012312c006843316f614245608b85124a2f1c54f820f1196001466b893b18c2261c5588e850056004c2338517193235643ef8c170fd2006c5a287210ba231d436580330e420014004893b058a10cc21b8b7b01320ca402282d903720de400c8b8f123233d45e4845b07120c62019c01f19ea24645b38b8e803f1ffc6aa82cb151624fa00dcc99127a25f400f800508ce24f43fb8b4306ae1ce401b801b0009007e66b80091276261c0068c4b18c22ac46ac881d1a5231dc51183e9105e32bc4b54019800a24f401d826d086610dc00c82d9037212ec0c04013801a00246258c61156224ec4c3843319ae2cb439084e3168a23cc3ef8c170fd200f459680090e4210cc2718b4512fa010c5608b2d00121c8421984e3168a00346258c61156224ec4c388f3000a2abc66b80470756025c0258d29009a24ec00488bd000a0eac009800906fa001416285cf006610b420d81cb06560bc2009cb2716861fdc1628caf05960df403f84b90baa227c5968aaf15a604ec1ab80bd0ffe1ce4028803f003e18bc0298cf3011e10741c8801280a725f439080091276261c6308c4b08662dec66b805f105e120c2a68b8f0b66137413d405186fa01fc4ae404d81521382025c93b0012001416583ab06fa10cc25c897d0baa227c3908b2d130e31845608ad318962dec66b8c7714460fa4417804b1276002445e800505960df421984b90e422cb4162898718c22b4c21b8c4b16f610d414c8bbf19e605a45938caf0ffe01dc2908227171e0704642404b9a2e076c0208d391a7604ec0e5810705c61ffc2b0862f195e007c290803f171e0514097404780120df421984b912fa1c84002893b058a261c6308ad318962dec66b893f1a4e20ec3fb8a1f008e335c04b404798ee02d41f484350d060a645df882f02d21ffc657854d0a4214345c782ab03ba04fc0e083a680873264016403d927a326c1be848f005a018c53b40379272368c229402d99ae00340048c4b18c22ac449d898711e6207400282c5039613c4657896b105e192c0328d271a52115c056805f06f602e41f3869a805721440434027800a040405484f103960b14219807f06fa123c6ae82a10126234411489170601005e7458932802b24f41be80a90866005c00284f103960574037803701a60582006c00509e2072c390893508662dec0068933155e2d8c054827907ea0e345a086a501c22e1c5968b67007a2e3c0448913002224ec0388731008d004600283f7127e243c3fb88bb00d1003649c800509e22b0449a843312662d9c0064007800a10cc00484370972001a007c0b300210036596846916f624e45c887f50fa629ac1844007858a00f445786de800b24d44998035000a045c2cf837d0866072c6ae848f00fe07d472185d5113e24fc42c8b1718f2030c427805512ba027446880ef01e217f427684e9052a101c31980a10f22089c152818f0f4a262c20082d70ee1001601a81cb126602840068935000a001c0d4819505b231e46b24007806a32643c88031001224cc0508c6105ea261c39081f51a522eec0128c4b08662dec66b8b41094224945e380a5000e003c0128009126600d4050879118c20bd464c8bbb08662dec0188925178e029400380051a7234ec2068877126a261c0fa8d291896335c02e8493012e3564558806b0a4633245358b8f132a05ec0bc811d05b23592007cb2d0da228545588d590fbe025c2494005926a32643c880310012) (ReplayFast.packedGroup 5 0x24d2003c933002e006c49d83e10032345c694893f1722312c1078987195e318400587f516f62eec01a801d0046008415287711aca37f455f817f02e62584596846905a201ac672800d15623a140038527004e01540418cf519ae018a01ac0171266006c49d83e1003224fc01a8017126624fc0df803910d600ac26b8865126900d617b829b113e00d405d8037001e00946808934804f24cc25d8027001e0d8a01bc0171266000c44f829b0036002c0df8037108e0c0c41f82b1055e167c1ad83dd130601fc0f58361004a340449a4035802e24cc00581bf10d600ac01a89cb07b612ec6bb811c806b005c26b893f037e04a44b689348057005c49981bf001632d4017893c803324cc00b893f037e002c0968b15149e204c01c84b11a3e21c425d83a8802f24d4499802b0016006449e807f002e0ed408240179272014c25d80168033006449c402b927200ac4998035127a0df403f80a911a2009449c8043059624fc0264035926624f41be80a901d5006e02180490b02010401a893b126a019400d8069059601bc02d893914e600fc036406f9266006c024893501560df42b085b6808324fc0208b6880db24fc49c812907fa1d5a00dc069003624f2034c6b10091019e59e89328003155c045800106cd019649981710b9d018e000807480c300042c5404980020122014c0010051017e000840a80b7000417d405580020ec2029c001093d01460008204809b0004481404b80020cca023c001090d01160008654808700042404041800210e201fc0010a7100f600089f680770004615403780022642019c001067100be0008c0c805b00042c4402b80023582013c0010615007e00082a280370004515401980022cba00bc00115b500560008a2a8027000470540118002049a007c001183100164d88001926a24cc0028b63000100364658a9f00b5002603e893c800f32bc05b4001926600140008bbb1a56072c278801312760024596801516ce05741fb85d1127209a4133893f0022243c00388bb0d9a1fdc2da87a1056a216c312887f10c61c4a004c013127610cc0008005020213c40e58bbb001e004c49d80011a562eec00b897d001a0024625801318c22ac449d82f508662dec5a0850915822e144928da900021c845c3851f153e261c742802b000a13c40e58d2b17762b4c21b8cd707560b2c1978457015a01740138c170fd232640168b45155e006409984d11c76160c2c08b9109ca2d0c39b89d9055602fa00cc0011776072c219800509e20cbc1d580131276002416580ad08ae009c6308b7b168214245608b85124a36a43908b870a3e00346258ab105ea2a7c4c38e850056))) (q (q (ReplayFast.packedGroup 4 0x2d5a002c0171266006c6808934800324d400b89330e761ce439380070e6e0114004893d19320034694893f1276318417a8caf12fa314400d8013000a002c5bd8bbb1a020e740188bb3178e029402e8019002e24cc49d869b054a09840df804f145204c400080470632084c10c803906820e2400a401999ae128460b806b0fda07545598096802b2eb4527400d802e24cc00d89351a0207d2004c933002e24ec0098045000a002c0df837d098e0a6402b87f3161e0be44e5847f077a38ac45d84b0800f005c499800708b20acc00a8024800f24cc00b893b18c21c9c17a8c4b130e32bc39d801b00162dec5dd80110052001c1be8e3919ae24f464c838b12fa314449a8ac114ea17e4680803117662f1c052805d182e1fb4006800514522e140fa806b1a522ac400481d4800f005c00880290e7606fc49d800706520c8c435802b09ae018449f88651269003668b802d1aca34a402540059266005c1928323064e0ca400581bf025a347c2a184bb098612f4002803b04c6135c495893e800f004401487270e76001c00b8933003600b40128d011269001e4998017003606fc49f8007001a003c00f8025013e109c21483ad14d9003600b893b07c2006449f83a9001a007405d8036803b24fc00b81bf10ca24d2006c017126624ec0df8b0f10ca) (ReplayFast.packedGroup 3 0x6c00581bf097e01fc000873b08421cc43938425082624ec001824f08b60df42628255143a2bec14d800903de2c1425d8032800724cc03f8067000500063988000800724cc00b81bf0016016467f4001800200b40028024800324cc00b80011a2e1ce40038737008a24ec630872705ea32bc39d801b037e2eec49f8d29001a0df41bf8cd7127a32644be802f001e135c49a8d010c862bc43ab80310a86000c05d8bb3073a2f1c0528051155a2c0c6488578801b00040038c2d0e721cdc393873b001a24cc00b889f127e011449d81bf007a00bc00784d705b60a6c58788651269003600280248013005c499837d1676)) (q (ReplayFast.packedGroup 1 0x440018933002e006c68089348007248c44f400180060004232805e8007000c49e80010e6224ec22b802d127d000e001800108ca017a001c0171266) (ReplayFast.packedGroup 0 0x2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000820088400000000a0005000000000000000044020001820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000820088400000000a0005000000000000000044020001820000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000820088400000000a0005000000000000000044020001820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 60, 77, 86, 90, 156, 158, 173, 175, 210, 215, 219, 229, 235, 250] 0x4000820088400000000a0005000000000000000044020001820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j2.mp hpred)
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
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j14.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 105 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j3.mp hpred)
