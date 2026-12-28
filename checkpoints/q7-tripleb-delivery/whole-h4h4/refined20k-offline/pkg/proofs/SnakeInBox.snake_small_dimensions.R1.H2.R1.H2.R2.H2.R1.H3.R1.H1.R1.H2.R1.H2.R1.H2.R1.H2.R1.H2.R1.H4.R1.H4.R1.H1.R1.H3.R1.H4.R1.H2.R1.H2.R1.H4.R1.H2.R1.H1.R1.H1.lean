import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x13a2340e80d)) (.fork (leaf 0xc217c2d84f) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1035ff3fc)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0xcdd94242)) (leaf 0xfe1ec3986b)) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x137e684ce)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1da3ac668cb)) (leaf 0xe21bc3384f)) (.fork (.fork (leaf 0x1021041f831) (leaf 0x11b62f26e)) (leaf 0x388350660c818a30842044))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xe7dc8250)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x14785e)) (leaf 0x1e23bc758cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xa213c2684b)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x2b7))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x110619268)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xdcdb224a)) (leaf 0x19a2b44688b)) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1438d6)) (leaf 0x1be36c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x11d88a)) (leaf 0x1e83b0740e618829032)) (.fork (.fork (leaf 0xd216424809) (leaf 0x12a64d276)) (leaf 0x1de33c6384f))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x12d8aa)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1626bd578)) (leaf 0x10ea1b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(prev h 23 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(inc h 8 4 (by decide))⟩,(up h 61 [63, 57, 53] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 38 6 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 55 [56, 51, 39] (by decide))⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 30 5 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(inc h 15 7 (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 27 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 12 6 (by decide))⟩,(up h 70 [69, 86, 102] (by decide))⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 111 [109, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 57 [58, 59, 61, 49, 41, 25] (by decide))⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 34 7 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 50 7 (by decide))⟩,(conC h 6 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x14227c1081f)) (.fork (leaf 0xe619c31823) (leaf 0x15587a))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x10a60d418)) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xd5da4246)) (leaf 0x14622c41803)) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x13d673282)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xb5d64234)) (leaf 0x1021c436869)) (.fork (.fork (leaf 0xce13c24847) (leaf 0x12363f272)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xeedd63aa)) (leaf 0x17e27c4b88f)) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x15b6af292)) (leaf 0x3e87b0f41e638859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17a2b44e88d)) (leaf 0x1d61bc3582b)) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x11562326a)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xe2dbe24e)) (leaf 0x1aa2744a893)) (.fork (.fork (leaf 0xe615429813) (leaf 0x149e8c288)) (leaf 0x1da3ac658ab)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0xc658523e)) (leaf 0xee1cc2b837)) (.fork (.fork (leaf 0xd616c25843) (leaf 0x132e5e27c)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0xfe5f525e)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x14e8ec)) (leaf 0x2102202402803004))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 25 6 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(inc h 10 6 (by decide))⟩,(up h 65 [69, 81, 1] (by decide))⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 40 3 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 1 5 (by decide))⟩,(up h 56 [54, 52, 64] (by decide))⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 32 7 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(prev h 17 7 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 48 7 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 53 [55, 21, 117] (by decide))⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 28 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(inc h 14 4 (by decide))⟩,(up h 74 [73, 78, 106] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 43 7 (by decide))⟩,(up h 117 [118, 101, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(inc h 6 3 (by decide))⟩,(up h 59 [57, 43, 27] (by decide))⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 37 3 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(inc h 22 3 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 53 1 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x7e0dc0f817)) (.fork (leaf 0xbe15c2781f) (leaf 0x153876))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x107607262)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0xd1d9c244)) (leaf 0xf61cc2d83b)) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x13ae6e280)) (leaf 0x3e86f0dc1b63284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xb1d5c2b6)) (leaf 0xfe1bc3384f)) (.fork (.fork (leaf 0xaa12422843) (leaf 0x11f637270)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0xeb5cf252)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1566a5290)) (leaf 0x1ea3cc698b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x20238440861)) (leaf 0x1d21a433849)) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1358ba)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xdfdb824c)) (leaf 0x31c3385709011e2284300e)) (.fork (.fork (leaf 0xae15429843) (leaf 0x146685508)) (leaf 0x3b0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0xc2d7e23c)) (leaf 0xfa1d42a835)) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x13d84a)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xfb5ef25c)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x165ec4586)) (leaf 0x5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 24 7 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(inc h 9 5 (by decide))⟩,(up h 61 [57, 45, 29] (by decide))⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(inc h 39 5 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(prev h 0 4 (by decide))⟩,(up h 55 [51, 63, 39] (by decide))⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 31 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(inc h 16 7 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 47 4 (by decide))⟩,(up h 121 [122, 105, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 52 [51, 36, 116] (by decide))⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 13 5 (by decide))⟩,(low h 71 [72, 69, 67, 87, 103, 7] (by decide))⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 42 7 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(inc h 5 3 (by decide))⟩,(up h 58 [62, 42, 26] (by decide))⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 21 4 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 51 7 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1622b41882d)) (.fork (leaf 0xee1bc33863) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x10d613424)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xd95ab248)) (leaf 0x15226444809)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x14167b284)) (leaf 0x3b83f0700dd1a83304e05c)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0xb9d6c236)) (leaf 0x1e61ec39863)) (.fork (.fork (leaf 0xa212423809) (leaf 0x126e46274)) (leaf 0x1ba3346288d))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x12c828)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x15eeb656a)) (leaf 0x1ea3cc6a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1da3ac568ab)) (leaf 0xfa1b43584d)) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x11862926c)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1288a0)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0xea15429845) (leaf 0x14d69328a)) (leaf 0x3e8770ec1d63886506a)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xc9d8c240)) (leaf 0x1021e434839)) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x134e624c2)) (leaf 0x1ea35469855))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x130830)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x1706d929e)) (leaf 0x14620c11803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(prev h 26 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(inc h 11 6 (by decide))⟩,(up h 68 [76, 84, 4] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 41 4 (by decide))⟩,(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(inc h 2 6 (by decide))⟩,(up h 57 [61, 49, 121] (by decide))⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 33 7 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 49 7 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 54 [53, 62, 38] (by decide))⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 29 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 44 7 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 7 3 (by decide))⟩,(up h 60 [64, 52, 28] (by decide))⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(prev h 37 7 (by decide))⟩,(up h 106 [105, 122, 42] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x7a0d40e815)) (.fork (leaf 0xbe16c2b81f) (leaf 0x152874))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x105e04262)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x122814)) (leaf 0xfe1ec3583b)) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1408d0)) (leaf 0x1be36c6585b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1be36c6b8d3)) (leaf 0xde1ac3382f)) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1388c0)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0xe95cb252)) (leaf 0x17a2744681d)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x153ea028e)) (leaf 0x2023c4778e9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0xb215c2a853)) (.fork (leaf 0x1d21c434867) (leaf 0x2bf))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x11161b434)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x12689c)) (leaf 0x13e2444788b)) (.fork (.fork (leaf 0xc214426811) (leaf 0x145683504)) (leaf 0x1ea3b4728c5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0xc0d7a2f2)) (leaf 0xfa1d439835)) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x12c651278)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xf8dea25a)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x164ec2582)) (leaf 0x3f47d0f41d83705e07c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 24 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 61 [63, 53, 29] (by decide))⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 55 [53, 51, 23] (by decide))⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(inc h 16 3 (by decide))⟩,(up h 78 [70, 94, 14] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 46 6 (by decide))⟩,(up h 120 [119, 116, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(prev h 27 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 71 [72, 69, 79] (by decide))⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 42 5 (by decide))⟩,(up h 114 [118, 122, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(prev h 4 6 (by decide))⟩,(up h 58 [57, 62, 26] (by decide))⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 35 4 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 20 6 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 51 5 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0xde19c17827)) (.fork (leaf 0xee1a433863) (leaf 0x185703604))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x10c611266)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x124898)) (leaf 0x18628c41803)) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x13ee76282)) (leaf 0x1fa3746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xb7d68236)) (leaf 0x1e61d439863)) (.fork (.fork (leaf 0xce15c23843) (leaf 0x125643274)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xf0dda256)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x15deb4566)) (leaf 0x1fa3d4798e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x17e2dc4f897)) (leaf 0x1d61ec3582b)) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x116e2626c)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xe3dc037e)) (leaf 0x16e2644b893)) (.fork (.fork (leaf 0xe615c29843) (leaf 0x14c69128a)) (leaf 0x1d632c5586b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xc7d8830e)) (leaf 0x1ee1dc33857)) (.fork (.fork (leaf 0x19a13425845) (leaf 0x133e604be)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xff5f73ec)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x14f86e)) (leaf 0x3f07c0f01c030040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(inc h 26 3 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 65 [81, 97, 1] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 40 6 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 2 2 (by decide))⟩,(up h 57 [58, 49, 121] (by decide))⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 33 4 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 18 4 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 49 5 (by decide))⟩,(up h 122 [121, 126, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 53 [61, 21, 117] (by decide))⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 29 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(prev h 14 6 (by decide))⟩,(up h 75 [76, 73, 91] (by decide))⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 44 5 (by decide))⟩,(up h 117 [101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(prev h 6 6 (by decide))⟩,(up h 59 [51, 43, 123] (by decide))⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(prev h 37 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(prev h 22 5 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 54 0 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x4207c0e81b)) (.fork (leaf 0xe61ac33863) (leaf 0x154878))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x10960b414)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x123896)) (leaf 0x1021fc3d85f)) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x13be70280)) (leaf 0x3e86f0dc1b63486509a)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x11a804)) (leaf 0xfe1bc2782f)) (.fork (.fork (leaf 0x9e12423843) (leaf 0x12163b272)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0xed5d3254)) (leaf 0x17e2844f897)) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x1498e2)) (leaf 0x1ee3cc69873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x2023c440871)) (leaf 0x1d61b435863)) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x11462126a)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xe0dba24c)) (leaf 0x16625449883)) (.fork (.fork (leaf 0xb615429843) (leaf 0x148e8a288)) (leaf 0x1f23a472869)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0xc4581300)) (leaf 0xf21dc2b837)) (.fork (.fork (leaf 0xd613c25843) (leaf 0x13065927a)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0xfc5f13e0)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x168eca592)) (leaf 0x4e01c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 25 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 63 [64, 61, 47] (by decide))⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 39 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 55 [63, 39, 23] (by decide))⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 32 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(inc h 17 4 (by decide))⟩,(up h 79 [80, 75, 95] (by decide))⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 121 [123, 105, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 53 [54, 49, 117] (by decide))⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 28 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(inc h 13 7 (by decide))⟩,(up h 73 [74, 65, 89] (by decide))⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 43 5 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(prev h 5 6 (by decide))⟩,(up h 59 [60, 43, 27] (by decide))⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 36 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(prev h 21 6 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(prev h 52 6 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0xba15426845)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x10e615428)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xdbdb024a)) (leaf 0x15623c45883)) (.fork (.fork (leaf 0xe214427849) (leaf 0x14267d284)) (leaf 0x1be36c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0xbcd722e2)) (leaf 0x3c83d0740e618829032)) (.fork (.fork (leaf 0xb212422809) (leaf 0x128649276)) (leaf 0x1be33c6584f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xf4de2258)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1616bb296)) (leaf 0x1fe3dc798d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ee3cc5b8b3)) (leaf 0xe21b42682d)) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x13783e)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xe6dc6250)) (leaf 0x17a2844e895)) (.fork (.fork (leaf 0xea1642a845) (leaf 0x14f69728c)) (leaf 0x1da3ac728cd)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0xcbd9031e)) (leaf 0xfa1ec3983b)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x136e664ca)) (leaf 0x1ee35c4b857))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1025fd3f8)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1736df2a0)) (leaf 0x15222414809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(prev h 26 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(inc h 12 4 (by decide))⟩,(up h 69 [71, 65, 85] (by decide))⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 41 6 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(prev h 3 5 (by decide))⟩,(low h 57 [58, 61, 49, 41, 25, 121] (by decide))⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 34 3 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 19 5 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 50 5 (by decide))⟩,(up h 123 [121, 127, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 54 [56, 38, 22] (by decide))⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(inc h 15 5 (by decide))⟩,(up h 78 [80, 74, 94] (by decide))⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 45 4 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(prev h 7 7 (by decide))⟩,(up h 61 [62, 57, 29] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 38 4 (by decide))⟩,(up h 107 [123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(prev h 23 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x7e0bc0f80f)) (.fork (leaf 0xbe16c2b84f) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x131832)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xced96242)) (leaf 0xfe1ec3983b)) (.fork (.fork (leaf 0xde14427847) (leaf 0x1386694d0)) (leaf 0x1ba36c6585b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1de3ac678cb)) (leaf 0xe21bc2782f)) (.fork (.fork (leaf 0xc611421803) (leaf 0x11c63126e)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x129822)) (leaf 0x1ba2844e81d)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x152e9e28e)) (leaf 0x3dc3f8780ef1cc3385706e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0xde1ac2784b)) (.fork (leaf 0xe21a433849) (leaf 0x2bb))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x110e1a268)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xdd5b324a)) (leaf 0x19a2744888d)) (.fork (.fork (leaf 0xe214426849) (leaf 0x144e82502)) (leaf 0x1be35c6789f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0xbfd782ee)) (leaf 0xf21d439835)) (.fork (.fork (leaf 0x9e13425843) (leaf 0x13c8c8)) (leaf 0x1de37c6784f))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xf7de825a)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x14c8e8)) (leaf 0x2023f47a8dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(inc h 8 6 (by decide))⟩,(up h 61 [63, 57, 29] (by decide))⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(prev h 38 7 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 55 [56, 39, 23] (by decide))⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 30 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 46 4 (by decide))⟩,(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 27 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 12 7 (by decide))⟩,(up h 70 [72, 78, 102] (by decide))⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 42 4 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(prev h 4 4 (by decide))⟩,(up h 58 [57, 60, 26] (by decide))⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 20 4 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 126 [128, 122, 110] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x15a29416825)) (.fork (leaf 0xe61ac31823) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x10ae0e41a)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0xd65a5348)) (leaf 0x14624c41803)) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x13de744e6)) (leaf 0x1ba36c6a89d)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xb6d66234)) (leaf 0x1e61dc3a873)) (.fork (.fork (leaf 0xae13c23843) (leaf 0x13a8c4)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x12b8a6)) (leaf 0x1be27c4781f)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x15d6b3294)) (leaf 0x3e87b0f41e6388690b2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x17a2d44e895)) (leaf 0x1d61ac3184b)) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x13683c)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xe35bf24e)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x14585a)) (leaf 0x1de3ac658ab)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xc758723e)) (leaf 0xfe1dc2b837)) (.fork (.fork (leaf 0xda13425845) (leaf 0x13365f4bc)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0xfedf63ea)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x16c6d129c)) (leaf 0x2402803004003004))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(prev h 25 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(prev h 10 7 (by decide))⟩,(up h 65 [73, 81, 1] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 40 4 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 1 7 (by decide))⟩,(up h 57 [58, 59, 121] (by decide))⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 79 [71, 111, 15] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 49 4 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 53 [49, 37, 117] (by decide))⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 14 5 (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 117 [119, 101, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 6 5 (by decide))⟩,(up h 59 [63, 43, 27] (by decide))⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(prev h 37 4 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(prev h 22 4 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 53 6 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x13e25c0f817)) (.fork (leaf 0x1021842c821) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x108e0a264)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xd2d9e33a)) (leaf 0x1021f43a86d)) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x13b66f280)) (leaf 0x3786e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xb2d5e2ba)) (leaf 0x1de1bc3384f)) (.fork (.fork (leaf 0xaa13424845) (leaf 0x139842)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x12a8a4)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xb215c23817) (leaf 0x1576a7290)) (leaf 0x1ea3cc59873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0xee1cc33863)) (leaf 0x1d61bc3686b)) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x113e2026a)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xe05b924c)) (leaf 0x12223c46889)) (.fork (.fork (leaf 0xae15429813) (leaf 0x1448d8)) (leaf 0x3d0760e81ca38862064)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0xc357f2fc)) (leaf 0xf21dc39857)) (.fork (.fork (leaf 0xd61342580b) (leaf 0x12f65727a)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xfbdf025c)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x1686c929a)) (leaf 0x7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 25 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(prev h 9 7 (by decide))⟩,(up h 62 [64, 58, 54] (by decide))⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 39 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(prev h 0 6 (by decide))⟩,(up h 55 [51, 39, 119] (by decide))⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 47 6 (by decide))⟩,(up h 121 [122, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,(up h 53 [54, 55, 117] (by decide))⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 28 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(inc h 13 6 (by decide))⟩,(up h 72 [71, 70, 68] (by decide))⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(prev h 5 4 (by decide))⟩,(up h 59 [60, 57, 43] (by decide))⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 36 3 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(inc h 21 5 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 52 5 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1722dc1c837)) (.fork (leaf 0xee19c31827) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x10de14426)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x12589a)) (leaf 0x11e23445883)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x141e7c284)) (leaf 0x1c237c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xbbd702de)) (leaf 0x1e61cc31853)) (.fork (.fork (leaf 0xd212423809) (leaf 0x13b846)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xf3de0258)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x14b8e6)) (leaf 0x1f23dc798d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ea3cc5a8b3)) (leaf 0xda1ac2682d)) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x118e2a26c)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xe65c5250)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x14685c)) (leaf 0x1e23b4758e5)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xcad8e240)) (leaf 0xfa1ec3986b)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x13666527e)) (leaf 0x1ba35462855))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x101dfc260)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x1508f0)) (leaf 0x12222408809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(prev h 26 6 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 69 [70, 71, 65] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 41 5 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(prev h 3 3 (by decide))⟩,(up h 57 [49, 41, 121] (by decide))⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(inc h 19 3 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 54 [53, 38, 22] (by decide))⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 29 7 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(inc h 15 4 (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 7 5 (by decide))⟩,(up h 61 [62, 57, 53] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 38 3 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 23 3 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 55 1 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x13a2540e815)) (.fork (leaf 0xbe16c2781f) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x106605262)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xd0d9a244)) (leaf 0xf61cc3585b)) (.fork (.fork (leaf 0xde13c25847) (leaf 0x13a66d280)) (leaf 0x3e86f0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xb0d5a2b2)) (leaf 0xfe1bc3582f)) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x11e635270)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0xea5cd252)) (leaf 0x1ba2f44e81d)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x148860)) (leaf 0x1ee3d4798b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0xee1cc2b853)) (leaf 0xf21a433829)) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x111e1c436)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xdf5b724c)) (leaf 0x19e27c4788b)) (.fork (.fork (leaf 0x1a214426811) (leaf 0x145e84506)) (leaf 0x3d0760e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x11e80c)) (leaf 0x1ea1d439835)) (.fork (.fork (leaf 0xb613425843) (leaf 0x12d653278)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x12e8ac)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1656c3584)) (leaf 0x2023fc778bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 24 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(inc h 9 3 (by decide))⟩,(up h 61 [57, 53, 45] (by decide))⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(inc h 39 4 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(prev h 0 2 (by decide))⟩,(up h 55 [53, 63, 23] (by decide))⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 31 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(inc h 16 5 (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 121 [122, 123, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,(up h 52 [51, 60, 20] (by decide))⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(prev h 27 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 13 4 (by decide))⟩,(up h 71 [69, 79, 103] (by decide))⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 42 6 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 58 [57, 26, 122] (by decide))⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 35 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 51 6 (by decide))⟩,(up h 127 [128, 119, 95] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x620bc1682b)) (.fork (leaf 0xd219c31827) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x10ce12422)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xd85a9248)) (leaf 0x15224444809)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1428d4)) (leaf 0x1fa3746d89d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xb8d6a236)) (leaf 0x1e61dc39863)) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x125e44274)) (leaf 0x19a32c6284d))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xf1ddc256)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x15e6b5568)) (leaf 0x1ea3cc728b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1da394568a5)) (leaf 0xe21b43584d)) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x11762744c)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xe45c1380)) (leaf 0x1ae27c4c897)) (.fork (.fork (leaf 0xe616c29843) (leaf 0x14ce9228a)) (leaf 0x3e8760eb1c43285506a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x120810)) (leaf 0x1ee1dc2b837)) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1346614c0)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xffdf83ee)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x16f6d729e)) (leaf 0x11620c05803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(prev h 26 4 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 11 4 (by decide))⟩,(up h 68 [72, 84, 4] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 2 4 (by decide))⟩,(up h 57 [59, 49, 121] (by decide))⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 33 5 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(inc h 18 6 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 49 6 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 54 [53, 56, 38] (by decide))⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 29 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(prev h 14 7 (by decide))⟩,(up h 75 [76, 79, 107] (by decide))⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 44 6 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 59 [43, 27, 123] (by decide))⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(prev h 37 6 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 22 6 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 54 5 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0xf616c1d81b)) (.fork (leaf 0xd619c31823) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x109e0c416)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xd4da2246)) (leaf 0x3f83f87a0ec1b82f03e)) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x141852)) (leaf 0x1c23746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0xb4d62234)) (leaf 0x1021c43786d)) (.fork (.fork (leaf 0xce12423843) (leaf 0x12263d272)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0xee5d5254)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0xee15c29847) (leaf 0x15a6ad292)) (leaf 0x3e87b0f31c434859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x2023f44087d)) (leaf 0x1d61bc35863)) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x114e2226a)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x12781e)) (leaf 0x1aa2644a893)) (.fork (.fork (leaf 0xb615429813) (leaf 0x14968b288)) (leaf 0x1d239454869)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x11f80e)) (leaf 0xee1cc33857)) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x13165b27a)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0xfcdf23e2)) (leaf 0x1101a7)) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x1696cb594)) (leaf 0x73066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(prev h 25 5 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(inc h 10 4 (by decide))⟩,(low h 63 [61, 59, 55, 47, 31, 127] (by decide))⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(inc h 1 3 (by decide))⟩,(up h 56 [55, 54, 64] (by decide))⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 32 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(inc h 17 6 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 48 5 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 53 [55, 49, 117] (by decide))⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 28 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 74 [73, 76, 106] (by decide))⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 43 6 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 59 [57, 51, 43] (by decide))⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 36 7 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(prev h 21 7 (by decide))⟩,(bitC h 18 1 1 (by decide))⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 52 7 (by decide))⟩,(filled h 50 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0xde19c27847)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x2b3))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1348b8)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xdc5b124a)) (leaf 0x15a2744688b)) (.fork (.fork (leaf 0xc214427811) (leaf 0x142e7e284)) (leaf 0x1fe37c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0xbdd742e6)) (leaf 0x3c83d0760e81cc29032)) (.fork (.fork (leaf 0xb214424809) (leaf 0x12964b276)) (leaf 0x1de37c678c7))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xf5de4258)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x161ebc576)) (leaf 0x1ee3cc6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ea3946a8c5)) (leaf 0x1da1b42682d)) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x11a62d26e)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xe75c7250)) (leaf 0x17a2844e88d)) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x15069928c)) (leaf 0x1da3ac668ad)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x121892)) (leaf 0xfa1ec3583b)) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1376674cc)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x102dfe3fa)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x151872)) (leaf 0x7a0b40e80d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 12 5 (by decide))⟩,(up h 70 [69, 78, 86] (by decide))⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 41 7 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(prev h 3 7 (by decide))⟩,(low h 57 [58, 59, 61, 41, 25, 121] (by decide))⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 34 5 (by decide))⟩,(up h 103 [99, 111, 119] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 19 7 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 50 6 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 54 [38, 22, 118] (by decide))⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 30 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 15 6 (by decide))⟩,(up h 78 [80, 70, 94] (by decide))⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 45 6 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 61 [62, 53, 29] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 38 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(prev h 23 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [6, 14, 22, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0xda1341680d)) (.fork (leaf 0xc217c2b84f) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x103e00260)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0xce595242)) (leaf 0xfe1ec3985b)) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x13866927e)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1be36c678cb)) (leaf 0xe21bc3382f)) (.fork (.fork (leaf 0x1021041c821) (leaf 0x11be3026e)) (leaf 0x10f1c5))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xe7dc838e)) (leaf 0x1ba2f45089d)) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1478de)) (leaf 0x1fe3bc758cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0xda1ac2684b)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x2b9))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x110619430)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xdcdb2362)) (leaf 0x15a2744888d)) (.fork (.fork (leaf 0xc214426849) (leaf 0x144e82286)) (leaf 0x1fe37c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xbf57723a)) (leaf 0xf21d439855)) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x13c848)) (leaf 0x19e31c4784f))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xf75e725a)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x14c868)) (leaf 0x110a1f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(inc h 23 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(inc h 8 5 (by decide))⟩,(up h 61 [63, 57, 45] (by decide))⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(inc h 38 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 55 [56, 51, 23] (by decide))⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(inc h 30 6 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(prev h 15 7 (by decide))⟩,(up h 78 [80, 94, 110] (by decide))⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 119 [117, 127, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 27 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(prev h 12 6 (by decide))⟩,(up h 70 [72, 78, 86] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 42 4 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 4 3 (by decide))⟩,(up h 58 [57, 60, 42] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 20 3 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 51 0 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x7a0d416825)) (.fork (leaf 0xe61ac31843) (leaf 0x1558fa))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x10ae0e264)) (leaf 0x1ea2d44a835))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xd5da4346)) (leaf 0x18622c41803)) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x13de74282)) (leaf 0x1fa3746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xb6565234)) (leaf 0x3c03886e0d81a028030)) (.fork (.fork (leaf 0xce15c24847) (leaf 0x13a844)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x12b826)) (leaf 0x17e27c4781f)) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x14a864)) (leaf 0x3e87b0f41e638869072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1be33c4f88f)) (leaf 0x1d61ec35863)) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x115623444)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xe2dbe37a)) (leaf 0x1aa2d44a893)) (.fork (.fork (leaf 0xb615c29843) (leaf 0x149e8c516)) (leaf 0x1da3ac6586b)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0xc6d8623e)) (leaf 0xfe1dc33837)) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x13365f27c)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0xfedf625e)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x16bed029c)) (leaf 0x610a212422843084))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 25 7 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(prev h 10 6 (by decide))⟩,(up h 65 [69, 97, 1] (by decide))⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 40 4 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 1 6 (by decide))⟩,(low h 56 [55, 54, 52, 40, 24, 120] (by decide))⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 79 [71, 95, 15] (by decide))⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(pinD h 49 0 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 53 [49, 61, 117] (by decide))⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(prev h 28 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(prev h 14 4 (by decide))⟩,(up h 74 [73, 90, 106] (by decide))⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 43 7 (by decide))⟩,(up h 117 [118, 101, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(inc h 6 4 (by decide))⟩,(up h 59 [63, 51, 27] (by decide))⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 37 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(inc h 22 4 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 53 5 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0xbe15c0f817)) (.fork (leaf 0x1be17c2b84f) (leaf 0x1538f6))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1328b4)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0xd259d338)) (leaf 0xf61ac2d83b)) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x13ae6e4da)) (leaf 0x3e86f0dc1b63484d05a)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0xb255d2b8)) (leaf 0xde19c2782f)) (.fork (.fork (leaf 0xaa13422843) (leaf 0x11fe38270)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x12a824)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x156ea6290)) (leaf 0x1ea3cc69873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0xde1ac33863)) (leaf 0x1d21a433829)) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x11361f26a)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xdfdb836e)) (leaf 0x10d18f)) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x144858)) (leaf 0x3d0760e81ca38852064)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0xc357f23c)) (leaf 0xf21dc39867)) (.fork (.fork (leaf 0xb61342580b) (leaf 0x13d8ca)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xfb5ef3dc)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x14d86a)) (leaf 0x85))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(prev h 9 6 (by decide))⟩,(up h 61 [53, 45, 29] (by decide))⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(prev h 39 5 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(prev h 0 5 (by decide))⟩,(up h 55 [51, 39, 23] (by decide))⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 31 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 47 5 (by decide))⟩,(up h 121 [122, 105, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,(up h 52 [51, 20, 116] (by decide))⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 28 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(prev h 13 5 (by decide))⟩,(bitC h 6 1 0 (by decide))⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(inc h 5 4 (by decide))⟩,(up h 59 [60, 57, 51] (by decide))⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(prev h 21 4 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(pinD h 52 0 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1722d41c835)) (.fork (leaf 0xde19c31847) (leaf 0x15787e))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x10de14266)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xd9dac248)) (leaf 0x19226444809)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x14167b4f4)) (leaf 0x10e1dd)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0xba56d236)) (leaf 0x1e61ec39853)) (.fork (.fork (leaf 0xb212423809) (leaf 0x126e4648a)) (leaf 0x1ba3346284d))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x12c8a8)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x14b866)) (leaf 0x1ea3946a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x17a2ec5a8b3)) (leaf 0xfa1b43582d)) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x118629450)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xe5dc4250)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x14d693524)) (leaf 0x3e8770ec1d6388650aa)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0xca58d240)) (leaf 0x1021e42c839)) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x13f8ce)) (leaf 0x1ba35462895))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1308b0)) (leaf 0x15a2ac5282d)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x150870)) (leaf 0x18620c21803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 26 6 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(inc h 11 7 (by decide))⟩,(up h 68 [76, 100, 4] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 41 4 (by decide))⟩,(bitC h 45 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 2 7 (by decide))⟩,(up h 57 [61, 41, 121] (by decide))⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 33 7 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 54 [53, 62, 22] (by decide))⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 29 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 15 3 (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 44 7 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(inc h 7 4 (by decide))⟩,(up h 60 [64, 44, 28] (by decide))⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0xba1540e815)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1528f4))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x105e04406)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x122894)) (leaf 0xfe1ec2d83b)) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x139e6c280)) (leaf 0x1b634c6585b)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ee3cc6b8d3)) (leaf 0xfe1bc3584f)) (.fork (.fork (leaf 0xc614c21803) (leaf 0x11de34270)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0xe9dcc252)) (leaf 0x1ba2744681d)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1546a128e)) (leaf 0x1ee3d4798d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0xea1cc2a853)) (.fork (leaf 0xf21a433849) (leaf 0x63e))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x111e1c268)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xdedb624c)) (leaf 0x19e27c4888f)) (.fork (.fork (leaf 0xe214426811) (leaf 0x145e84286)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0xc157b2f4)) (leaf 0xea1cc2a835)) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x12ce52278)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xf95eb25a)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1656c3298)) (leaf 0x2023fc7b8ef))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 24 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 61 [63, 45, 29] (by decide))⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 39 3 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 55 [53, 63, 39] (by decide))⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 31 3 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(inc h 16 4 (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 46 7 (by decide))⟩,(up h 121 [122, 123, 105] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(finish h)⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 27 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 13 3 (by decide))⟩,(up h 71 [72, 79, 103] (by decide))⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 42 6 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(prev h 4 7 (by decide))⟩,(up h 58 [57, 42, 26] (by decide))⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 35 5 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 20 7 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 51 6 (by decide))⟩,(up h 127 [128, 123, 119] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0xee19c1b827)) (.fork (leaf 0xd219c31847) (leaf 0x15687c))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x10ce12266)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xd7da8248)) (leaf 0x13224444809)) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x13f677282)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0xb8569236)) (leaf 0x1e61ec3b873)) (.fork (.fork (leaf 0xce15c27847) (leaf 0x125643484)) (leaf 0x1d636c6584b))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xf15db256)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x15e6b5294)) (leaf 0x1ea3cc728d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1be35c4f897)) (leaf 0x1e83706c0d61882502a)) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x11762726c)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xe45c124e)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0xe615c29813) (leaf 0x14c691520)) (leaf 0x3e8770eb1c43285506a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xc8589310)) (leaf 0x1ee1dc33837)) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x13466127c)) (leaf 0x1e636c698c3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xffdf825e)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x14f8ee)) (leaf 0x7f0fc1f03c0700c0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(inc h 26 4 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(inc h 11 3 (by decide))⟩,(up h 68 [72, 76, 4] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 40 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(inc h 2 3 (by decide))⟩,(up h 57 [59, 61, 121] (by decide))⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 33 4 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 18 5 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 49 6 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(low h 53 [54, 55, 49, 61, 37, 21] (by decide))⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 29 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 14 7 (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 44 5 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(prev h 6 7 (by decide))⟩,(up h 59 [51, 27, 123] (by decide))⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 37 6 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 22 6 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 54 1 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x7a0ec0e81b)) (.fork (leaf 0xd619c31843) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x109e0c264)) (leaf 0x17a2d4598a5))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0xd45a1246)) (leaf 0x1021fc3d83f)) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x13be704de)) (leaf 0x1c23746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0xb4561234)) (leaf 0x1de1bc2782f)) (.fork (.fork (leaf 0xae12423843) (leaf 0x121e3c272)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0xeddd4254)) (leaf 0x1be2844f897)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x159eac292)) (leaf 0x1e634c59873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x2023e440879)) (leaf 0x1d61ec3686b)) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x114621440)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xe0dba372)) (leaf 0x3485909a12c25049812)) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x148e8a512)) (leaf 0x1d239464869)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xc4d82302)) (leaf 0xfe1dc39857)) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x130e5a27a)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0xfcdf225c)) (leaf 0x34c3985b0ae15029c43026)) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1696cb29a)) (leaf 0x5d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 25 5 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(inc h 10 3 (by decide))⟩,(up h 63 [64, 61, 31] (by decide))⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(prev h 39 7 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(inc h 1 2 (by decide))⟩,(up h 55 [39, 23, 119] (by decide))⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 32 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(inc h 17 5 (by decide))⟩,(up h 79 [80, 75, 111] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 48 4 (by decide))⟩,(up h 121 [105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 53 [54, 61, 117] (by decide))⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(prev h 28 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(prev h 13 7 (by decide))⟩,(low h 73 [74, 75, 77, 89, 105, 9] (by decide))⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 43 5 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(prev h 5 7 (by decide))⟩,(up h 59 [57, 63, 43] (by decide))⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 36 6 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(inc h 21 7 (by decide))⟩,(low h 83 [84, 87, 91, 67, 115, 19] (by decide))⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 52 7 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0xbe15c27847)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x134838)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xdbdb035e)) (leaf 0x3285509a11c2304580a)) (.fork (.fork (leaf 0x1a214427849) (leaf 0x14267d4f8)) (leaf 0x1be36c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xbd5732e4)) (leaf 0x3c83b0740e618829032)) (.fork (.fork (leaf 0xd212422809) (leaf 0x128e4a276)) (leaf 0x19e32c4784f))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xf55e3258)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x161ebc296)) (leaf 0x1fe3dc798b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1da394668c5)) (leaf 0xfa1b42682d)) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1378be)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xe6dc638a)) (leaf 0x1ba2844e895)) (.fork (.fork (leaf 0xb215422815) (leaf 0x14fe9828c)) (leaf 0x1da3ac728ad)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x121812)) (leaf 0xfa1ec3585b)) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x13766727e)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x102dfe260)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x173ee02a0)) (leaf 0x19222424809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(prev h 12 4 (by decide))⟩,(low h 69 [70, 71, 77, 85, 101, 5] (by decide))⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 41 6 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(prev h 3 6 (by decide))⟩,(low h 57 [58, 59, 49, 41, 25, 121] (by decide))⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 34 4 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 19 6 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 50 6 (by decide))⟩,(up h 123 [121, 127, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 54 [62, 38, 22] (by decide))⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(prev h 15 5 (by decide))⟩,(up h 78 [80, 74, 110] (by decide))⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 45 5 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 61 [62, 53, 45] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 38 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(inc h 23 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0xde13c1780f)) (.fork (leaf 0xfe17c2d857) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x105603262)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xcf597242)) (leaf 0xfe1ec3585b)) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x140850)) (leaf 0x1be36c6985b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ba36c6a8d3)) (leaf 0xde1ac3384f)) (.fork (.fork (leaf 0xc611c21803) (leaf 0x138840)) (leaf 0x1ae31c61847))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1298a2)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x15369f28e)) (leaf 0x1101ef))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1a233c2884f)) (.fork (leaf 0xe21a433829) (leaf 0x2bd))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x11161b268)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x12681c)) (leaf 0x19a2b44e88d)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x145683286)) (leaf 0x2023846e8a1)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xc05792f0)) (leaf 0xfa1d439855)) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x12be50278)) (leaf 0x1de33c4784f))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xf85e925a)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x164ec2298)) (leaf 0x2023f47a8bd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 24 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(inc h 8 7 (by decide))⟩,(up h 61 [63, 53, 45] (by decide))⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 55 [53, 51, 39] (by decide))⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 46 5 (by decide))⟩,(bitC h 54 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 27 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 70 [78, 86, 102] (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 42 5 (by decide))⟩,(up h 112 [110, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(prev h 4 5 (by decide))⟩,(up h 58 [57, 62, 42] (by decide))⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 35 3 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 20 5 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 51 5 (by decide))⟩,(up h 126 [128, 122, 94] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x7e0dc17827)) (.fork (leaf 0xde1a433863) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1338b6)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x124818)) (leaf 0x18624c41803)) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x13e675282)) (leaf 0x1ba36c6a85d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x11b806)) (leaf 0x1e61ec3a873)) (.fork (.fork (leaf 0xce13c23843) (leaf 0x124e42274)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xf05d9256)) (leaf 0x1be2fc4f81f)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x15deb4294)) (leaf 0x1f23d4798e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ba3544e895)) (leaf 0x1d61ec3584b)) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1368bc)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xe35bf37c)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0xb615c29813) (leaf 0x14be9028a)) (leaf 0x1de3ac6586b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xc758730c)) (leaf 0xee19c2b837)) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x133e6027c)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xff5f725e)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x16ced229c)) (leaf 0x640a813024043084))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 65 [73, 97, 1] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 40 5 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 57 [58, 61, 121] (by decide))⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 33 3 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 18 3 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 49 5 (by decide))⟩,(up h 122 [121, 124, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 53 [61, 37, 117] (by decide))⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(prev h 14 5 (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 44 4 (by decide))⟩,(up h 117 [119, 101, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(prev h 6 5 (by decide))⟩,(up h 59 [51, 43, 27] (by decide))⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(inc h 37 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(inc h 22 5 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 53 7 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0xee15c1b817)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x10960b264)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x123816)) (leaf 0x3f03e87a0e81b02e03c)) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x13b66f4dc)) (leaf 0x3e86f0dc1b63486505a)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0xb355f2bc)) (leaf 0x1de1bc3382f)) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1398c2)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0xecdd2254)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x157ea8290)) (leaf 0x1ee3cc698b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0xf61cc35863)) (leaf 0xf61b435863)) (.fork (.fork (leaf 0x820f41681d) (leaf 0x113e2043e)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xe05b9370)) (leaf 0x14224447889)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x148689288)) (leaf 0x1e23a472869)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xc3d802fe)) (leaf 0xf21dc39837)) (.fork (.fork (leaf 0xb613c25843) (leaf 0x12fe5827a)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xfbdf03de)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x168eca29a)) (leaf 0x87))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 25 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 62 [61, 58, 54, 46, 30, 126] (by decide))⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(prev h 39 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(prev h 0 7 (by decide))⟩,(up h 55 [51, 23, 119] (by decide))⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(inc h 17 3 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 47 7 (by decide))⟩,(up h 121 [123, 105, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,(up h 53 [54, 49, 61] (by decide))⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 28 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(prev h 13 6 (by decide))⟩,(up h 72 [71, 68, 80] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 43 4 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(prev h 5 5 (by decide))⟩,(up h 59 [60, 57, 27] (by decide))⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 36 4 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(prev h 21 5 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 52 6 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x20230440841)) (.fork (leaf 0xce18c23827) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x10e615266)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xdb5af24a)) (leaf 0x15623445883)) (.fork (.fork (leaf 0xc214427849) (leaf 0x141e7c4f6)) (leaf 0x1c237c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xbc5712e0)) (leaf 0x3c83d0760e618829032)) (.fork (.fork (leaf 0xa212422809) (leaf 0x13b8c6)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xf45e1258)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x160eba296)) (leaf 0x1f23dc798b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x17e2ec5b8b3)) (leaf 0x1da1b43584d)) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x118e2a452)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xe65c5388)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1468dc)) (leaf 0x1fa3b4758e5)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0xcb58f240)) (leaf 0xfa1ec3985b)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x136e6627e)) (leaf 0x1ea3746a855))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1025fd260)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x172ede2a0)) (leaf 0x1322240c809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(inc h 26 7 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 12 3 (by decide))⟩,(up h 69 [70, 65, 85] (by decide))⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 41 5 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(prev h 3 4 (by decide))⟩,(low h 57 [59, 61, 49, 41, 25, 121] (by decide))⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(inc h 19 4 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 50 4 (by decide))⟩,(up h 123 [124, 121, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 54 [53, 38, 118] (by decide))⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 29 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(prev h 15 4 (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(inc h 7 6 (by decide))⟩,(up h 61 [62, 57, 45] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 38 4 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(inc h 23 4 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 55 5 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0xea1541a815)) (.fork (leaf 0xfe17c2b84f) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x106e06262)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0xd159b244)) (leaf 0xf61cc3583b)) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x13a66d4d8)) (leaf 0x3e86e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0xb155b2b4)) (leaf 0xde1ac2782f)) (.fork (.fork (leaf 0x9a12422843) (leaf 0x11ee36270)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0xeadce252)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1488e0)) (leaf 0x1ee3d479873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0xf61cc2d853)) (leaf 0x1d21e434867)) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x13583a)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xdf5b736c)) (leaf 0x13e23c4580f)) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x146685286)) (leaf 0x3d0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x11e88c)) (leaf 0xf21d42a835)) (.fork (.fork (leaf 0xd613425843) (leaf 0x12de54278)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xfadee25c)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x165ec4298)) (leaf 0x3fc7d0f61dc3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 24 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(inc h 9 4 (by decide))⟩,(up h 61 [57, 53, 29] (by decide))⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(prev h 39 4 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(prev h 0 3 (by decide))⟩,(up h 55 [53, 39, 23] (by decide))⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 31 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(inc h 16 6 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 121 [122, 123, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,(up h 52 [51, 60, 116] (by decide))⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(prev h 13 4 (by decide))⟩,(up h 71 [69, 79, 7] (by decide))⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 42 7 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 58 [60, 42, 26] (by decide))⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 35 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(inc h 21 3 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 51 7 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x7e0ec1782b)) (.fork (leaf 0xde1a433847) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x10d613266)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xd8daa248)) (leaf 0x19224444809)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x140e7a284)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0xb956b236)) (leaf 0xf61cc31853)) (.fork (.fork (leaf 0x9211c22809) (leaf 0x126645274)) (leaf 0x1da3346584d))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0xf25dd256)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x15eeb6294)) (leaf 0x1ea3cc72875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x17a2ec568ab)) (leaf 0xe21b43582d)) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x117e2826c)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x128820)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0xe616c29813) (leaf 0x14ce92522)) (leaf 0x3e8770ec1d63885506a)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x120890)) (leaf 0x1021e43b839)) (.fork (.fork (leaf 0x19a14426845) (leaf 0x134e6227c)) (leaf 0x1aa34c62855))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1005f93f0)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x16fed829e)) (leaf 0x12620c09803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(inc h 26 5 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(inc h 11 5 (by decide))⟩,(up h 68 [72, 100, 4] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 41 3 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 2 5 (by decide))⟩,(up h 57 [61, 49, 41] (by decide))⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 33 6 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(inc h 18 7 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 49 7 (by decide))⟩,(up h 122 [121, 114, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 54 [53, 56, 22] (by decide))⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 29 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 44 6 (by decide))⟩,(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 60 [59, 64, 28] (by decide))⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 37 7 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 22 7 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1422741081d)) (.fork (leaf 0xe619c31843) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x10a60d264)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xd55a3246)) (leaf 0x12622c41803)) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1418d2)) (leaf 0x1c23746d89d)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0xb5563234)) (leaf 0x1021c437851)) (.fork (.fork (leaf 0xae13c24847) (leaf 0x122e3e272)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xee5d53a8)) (leaf 0x1be2fc5089f)) (.fork (.fork (leaf 0xae14c23817) (leaf 0x15aeae292)) (leaf 0x3e87a0f31c434859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x2023fc4087f)) (leaf 0x1d61ec3786b)) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x114e22442)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xe25bd24e)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0xe615429843) (leaf 0x14968b514)) (leaf 0x1de3b4758cb)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x11f88e)) (leaf 0xee1cc33837)) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x13e8cc)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x12f8ae)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x14e86c)) (leaf 0x79072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 25 6 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(inc h 10 5 (by decide))⟩,(up h 65 [69, 73, 1] (by decide))⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 1 4 (by decide))⟩,(up h 56 [55, 64, 40] (by decide))⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 32 6 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 17 6 (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 48 6 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 53 [55, 61, 117] (by decide))⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 28 6 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 14 3 (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 43 6 (by decide))⟩,(up h 117 [118, 119, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 59 [57, 51, 27] (by decide))⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 53 0 (by decide))⟩,(filled h 56 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0xee19c2b847)) (.fork (leaf 0x398370680ce18823026) (leaf 0x2b5))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x10fe18268)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xdc5b1360)) (leaf 0x19a2744688b)) (.fork (.fork (leaf 0xe214427811) (leaf 0x142e7e4fa)) (leaf 0x1be36c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x11d80a)) (leaf 0x3c83d0760e81cc31032)) (.fork (.fork (leaf 0xd214424809) (leaf 0x129e4c276)) (leaf 0x1de33c6388f))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x12d82a)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1626bd296)) (leaf 0x2023e47b8e9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ba36c668cb)) (leaf 0xe21bc3582f)) (.fork (.fork (leaf 0x1021041f839) (leaf 0x11ae2e26e)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xe75c738c)) (leaf 0x1ba2844e88d)) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x150e9a28c)) (leaf 0x1da3945686d)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0xcd593242)) (leaf 0xfa1ec2d83b)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x137e6827e)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1035ff260)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x1518f2)) (leaf 0xba1340e80d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 27 3 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(prev h 12 5 (by decide))⟩,(up h 70 [69, 78, 102] (by decide))⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 41 7 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 57 [58, 59, 61, 49, 25, 121] (by decide))⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 34 6 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 50 7 (by decide))⟩,(up h 124 [123, 128, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 55 [56, 53, 23] (by decide))⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 30 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(prev h 15 6 (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 45 7 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(inc h 8 3 (by decide))⟩,(up h 61 [62, 45, 29] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 38 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(inc h 23 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 56 1 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e4200c21702310ff6380870302350fee221882908790fde27084c087e71bb438643ef8bee17e43f542e58dda0b921f5c7db0bc2185c32043dd8dd60f721f2cc1109da304a1eec6930e1d0f56376870e879f1f6c33386110c890f1e32b864087831bfc37e811a877b209c0dd43bb846619121cfc9f71411086e51d821b14790e7639f87188737218c2d942f58f6e0bd211ec23d0fb50e660df882903710e562498324872717442e6437f97e604a45fa43718e560dc21becb5307762d521bdc35309750de61a984bc86ef2cac59e4375971a049c5c7436d982a0db21b9c84b097d0dc634682e886df19143ed412b8256307a1b6c12b18390d9e2bc85ae867f179c3b7433d8af616ba19cc51106090cde24783248637132c25e4319899612f218ac48f037104ae60c812b18350c16395874106090c3e39582e88613144c395868d05d10c1e30c8617022d0c1634b871085d71ba417543038b0616ba17ac7bb0fd50bce30a8613022d0bb62c787d885d71b9c08b42e98e7e1c42173c7b50f721faa11dc23b0fb50b96375811685830c9c41e832284871f6c13a8242857f090c3ed42bd89761f7a15dc2cb058a045215cc147091206d2144c2d505110ade0a38438856b1ec43cf42b387720ed408c42b18b261f62157c4df096d0a6e1b6836f02290a2e2cb87d885130b3c08a428789be025c103428589c2026c103428386d60da408a4281841e20ac105427f86ba0d6408a427186c20d7c08a426f865a0ccc08c42659876312a0c1c1831541098e0c18a9e84c3060c54e425f83062a6a12cc183153104c609889bc84af04c44dd4251826226e2126c131136d08de09889b482a305444d7422f82a226b2115c151135508760a889a8840b05444d3415582aa2642101c155131d07f60aa898c83f705544c541f982aa26220c0c181126107ae0c0892e83cf060449641e5830224aa074c0e9122105660ac89008367056447f415b82b623ca0a7c15b11e1052e471814b029e23520d7c14b11a106ae38788830e25067637087390e19064e1b38114831b121c0c5c2ab063d06262e385c90fd5061e08f85630db2156a0c2cab5055a2ada0c1ca9500022a5a0aec2f700760bfa0abc9090116242a0aac9850242261a0a8c9a3029226920a6c993104a265209cc9bf02fa2702098c9b1024a26ca005c9350016054c0c0896b026224844988941001625b44aa89468263257448b88151231002e0c18185030224cc0a9892502ba24540ac890702ae04e40a6815102aa04c40058c49188e225a005c00b114904c609888b282ab055445e415182a2232a0a6c14d11b504e609c88ea82af055c47c4185926a25120c1c959128d052e0a588bf023a23020a5c14b1185060649381231251054e074815d122503a60c0818302a6053c0a588e511ce237c46988d5119e230c07488c08307056c47a418182b2240a0aec15d02b6055c47b415d82b224120adc8ed000623ba0acc8fb023e23f20abc13902a623a209cc14d027223620a6c151029a23220a8c15502a222ea0aac15502ae311c622889482af002c4514155826222c20a9c139029e235a09cc14d0272231a0a6c151029a22e20a8c15102a63114621889282a7002c4504151826222ba0a7c1390296231209cc14d027222da0a6c14d029e310c6208890829f002c44f414d826222b20a5c139116a052c0a68c3f187a22320a6c00b1135052e09888a8827304e40a58c41187e223a0a5c00b113904e645581318faa229a005c7d111310026004885f001504be004885d001504ae004885b001504a600488590015049e00488510015001e00488370015001600287fb000d049600287f9000d048e00287f7000d000e00287f5000d000600087f30005048600087f10005047e00087ef0005047600087ed0005046e3eb87d30fcd04663ea87d10fc9045e3e987d70fc504563e887d50fc104363e6800a82171f2c00541098f12002a083c689000d041633a8002820719cc00140f38bbe001a078c577000d03be2ac800281db155400340eb8a6e000a074c5350005039e00385330009039600385310009038e003852f00090386003852d0009037e003852b0009037600185290001036e00185250001036600185230001035e00185210001031e001851f000103162798008818713c400440c18942002205fc2c1000902f615f800481770af400240b98576001205bc2b9000902ce15a800481630acc00240af85620012056c2af000902ae145800081530a2400040a7850e0002052c2850001028e0ae80048143056c002408982b20012042c1570009020e0aa800480ff054c002407d82a2001203cc14f000901d60a6800480e7052c002407182520002037c127000101b6059800480d302bc0024067815a0012032c0ab0009018e054800480c3029c002405f814a001202ec0a30009016e050800480b301d4000404d80e20002024c06f0001010e0368000808301a4002403d80ca001201dc063000900de02f8004806b0174002402f80b60012016c059000900ae0168000805300ac0004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x60212bcc21030108be6118c2684073084613415982b227b20aec15913d5002e0ac800b13dd056e0ae89d482b318ac1018257045e056c0ac899e8c5705744ec462782ba275a0c0cc25030104ae60b812a8a53301c2944625980a14a22bbcc030aed1886600857686ff2f741bf461f97b60dfa146cbd9051914b65eb828c84c72f54131426196fe098212fcb7d04bd0dd65bd83750a5a2e1a1bac3751725184e59785f9964217de58585f395ea17c60c28ae0849b2ac4126453195660932115caaf04550876556821c8a5f2aa40fd4185800e14bc2988aa7030a2ae2298c531158d14be2978ad4830729d40c145e994ee060a0f2ca7303c9155e53881e4836729bc0d9425994d606ba003c5df04b2001c534855714f9001e0038a8a8bbf294c2edca3f0b2328a4299ca150a57281c28fc9f5046f2784102c139139d07e64ba81568273123409c8237040a265c4b981f8827304e44e1448d92be099649b894a829f233c0a741eb919a053a0c0c265030207ac6184181830230e2132c265091a07ac617448d830230da1bfc37f17e214ac5f3437f86fe2fea146c28d17de14ac5f2428d86fe2fe2131c26317da14ac5f1426386fe2fda130c2610a5a2e2a130c375172d097e12f852d1711097e1ba8b9484a309442968b8484a30dd45c8424d849a09440c28ac084a314c4567424d8a5e2b72115c22b049a061455f424d8a622b32115c52f15b5087610e822b030a2af2115c531159508762978ad883f707ec10e8185157508762988ac883f714bc56b4183830607ec2ab8a8483f7001c54941e584c607942ab8a8283cb001c54841b384c206cc2ab8a808367001c54741af84be06bc2ab8a7e835f001c546415d82ba09440ad899b0455057609c89c682af055c126821d03f626620abc1391389053e0f2851f02ae06cc0a781af0a65050600082ff02ba1234146409784e60eea03bc11f012e01da096c12102ee050409645538fba13742a94495892a1dba27ac00109e911de31f87da88db085409a847708d913c608e84f0872704841c9441582761052004c0090f9d147608f855a8a371f7c3d6879e8a0f0eac41f83ac897f032408f809906aa146a0c3c605030d122e24580090816141c28e423f875e204c1d4423d8fb21644433828a834b1f6c11e882f047d068e0d18823034912ee3ef84bf109e12ea2e9c6430fb502d609180b4896f12dc3ef443988721f7228bc0010ced04be09785168b9b163c3ec45cb8b221f622e4c6450fb5171e32087da8b8b000414645ab824204b220bc127082d169e08f80768063047401842c3800a0b0a251c43b0fb9110e22187dc888311043ee415f824a057a094c129094501ae001806a8b4b05243eb85da8b4704842e64597825e1f222cac7a10fbd164e3ce87de8b1b1e8c3ef458b8f3e1f7a25cc4b90fbd090612087da8b13047c2ad45878c861f6a222c63f0fb507f6004851c83cf111422587e882b707f43ec815b12f225bc2df897082b7079c4a3894d126a056a1e0cb5307822d521f5c7db0cae0faa0d5c72503550b7e16c82df022916163ee84e70fba051c0aa4581819e032c08a457b82ee05040da45798e1a21fc38945338a662382294c529181d15de2948c0c83cf079c4b3415782ae243228fc51f123515a604e8279040d12463ba877705e9120624884810fd10cd658383351611157608f835d0a35156651d86311479155e53d827314f115565238a49147628f45178835144d154e15584428aa3051c220454989ce025410345418ef613ca157c2af0fbd14ee27382068a73084c1064537891e059c23545358bc617ac08b42738cda09cc3ed44c38aea16a221ec5ed0bde045a1a0c43d0fb9055624984c282a7047429d41518db21b5408b414d876e0ecc3f44131960e0d0458440e98e22221c386400b829a14d4098815102b226840aa800b126a03a449e894712a1002e4a3815312aa25a400589828a6b04e44e5414d93ba276c29a814d139914d60ac899d045e095c101c13913910566101853503ce25a40ac815312ad14d64bf81e712ca25744be8971104225ba0f3c15912a624d40adc14b127105660a580e9127d052e0f385350a6e05640ad8533029514de0ab890e8a6b147c48e453391be015c46e4007950e001c544453195860014562452f95a21aac569452d9702104c5c1452b97be11f45f045299816127c60441eb985604bc61641819866002461a415381d2250c0c0851f02a62482074c1eb0a52055c07445298a3e247a09cc9bf02721f6c2f889c08a4f085c04381f08a4b122429082b30a4704f40e181bc8a43071c02581b88a3f245c04f89188a37020403b451986a20a4c1c745158fbe1e843d186eb05e501d60da80750371140608d8123023113d615282d9051913ce3b788850ed913c629e853a88932f0c2248bc489df1d4443e875289cb0d341a3811889b311f40ae44d789ce0d8c26ac07909a7025408c4363827e10520c9c36303251336036806703dd131625e87de89870aac21c44af82e211d40d144a182fa17a43ed449f8f5e13343ef40f18b5a03c424ec5b902351236057811888ff16543ec4477901e07ca238c16708df04d40e181a688db085409a81f488c31a7c352811688bf10942118114818b104c19440c3800a031406182c281e316b407885a8887f09bc17c4415842a083203cc2070416)) (q (ReplayFast.packedGroup 6 0x1d8c0ac41858ec61e3c0a781848bef053c3b1878f0bed17763b1814f0bb914063b1814f0a0114a60a7878f0ec614a20d7c14f0ec61e3c0d78b228a67053c3b185329053053c3b1851f14a908de3b1814f046d08163b1814f040907e63b1814f03f1052e3b1814f02950d363b1814f069a28c2315c00b0c5507ee3b1878f029e07ea34ac1eb0d290dfe0f5837e8c4b07ac312428d83d60a32296c1eb0a5919ce5cc86728ce32e64338425f8fae097a130c7d716e60982412cb99173920865cc8b9e828b05142d541798dda1c320bac17502f2045240fc7dd103b051c10642bf8fb6090440e82be8fef181c3ed826d0fee207412047d58436291a2f4c801082e1fa2298c6db0dba045a1a3cb07068e2c22113ca3b044e28f20f2c78f0fae2e640f58a270436176c52285df14be07942f4822b0a622bac3258aff06ee2c5432a8b290cda2ce43388b4b0cea2d7434a8b6d0256097c3ea8b9f06da2eac3108bbb179614b2166c2cd05a6045240dc7df0c221ef42c944bd8fbe138425e481992e216fc4b747b7965a0df43db48158fb618443ed83cf0cce21bc31f481384da0902406cbcd176a2ee2405cbc30eba2f12404c14f0ec6277c11b4801865e0cc43f447ff8e721c623fec26f05420ca23fdc7210e1d1fe6136814703791fde303826d057d1fd619a8b148fe70cd458847f1825618841b687d48efb1df43c447ef88a61f723f6c405069e0e923f3c4130e7e0c7a3f2c7790ee11f8e09981f48fc31eac33d874c80171d8c0e5800a8ec7264c09b899483d71d8c3ee414f83d601140a747d796ee0fe45ba47d5985206022b7c56f0b1105c60b8848708d505560aa87dc8ebb1d743ad811a82fb05ec0be876c87ff0ffc1f1439585560e523e8c09f0aea0ea23e7c4130e760eba3e6c49709121dc23e5c2a3076a08fa2a5c2ab080a0eba2a2c7d90b7215142a585cb90ca172a3a3c5bb0b7a1faa2a5c7470fb103c608d854b01e11f262db856b0b5d1f1e244846a8a3b15bc28e42ed8fb219742a382ec8f8b1f6c0bd827504751f0e0298493028e05e40da47c1854e17122e1c039006117062e185c10fd51efe21c84410546028408c4787964e2cec5a5878686770cec08c47b989be13023c5c7db04da1e2a004c7b90011075e4f881d713e51ede59a87b5968e2d620a5c94702951ec658887af95ce2bea3d0cbc30eba2f120e5c9f1039627ca1e1cb5307862d521a0c7dd068220f4220479f974e2ee23ceca131435173e29a85ce87fb2d4c1fe8b5480131e0c004479985ba0b5c08a4797809606da275c4eb0fb9173e2e785a28f0f198c357866d16da19c412f87868f2b168c08b479196962d723c7caa3052e2a923c5c17b04751e2629a876c8f0f19d45cf87610eff2eac3bacbbb17950f2e1e581188ec72fa424b8bea8ec31a54296812b0c42080c1b682568ea309dc3f4474b8abe16223a4c5b310d616b23a3c5450b7211fa2b6c5b70ada16ba3a0c4cb09711cf62b885888e5f1f6439785470e6f1f642b3865d0b9915a627381470ad11cd63c087750ee1082e104882704151b3e36781bc8e67137427485928e631f7c270831a8e53111443785c88a7f14fc0a9472784ba092c2e44723842a04ec37b45e5813e02742d4424584da09122f0c5e50bc2045a381c70302291c76139871b813e16a238bc1330e2b050c2d54703826605842d54701842e025410446ff8fb215942db82b0820f1d4c083874c8a2f19e428b46fd8c9e074e2f38646839b07340e982b28de71eb42c544a989521bca37dc27304da17220d1c1c7007e068a37cc80f07191bde1068817041d0ef61de81b88deb132c379c49f0b151b3e134827b0fd11b2e14985c4825307242418129085a06ea18dc31b0fbd1b26139826d08891b0e0e181c705651b060b1816908891afe210841f0229067e0cf882d03411af60e181c702311ae6068840907c50fee1fd87dc8d6f097412583ce8a83179c2a042e38fbe1eac2c542e185c20b8c08a46858d0a145a358c6a90e191abe1be8b5c8d5b2e945db425197362de4128469f96ae2d9a0fdc1fb16911a665988b488c272cc45a145f9961a2c8a2fbc00715ed17ce5718af68a5f2b8c57e425984b214ba2f8ca4114a9177e5208a5a8bbb0d3451545db942e28aa2c8ca17146108de11b8a08827304e44f4455b93a227a2299c13913c514ae4e889e28a5307ec3098b4483f707ec2fc8b3283f706bc2fb8b24835f06142f98b0e830b001c2f88af8800f06140d781fb000e2aaa0c2c18515c906be29481af0bbe29b2294c51f0bb6295a28fc5010b22290a280c34d0a6628b21a6c34d0a5628621a6c2370a3e282a11bc205046e27e2102c139040a279209cc1f90272274a1a3c34d0d921b2c1a38500891b1ba42af811f0c1615c42ad42658f861e1a0abc7c30bb9052e0a5896102ae12344bb41f9829607e4132896286ff0dfc294461f8c3e14a2312c37f0c491a5630f86248d132f045e84687977e2f4233bcbc1179d19d65df8bce8ce72e845d8467197422eba336cb7104c1198e5a88b628cc32d3c5b1465996a22d8232acb4f16c1194e5958b3e8c972c0c58c4649960a2c62322cb051635190e1268aee8a6314c4577418394c2060a320ca63030517a653185e88c6328e4525462f94722932315ca111445002e0058a02829718ac0a5893a8c5724dc4a741819846) (ReplayFast.packedGroup 6 0x17c40a7492b806620e2494c07d01461bda493c61304a107d62008119010e07d21d6c3ad102e0eba492c48f05b60c7a102c93512ba2064102420f8802083a0fcc93503f21f62474ca1d145e23a21bcc4e106f1248e0a8870e9243209457f491f89c20d4c26582bd10ae0c6a48ec1151237026c1d247558ef21d5248cc6030c0a045a110c26f044220020fcc81903f1245e40f840511e909160bd824490871f7435f82ab108524562f685a2922704dc3a646f98556139c37c40938772024c2834911880207ca487c09d109124360d98a4514b1242e044811890930e9442483a692131edc451490785661f2c1d58093023106ce46c81b2829f23640a7455791b2155a320c8d90c81060e46c8182830b23640c245f791b217da0d7c8d9035d1d1e3d38746920b1cac38c42e987f21a8417449038c5218b42d749018fb609b411d40cf819e014401848ff8fba0aac2a9807d0871131e263812e911b104c3e788f9111923f6026820691f7013402c83a491f30ebc03083a491ef1374274859491eb0f9c1a783e291e7092c12248f196021fd215ac7df0dae0ad2477c7df0dc2164a476c6510c8d1e7652385550ab21e72475c8590fde0462474c21b148913265d18ba680071fbc001433b899204ba098cb07161204c419d400390b2000a221c07d08850cde137833690bb1f740a3885c91cf086410987e891cb1aa443c48e3842a04fc40848e18c12182c08b48df8926015418f47fb8d2e1fea46ec8dd0fb9115624d84550edd237624982b690c30d5c2c946ff84da05ec15c45658fb2159443086fe91b71f143ef48d994ce0974532415982b2277c4f348d7963e0d5c58e48d5893e1eac1c544a5893e12942ca48d385660eb2468c41d028900b601a802d035102c605680b10719233e05f80b907190a7614e85c4856f1f7426f82b68e831f7c138874090f71d3c43d8752919b07240e287e8919715842c448bb82321004043806300d2229c05a41d38cce074a278c43d0cce191a06cc0d909e1153e2a7854d063d15963ec85650b6e11fa458c41b083a207a407c1f3101e07d23e2c6d70f1107563ed80d10f89073e0e781d5056521e6370873b0e1913c629a84f0906b0e34407838e90431344097478f8d4e1aa417947898f5619ca318c77b0f1118be318862f147628f45198835144d15e61ab834f0af11b3e354876c8ce71f7c2c588790b1919c61db83b30d861b3a313c6270ce509861308672843b098433841b3836608720aec15d13fd05660ac8a008ce72084339437590422eb2126c37516ae2daa115c22b0f1e0934578486f84562bb2412c22b15d50dd61ba882484bf2dbc12f481f81a622c23dfc7bf0fb90a062738095050201b41d4480d880a104c46344eb8f7a13ac40f46858dce1a123e9c6050ac6162238bc1610e2d15463ee84df0aa10b6616c88ba86bf107c1af42cf859e106c40647438dc61cf228bc6eb0a2d1ca65e18bc5089221ba38ac41d0e2900263a1800888771ca43ed40af8fba02bc05e843a8d030a5c3e986808ab709642ad48c9869e101415583ac918f1c9438948c5869e152a461c6a911831a9c08b48bf8836107408a48bd8c0e162a45dc41b0f8122e65b6825e916f014c01848b588f604ba123c24f048e1fa2459c7ab0b1922c606a8114881b10341f148af81a6169a456c0c9019a0452455c6270ce122a63928712914f016c02f81f0914b2d64451c82516d20dd2450c65710ed227e01080190802024410547578eae2f121f7c9f107de27ca034c06700da07c2031c06300d207c244ec7d90562218423f489b8cce191a306c60f0c1a045a442c09f11092266350873f0e1921de2c388770b8d211e350870c8d3f2c1c4238b0884a31a7c12848978d4e10f244ac73f0e4a1c620d3c1a91006069a449c87f022e1a9c38648918fb224d440c894703f1223e2eb877b0e99223605d8118910f07b403281f285c3034c170477f8a5a20843bf4401842a1002442c2170169220e1ad888189961302220c4390166110225dc7df09be12ea43fc6df0dc6045a1afc35f10fb0a4c16287c090e31b8439d857890770c9441d83228ff71b5c3fd486f889e1fa2436c6d70e4a1c3a41cc2fb10720be2435c3f90e2521a64108baa90cf0aac11f4865852a046242fc839071521763ee84890871216e24e85b090b311443ee471582ee1c52428c6110f7a1e92096c4b1026604b2427c3ab10760ea2093c1270fd50c56027848f0646010418a484d8ca2159c2e640038eba000c08c484b8e9e21b43aa484580060efc08c443f859210fa421c143087120461068811041120160dd880503791a4e395870e8a2f1a4c28b46b18e1a1ac43538306907f09e40da483d810e0e2a37cc411013a0e9228cc35105261be428c449d8b6e127241bc5ad10d216c2419c68d105f1cac388408383da020c0f8482b852a0bfa406c35105521b2a3ebc0bf02311e1e350878682df00e40b781a0870b0e1442483868f0f1cfc3864761827a070c0dd41eb83d62ef4344880d0ec11d8e0f587d717322c5c5948b110f0d19b60f587608c3f07ac30f46278fae19b2128cb990fae0942131c1eb04c50dd63eb837484b31d8c313414f8f1e0962003c7630f1e053c0038afc843b1e3c10e451f8ec6053c28f8a5a84571e3c11546438f1e190a0aec76302b9056e3b1815a8273053c3b1813882b3))) (q (q (ReplayFast.packedGroup 6 0x24b42ac8348854b0b5c15242cb859625e20c0caf3066a25ca095c12b030125ee32886468367177c4bd81b284bf2d6412f498b8fb609b44c5415382a6097a431c86f15fd16065ad825e82db05b42d5440d8b02103225cc16d10c50fde265835307ed095e24f87ab0971080e10182569303207c479491b89c2246a18cc3530631215642a84b892e32c543ff48138fb6058c40941eb95fe2c540d0865503d50b4e5a6869905a523b62fd88ec83d72bec3ff8961169607aa48fcba30d5900c601881149087284c50d859112e11a465a68b5c8693284c280821b12590d0e39d87128443239c1a48342843f088410f8800850f09e4143416b82d604ca329cbc300062f12320c7bd0f49003e009800f1085074e32b81d28a7f1a4429f422b8c8208aa0c1c1830455190e3208642845f060c321412b825608ba101c12b040506860d08652922f068459d47ff83422ce20aec15d0ffd05660ac87fe8aaf297c2ab45f593fa17d2446c2c7122d217639d888c8c7f18fc3ed437b86f61f7a1f6c3ed0fb508f611e87d88f8b1b5c124466d90ba1f72022c47d00890de648f87de81b30de43ef40c7818e03621d8c3b909ce0d3c202809505560ec22f8c7c50fbd17164c087da8ac71b642b1433b88f60cea22ac47d08a9053e2f8814e85a72d745ac866c85330a642e240cf85a6033a03bc08100ed23ce0b188f282c305940b08114905320a40a740cf82ca033a3e9c8ab16ba1f4a4cbc401041926562fd86469327081c02f820c932304dc0d3498f8c32230a4bfca450bbd147e4bf88e886870d0c20041b38a3e06ca426c84d0fb1263639d871293171f6c12582be931311b426588ba908f138442247398e72211a4c3c7db049609024c2c39f0b2117c62ee821b0be1260e34b873b0e31235e39288d68f6b1ed412f48af962622ba4c0c66707d925fe4bd8a4492fb277c0e581848f630aac3d8493184de0bfa1b5c41106d5044e328893082230444089497b8ab2289a4bcc03905f525de350876a8c7f199c31f497586ea2eea468cadf15e60cd4468495f939a277c0e5895e92e72bec4b04971843629124b7c4a703d91c8639086970e1d25b61a7814d0a0d25ae134853883d72d7459a88b9168e098445281ea92d329742ab4967978623ac5e243ed8bf619442e4433b89ee0fb419d4965887a1834333844489771afc25d413f91c604fa4b1c9fb0be9247623e876e8327064c48e4959865a20aa3c4c7890fbd0ff61fe88a486d70dac4ac4133826605121bdc4cb06f5246e1b5891a8bff025410845638ac617fa4b0cb11115d0d0e1a188e692bf14ac1cf45ff8bfe15ba4adc32d0585256604c83a492af18442224823960e1d8a0f8c1ef104607c24aac1331269254e1cf8a1c92a3257440c834c929f0e7c2ed456b869e134e15984d281cf15ac073457784c60db62bb836c929b2ba457d494b8bb624b24a4cb11115e2cd23e4c7c9115d251633f8754926b092c0b181a689a70ebc1d5829f09a5236652c81b28faf0ebc47c87d6900700fc19982fa8fa722e433a886917762f2c29687f08227044c3f442a5854a17123d8c8f904dd0cee12d833a8eeb1ec445742ff85fe200c17e466d843a097c33a88690eea19b2091cbc302462f120a9cb37168e0df45ac4117822e15340a944f589ea04522fcc5710fa517de2fb83350bf123462f985f88bfb17f42ff811691971d142ba85ae908b1c8c26a4543918621b211ec5430b7208f20e9c61103a5183e30788448f632bcc56f83350f6121162b988ca8fe70a343f843bf96a60efc5aa47c995e62ba457d87f2835f1b340d740f18f9203c2071c0e301e10ff65a98b55078621141fe451d8ac2147233ec67d0939218e09988d08b6713b426f858c81cf039c072849d0b66218c3e448d791861cec38c45ab826616aa124c6a1112900ce12487da806300cc01848c78bee17e2124c24904ce090229fc54d0a7d13d614184f48c4318841b644c98d9a1cec46343e584ba092c2e341eb87ca0dd426481ea83cb235c1f281e48ec7235c1f287629013281449a88088cdb0f9433645f991ae17e2003ca05126a2364003451f926a281428f465391ae194a1bbc8d706ed04e649a81388bef24d450285f68bbb24d450285dc8a0324d450285008a53235c502893511b214a2299c9350a6520a649a8a05105108de49a8a05046d052e49a814a873f28141cf434d940a24d41a6462b940a18aa005ca050016284451241fb91ae281449a88d903f504ae1f2812a86db0f941b648af91ae2c9a3ffca05141d17d65028a0c8343235c594407b811e01ec4574045808a17d40d041af8d4206ba1cdc7690c8d011e1cd85ae8063011c01840cf8072033a0d7c7250ffd061650288d7126a06142fc8555035d1fc61f286250fe11c7609a81a7011207ca091c8eb02461d7209fc13f042a0d8c38e820892871dec2f3876c928323ac251493f8fbe1b5c171485d89ce217224bc49709121daa49ec73f0d421c4249dca05126a14cc0e5839e8bbf177c0d948bd8fbe1eb445e49398ef61dba49bc7790ed91bf60518118807b199c2fd86fc805f00bc01e8398881f103c0fe4933828e1bda2aac69f15e5073e51a8554839b07340e7814c926314442e347d5944e28cc3ea457f8b5a15fc0a9492f807e0ccc41c443f807e10fa351c86917751a7634e86a3022d07d623681f4925b) (ReplayFast.packedGroup 6 0x1ccc0aa42a5864e201c194425787b60f641e882a50d420f641f0870b07b6035406987d90ac2095c3ee42a5854a022c38586ab014a029c1c3838d093e1a843ee849306be0ca42c68673066602ec274826d028e265a152c2930549095e35582a709260ca418f803704ae1afc3ef85f1116613a413683630f620cb44dc42578d561f0414b877b04ae0e4232fc65f0b2d278e27687dd028e23f201dc03b035127865e38bfd0fe5274e04081ec82bf08540e1815e879715f42d643c396aa0f0c1e549d18c0e1eb42ca4957852a20ac05d8834907b05ec28988b10f8d176614983868b9f013c0dc452184ea148227dc9570fb504be27d812e853b17642e7429185220a721e6c4cf079a20f24e2c29305b126de0bd848f04da26da3e9c0bf17462d4c3e948e791ce07ca48cc7db0ca224642e349b7877a06f402789b6934b06f401a81b490e71cfc074482d8b0e21cc22241b7905a06da4b7c08707720e2a495c49300aa0eac46f49138fbe2306370881a8f7f1eac4eb479b86ae1b5c41a47238bae1eb43a945a3822a05d402981c08a8b10140c6451f84de087c23bc08703e111be37187388887127c2658594887f104c0628807064d10ee20984090e210f9622184388107132c04143898c2a15ba1a5c7d90e5615121a2c2b9037a00d43df428f851e0a7218ac51f108508861a688d8829b0a54180412d851224ac08a406d842a085c110834506960462007c48f001d016e08a808110bd0046043806d03e1003e28787db0a1a003c23a846f094e12ac42b814d001e143c3ed80110c32185c461401188ea1aac287892f08de00440b3876908ee0f94139812d13120cb414a83150596045408f808112de064402d81bc862b0084011869713a505361c4879b0e1e0fe4164814d062a10044e8808711fe04621c4c4750592059c0a6894b07121adc4c443898802211c1058273012a10ec08c431588ea006400d843e86270fe4159885f071e021c432414d865a0a7c0a6873f0189053638883f91055016e35481370292168c4604015829a1f42007c6970a1a003c34987d8801f1f64287850d0f361b8436b800f052e1cac388805b0d860c4c00a405b895612cc04b848f0826059c00884a70712016c040812d0d7a045402983bc86271bb43ed86eb0879025e1da829f0f9d003e3bc850f0a1a1e6c0b387db0dc21e4c25984ab12261f641b8872b0e22104c007825d0d6e025c39183130629003e253846f10ae07b4040812d05be003a18ac31509a5201635e8119027a20122bdc14704f2084227ac7870bda17bc17241ab8dae06aa032c06500d90c4e420848f02ce005c26982b30626213c2bd809b05bd005e0e1801688df143c3ed86070a1a215c3ec899908de1bac376843c88df1f6c303899905921da4007870c802f04ec0de4015891e059c23b8273037a210409d82b280230a4c00b8011002a215c27a443b88761c9c237484182ce123c4a5425584aa07ca2e8c9c50fbd0eae4208320872317444614067810e01a41c8405b80ce016c1d549239186248a49cc115057605d445b426782c6099a42fc85f071101b6036885f127120be12c89df13ce26923ceca1b0faa28d43ce45678d2e20ba158c7d90ace1c94158493980da01941c44351894224e211fc351055208fa08bc461022d277620289db855623e21a6c1f904b2279c4b18a1d069a147c1cf49d98fba0aa420d866c8fe314b43f849d78fbe1b5c2c549d58ef61db23a8c4010ea106ce28081b29053289c41442d38fbe0b942c541d78ffe1964169400d801a09c404085a6817327c44f981d70171274e137883893a3181c0f849cf86ae0d3c38749838e561b844c149cb8dda10f24e4c5350ee5252e0e3804f0779247e5098a270436252a1cfc1f904b2279c4b1852b073e210c50985010436177a146c28d123e2f22195c2c90655238e4718118938b137c15e49bd8fbe1eac2c5499d8e4626d44ce453b828e14ea4cac6570b8d19ee333899486571f644de87df0f560cac43686d70b16185c30c88c28bc31f7c275858c865710144de87df0f5616144e2858d0ce613b42c586190fb2123c3ee82ab083a106c0a384a30e020cac4d585e10cf6212c22887ef02fd0cae3808723040e09bc04d832b138f014c08a49c5937a1b5c3ef49c380a60caa4e0c3070b1526fe04d881c936b0cb44da49bd8b0a10643ee49bb86ee195210fc32d0666087a4dcc40109d526de09d81188ea302341054267919a06f2111c2670ea1087e111821e936b0a7c19449b38cf6223a4d8c6570b8d26be32b86468d3b1a7444a41d182f607424d6c177022a014c15c41d18a2611aa05cc1d1023102b605c80ac935709cc13685d29353013c1924323809e0c8a4d3c77b0e9902b605684a2916722cc3ef448b89c609ec24545d38cae174a0bfc11904de013c195417782fe05da112c07d01422012111c225044604624d2c1cb12c523fe3ee84dd11fd1d5e3ab8bc29347230c38c49a1816e1002007c73f0826123c3ee800f0319136e26d840e90bb015c02a85a8903b137c0a382068c9f137c40e42838c9e24642e3400f8fba014c027873f09ba0aac00788ff018a0a0c42e453788ea14da2e8c5d10e99130e33384c2933f1f7426e800e933b13544cdc04f066620ea0bbc1770229266632885c692f329142ab4977887a25da4b9cb150341156634787e485af)) (q (ReplayFast.packedGroup 6 0x23541c385d9016e01ca032c069010e019405a42718e761f644c185670d2e1f7c06a80d3103e241422f80010dc610f441840d983be1782039c6bd0b45019e24d876a80b3016406a80d30d7e1f7202cc05907f201fc265823901b1016626581370472019c08f80590092217c03985ed00b208e413880590fb208e411882f90dc2191a17cc397009a016439d84c50d6224540a488fd04ae15d4181876484e301fc1cb84c480e71cec44988e50c8d019e020806f0fb208d4118822d015201cc08e8029004e0d4c19e84cb00ce0a541a882f880cf019c32d82fc80e701bc0548041099608d4118822d04e20454052806700e624c2323c6410fb90d0e23e877b034501e639d80190042229c0348063010e221403c86670c1a0c0c32342f985f211543bb42f98cb60be219ec73b0c7618f42f6889310fe15c43a1833d06851dde35e81b88cb701cc13745978eee196c39687a90b2d079659681e4908f2bcc098864a8bf7015c24d81b4808301043018605108e17ec30387df04621cec44980d50ffa1f72423c231008217ec30387df023a1ff43ee480795ce201a421c71111121c3a020c0410fb120c634b87790ed9010638580410fba08c42ce87c30ff9010641885ed0bde1cec02088928bbb177410d85de90631f7406980d50d7e1c2a416c29505fd1c2e38587de900f060459a47fd8d7e013440e47c9919a069a3e3c32d066622ea1cfc1cb073d15ae202856a87230b1c1c844a589da129237bc38d0ded1f062f389ae815302a401581148e7b0acc42f46938e5614fc44487108cf70b94349453f8d2e1a4a160c5ef0a7d0286374873c80ff1b844c6407380fe01cc3c6407d814201f43c640eb838e173a020c55f0e8500ee3ec87250ca2213433d856301d617b4491402d805a0b04020803a8f631a8443947a793be1f644a3881912751e8e23a82c9125d0f1e3ed85e7078d1d5634b8936868b1f740a3848913b202540bb8344898723ac3aa42d58e8a130a0b9c17305aa170a3c6c1bd100e06fa3c2c8990e422bcc56f89208ecf15d439d86670b5d1d96308889a8ebf0e3409e81188e971c2c3ef474785d62142399c4dd06a61f2a398c3530b151b6e3ef86db13791b463ef86d113791c2e3d6856e83a30b440e8470988220aac46f41078bae1dec08346d38c7a15ba104c09f0aea082233ec7fd023119ce1f3886a8cbf228c1be8b588c831f7c42a84c48c5b127c3d246298c0e194437d460f89ce064a0e0c27900aa07022a2c1670f8d0b6e16d854485cf0aac17344f1803e00641ab82b3109d05760ae89f102b2056c4e6883113e506ce0d9839e869b1b3446b429d8c2213c208bc43d022d036e06d829c846f08dc1a64221846e08822fcc9b10fb5175637086408ba71ef44f145bd8ba61f6a2dcc9990fb514de164853686330c643ef459d8cce23b22ccc475123912de24d878486e71f7c1b984b68adf1f7c2ca888b0b1513be41687da89d31e8c3ef43898dda0e22266c8770fb512f6369860e87df1b4c2fc43c387862d4a1a8c069067f021c42f40b98046007c05c42e789ce0e9a141c1630ff1095e1398667040d093e14a83b510690906376874a83af0acc1d64037865200dc18f410d8fb6179c14140ef8d4e1aa412781d707c203bc3ee88b10ef60d4419f810c83af1f6c2f38307132a1f62086c26d04960902077c0d301aa03bc35f87dc81df1aac1ec83e10e161c1438480ef0d2e1a84127889101aa034c3ec8947113a03444ae875f0ece2f4c12b8b2d0b7216dc4058ba304b2206409c8159001616f419a8af315be2ff43ee8bb505ce043425e87ad0f521e9c50983ef143e258c4ef862f0f3a24ec32188430c96155c1bb882515fe2c540eb870b0e0a093c077889d0fba1aac1ec87090d2e1a841f082e70b32167425e849f0f5a09cc3b2849b07a21e34274858903fa230c0908393103e18a4052813f04960bfc45a851e83af164c31c878f14a2247c46c88d10f922cdc1be81d6878304941e044bd84e6126c339858d09d22672193c7a90e8d0b9e35583d907c21c2c382870901de1a84127889101aa034c3ec8947113a03444ae875f04ae2cb45d182e7176a16e42db880b04b2056400587ad1426287c3178bfd0ece2f4c40c86a10d2e0cd45798adf0d4e1aa44ef882f12761e7442186430aae192c412837715fe2c54193876509361a84355878d09d212f42b788c307260aac316885d063d12f6364814706c608341038217013e09bc42e82c0864f164c3c7830714a2236448f88d10f922cdc1be81d685cf126c339858d09da09b44ce425789361eac32f87dd0d7e19cc2c6825705ce0424277884b0baa19f2173c4ed0b7616f417382ab0fda0c7c02b85e484af09cc276849b1339093e1ed83e10e6103be07787db0d521a9c2f384bd01de1f6c2f3824f0936123c3bd876e849f095c07786a90d4e1f6c2f3824f0d420f6c1f083d90d560c9a25ec7df060e26543ec439184de0a92193c4bd136a266c42383070d91095e07786a90d4e1f6c385849f099608a2127c7db10ee195c3ec422993821f7a077c257103e0c9c09080d302ea1f6407781210fb2157c46140ef81de158446140ef80e201bc090808b07b61c2c1e888c301de1bd41c5838703da07bc26680b7049e08a41c68807093207340df438d837a2694485432784ae207c090870b0fba050c46180ef0fba) (q (ReplayFast.packedGroup 6 0x22b407e83f30e221c341ab86eb053a0c0c2c1809f0b5a068c02b82b3036a139c21b83a8833b2f4c0a286ab0d421a9c24980eb0a460acc0b58709014905ae328829d0abe0e22052c1f904b205644178a2112be28740e789cd13be072c4a883150aae20944ae8af3001618bc32183350c961f741558819176a2d040928ae7014a07ac5e1896717fa10a404a84b50751051607b861107e61c44386871f06ae1bac21e829d092e1db4326852309220d0c221831281fb07e412c8159105e28844af8a1d039e27344ef81cb12a20c542ab882512ba10645fe845908ca214c005862f0c860df4596881916821a841cd8af313361944155833515fe0acc092864b162a03f457383770ffe060432a8b4b0f6e22ac5ae88a311722e9c4348bbd17721a245e687f3178e2f0c5e28967085210b42278095081e0e9c2018266826f04cc3ec86670c221f02099c23901c71f743ef84dd0631038607080e2824b277c4e6839e8223025427840fd87ea208207dc0f501f6212207bc6d7115103be07487250d52054438940d98dae0362072c5ad0b62027c12b40d98e4a1c4a061c4dd110102de3ef84dd06e502d642e8058814f02fc0bf409189da13842ca40678276070c3c64049869e0f9c1274005800a1f62022c147134a193c40e805f0ebd009e0a380570bf60ae43b54005804e1cec03387dd028e011411a823109ce124c103820d00b2027c02f838d00ae001442d402780ce1f740a38027047208d411880d10092124c02a81c109ce081c408809101ee0224137832105421af2052caf310de2bfc32287f506ee1ffc5a58663115619d45ae88b910d22eec5e5852d06fe080c1b68263178e2ee45d388a316b2201c5a340678472009c03383f71181019e11c80270fbe13841b94059892606d2022c0450fb101263508739033a1b94157404580921f740138239046a08c4022816b0926051c0da80550e7618cc3e18493028e1d040da86e10e26015c2c18748808b01243ee8027047208d41188059026e051403380450fba01240338027054e124c0a38438808b22b402287c306e6051c08a876511f9019e27684df0fbe019c477407389a222d202cc7dd028e1f740138239014e08c411a80270fba01240998073024a08b402c849f0f5a1f1c05a82c509ce0a9c1af829311820bfc106853908720fd41f880a4816b139c0138231115a01143b287c311fa1c0a02cc6e1004e08c42d9885111fa0834103805f00b21cec3584059824a09bc15d80e501c215bc1a0875d0ea61d3c23e829710060b2c08c80590229029e3ef84df06e5029610c848080cf1b8439d86b080b30da414c404981aa1f74013816b103e09fc43e40458bde0cf2016c887071a07ca013c2350462009c3ef802d01a2230437087390fba051c24981c109ce051c44f820701ee24ac15086bc808309bc24983230cf900b601387df008208d411686e10e7601141ef83d9005a011401387df11821cec370823504621c14024849f0dea1b4c2c6863909da1f7445881470ed6081c2fd871a80931f643928059008208b40f982150f8e009c3ef8041045a1f64392805903e60854293804507a20f7c4c18049008a1c144a188b10fb901260348048805b1c6407786a10d4e1aa403c8307045224fc24f87dd00b2221c01684930cf9012643282fe808b1f6401387df13061cec3708041046208b447284c900fe21e4358805907f21aac37a89d3110e07cc0f687dd042a022c24981470f8e0284449812105fe029414a86bd0b45009e3ec806704e217bc19e81dd00ce1f641388485093202d405b80d900e609bc31a845d093603f402084cb0092009c11c8235045a029c1fc88b505fe1aac0548311061a1dc4037895503e607b402286bd0186022c14588cd02220be2053c1dd00ce1f6413885ef0bda21fc39c8485093202d405b80d900e609bc07e8041099608b442187130d5610fc17f80a707ea0fc4456806f11cd0be61e2841684e31f64033807303ba115422e849b0ed61aac05a80b701b209bc11a8041004e068c08c882b07e20fd42428499099608b402c88e683bb132c05b804901b2009c05a87d900ce08b43ee86bf0832047401580cd00520cf402c806902de046423e84f3025b09bc150832481fb02dc06c8027052a1af402c8934816f1f6403384c8804f019c3ec84c9099602dc35086ab0bce1dec05a82350462009c3b7849b01b209bc02487dd0d7e00a4192843703690126020822d009201640f640d98082132c1168059110d009e02084cb00ce1aac05a87d900e608b422c8059110e07b413780491072009c22f40b78bce1dec05a87d900ce01cc020822d10861db41fc872508ca1164211842509960d4c02c8957110e07b408c826f009204b205ac0410fb2019c1168023003613242658059122101e6011801f026a1af449a40738d2e1a4a034c1c71269019e06980d50d7e1f7202cc06f04e2016406880cd019203f445680a700ce1afc3ee40678fbe1b8439c892b0fb9016611880590fbe1b84033849f01b1019e39d80590fbe1b8433988c10fb20104118822d00d21cec02c87df0dc219cc03787d904620f7c1ed83d9103e000405385d903ba13ac47786390c7a185c30c83071186268c2bf80570a9e1534492806680d301fc47288790d620cf435385930ade1f7427684eb0ba6124c0a381dd00f2081c3ef806f0742) (ReplayFast.packedGroup 6 0x206a15ec32b0fb50ae612584ae856f045401c893884ff1f6c2f3827e855f185428e427d84fa25b2156c08f07510a961e483c5119904be268825b07d204ba14ec7db0c1a18fa14cc2d10a1a11aa145c4190a1e030a140c1670046007c00d8489100909fe45087da84e31ef4179859284cf172c23f42638566046414f83ae81870d4c061425787f20f9c49e4253836e06d2121caf3066a192a0c5c405031508d60b1824283ab1f6c28981d484631e744b4422d82c6019a0f5c4051339079626288570579077639f817883af1cac1ea418d85660cfc08c414580ce13840a2416b8932136a0a2c35309a504de27684ad09d1009e013858482670f041e140b38fba154415b80b3008904c612984f908f6131a082c4210e2d040e2b18725124503f632286490aaa2bfa07cc1f90a5503d60a3805881c713dc28187e881c3051c41f40d393ce258a05ec021004602f2066c3af0752104c2f240c98d1a0e7205dc7db0cce1722055c7dd0926267a054c8c302420d7c08a40a58a9210dc14040719466291a037c0370fad00b642187130dc6230a015c697108500a615584dd11f600a2013c0050fba009c209802b005a10cc21880f9109100ae3ee8493005500b606680c90d7e1f7c002822d046208d401385690c22104c2918521014a0d5c05588bd095222b40378071005a06d415180e0814b0acc483850701ea038a015c0270e7e00aa044c78105e900ae00287dd128e07e412c815900161f644ae882f144218bc5da802708262d045d1823504622bcc15580a516ca022401380a5000a08e411a8231045a25744a387d90fba1e9c27387dd0556104c47d80a908261f7415588fb168200ac20987dd05562d0425a80d3109100ae1d283af11f2034c05d802b0d7d022651387d509ce23ec07e8bd300521f7c5fe87a70ff214ec4998147143a02541c68089134a128c5178131077e02bc4b387d706520d5c355853f117a21b456f8a1303c902a63ef802988421afc0548029063d03f620e88bf05be00a40c640d38be20df45968bfd0c2207e412c8159103225744178a21143a073c4ef8b650fba0aac579800b0c5e104c0e989cd0a4603ac0e582b312a21f3c18a83570aae14fc45e84a904562b7c09288a700820cd44128ae7108e0b245e981ea814b1f7400282ab004e104c11a823101a60d3c05284e70fb902961d788f9014a02ec25180710f3102ee15582a5092602ec01b852302310396290880481c710c421a81b481c303ec02580f509da10c4430852311a5037e20183b3075902fe1a781d6817b10141c840b781be038205acadf11462b9c0c087b6809b132c03c83430625009e11c87dd004e02dc00287dd0fb202d407b8b65004e12244a38bb5017e0ab45d18239046a08c4116852301d60acc29b841d083622b402686110cce074c2b38adf01fa0fcc388870d020a0d5c14e8303062612943e840b78fbe106405b404d8a7601340f640b5804e1f744588239016a009c3ee88b1046a0b840a185aa816b11d42a240a5880a124c03e80eb0fad009e2c2823901c6277c0ae800b000a1f744a381f9105e288431787d9017e0ab45a08235046202f456f8027017a2b7c00289470fb202fc5d18239046a08c405280050fba08d411886670169029606c837d165a2d945e987dd03a6051408181c10d4205ac24980eb00f20acc0524027944e15a43ea89330a76051c04a895d0c8601343d388e90aae209409980d50d7e04dc35087dd028e025409b87d903ba1f740a381370e6a139c3ec863b0c7219ac013876b01ca126c193838d0b161b5c02441dd8bca015c1cc86bd0f8a0122099c0950fba051c2738bd3176a2d9406c8b2d06fa04cc579849301d60cd43e18aff0ebe128c4b3864b0d7e2c5412b4137858e098a099c6a10f0e0d5c0ee40bd800a1f743ec80bf055a08d4118856701a202f433380b4817b1f7424989330a76139c0a38095013e128c1c68271017a1aac3478405054902fe05f8579000a1f744a381f9105e09640ac8a21026e1f54513856912ba1e9c47485570b0a04cc11882350a7601340f680bf096a0d5c45e821b1426176c2ef8bfd17a6002c317822b16822e8c11c8adf07b62d9444c8af304cd067633f84c2817f08c411a87dd026e001429d8095028e139c49980bf046208d42c287dd026e001429d804d03da2f4c4a381f904b20564005882f144218bc3ea8a270ad225743d388e90aae08ac04a814709ce24cc09987d9176a2d045b280f7165a0df40ee819d0d422b7c57988250556124c07583350f862bfc32584a3071a259c58a87fd04ad09c63f289370bf618ec2d442678fba14ec04a814709ce24cc5da882515ce2c04478864503422bec133842717861d8c5838b0906c61392133cbb5071a26940578967104502fe3ee82ab0926152c25180bf0719098e2028493136a0e3212bc3770ffe2ff4114c65516961f4a0f6c8bf00520ae20eec09507e61c34375843d0e220fe407b8147092e093c1c64137800a1f742c282350462199c05a813683831aac3508708816b124c0758523056623144648435013e02d20cec72b0a2e1a5c3aa89cb0e3104de3ec81370ace2b7a09bc137000a04cc3ee87d901ee0df45968b65128e16145d18239046a08c40ce8133000a1f743ec813701ee2d943338611128e2ed42c28ba3047208d4118822d10a6107420d84590a46))))) (q (q (q (ReplayFast.packedGroup 6 0x5a01ac03b002e143c11987df0c0e1eb404887dd0cda0d1424481470546084401a840081971d5c20b818909c502260448772807b139c16d82ab080a014c0c9403b8fb200ec3ef86070b7204742f787ad05a500ee00b8167091e1f64328811d0076181c1b785b904e617bc07582e50f5a1e9427680670ad6090201dc379002f005c3ef80cb01de00f401d40ef81561f742c2826d083e1f0c4df8114819700ec3bd85e70d9e1db4353810c807700ec0b1826d002e1f7c270822d0fba161424987c30d7e252c04d84188077293c00b87df00760d4c1be8b2d139a056c0e58bd316821f644a3865101f21f745da858501561be45d1841f12ba081440c830d086a052c513832101fa0ddc32a87df06a6124c52784e102222ffc0658967009e252c23b816904e6161a065c3530df22574155837d09c2072c5a089df029e2ba41cb8b4b16ba087433a87f117962eec43488b916ca10140c9805302ca0a6a02ccb41063d00ee00b87df0076016413687dd0b0a26fc3e186be80b3005c3ef87d901de101416387dd0b0a02ac0a3841f01960162077c7d90ca20ac4392811d01de167c2cd84ef030e17bc491403b802e1f7c01d810281d3104c20280e882071f642e28027067e040a01dc7d9007614442e241038cce16742568102867f101416388f4863f1abc1818b4a863b2d041be865486070e241f6838c84531d840bf411d8c0617b42dc40cb861a1a8444a86d90daa10f4277891904e6047414281148133032c04c414580960e62088c0950772213a07ac6ab1075005e30387d90ca211fc07a87d90c52005c1a7840500ce051426984ed067d03d600d8017063a1f7200bc94704b2002c0e587d90c0e03d42dc89df13ce258c1b4862f0b3a1f5432886fb08ca019c40c8b6506fa005c5798bd316821f745da858509260aac0a384e707e61f0c4a584a312ba0c0c3d687550a66052c5fe89d7117a2b7c115824312422cb4088833512e625c408c8967045103d63ec86510c0e1bec23285ed0bde019c17287dd0b0a124c27380f501d6014c45e841901361afa120c5ed0bde0b940338607028a1064209809f0e1a090444b431d880a124c15584c6853f09bc2188118817b0a7c05e40598556124c18f891b138d005e30387dd09260aac0a384e709461eb427887d90ca211fc314805901d6005c18e87d68007000c35e89910ea50396208809301c913c61ab873081eb18a407a432389260c8a275c16302d21112274c7df0c0e1c2a272cb2d06fa249a271cbc3178a1d5c40587590b8110661a982b3109d0eae20983ab0fcd0a6624484190531131635d86c70ee10e861d08a2e8533059c14c429b8926131213ec0cf053509ae135827c89ab0b9438744c7929602fa262c4e103860ef225dc2e1166912be0b1816909dd10d651384348743072c4a9414b82960e840e584ae82e705cc08a44af92a60e72256c6030bda25ea254c68f126d125e4b0838c867b1cac34b833c80ef1a5c03b44858f5a1752206c3e7058e103221bc863086d12065738396886b254c21a447f82d2058c2e34477828e124c129439786fe0e5a235c2d107ce1ae2232c16902c616e222fc2ab082224aa22ec1630d860e6222ac4bb0fbd113e276841509a9032639582e50191108e34584228873116423e84f287bf0f7c3ee4437866a25c221aca2f043624321eaca1307a910ce2f6876c8863071c027806a86db2b9c1b640998132157205ccadf144e27340e5814f017208dc213cae90a5d109637987de884719e4342441b82ce11d40d1441797861d645e2429988ea0a62201c4dd13b50fde3ef86e7103506864b983ed03410fce15584e70822243a1f8c21708ed0e5e4b8839707db155457d43e98e561c42197c32f08060ca201ac17b0ff200d437f43df893609e40a3804b04a507e630c85f881f307e42fa89df01f102c646780b109450f564c2821b12190f464ae88190a650076202801d053e02fa1e1c1cb129d0f060b1898a8387071c0e1856a86d71374155836a877f0d4c1cf41e586a613740f243a98e7621721d3c7df09ba0dea1d0c3690fa90e7e26f81e4837b07340de81b9027a012c159439d944e086c51789788737072c4a942318c5608c2190c00b06d218bc3ea8320809b0d4c0264139829604e21cbcb170ffd0e3658b891683432c5c0d04389962a245a07ec86f01f90dfe4378b0086e7209407e436d904a2c020aec15d144105660ac8a1e86d30564510400b82b2002a1b1c8090b210d464048a1c83f307e42ad425983f2096211bc2370bb90d1604d834484e309c43ef434780321d420d9c237036508d611a87da86831efc3ef41118dc2044219fc9d10fbd036e06e80da8027032c00942af8dba0aba098c3f502610cf639d887f0e310cae34b867a86470b1c0c542318c5e08c2190c969030508c61188182818f1a94063414b82960962063c54d018d01c6513821b00e1040e2f78102862b185c2a143118fb60c3633383ec860726fc35f40b992c20b841a380b9029d0b5e28082d680ef1cac421401386ba01da006c01300190b5e16b882885ff01440da4267869e093a0fec4e303f906de249814704ce09e402a81b685fb09e43cb42f983021a7c4b041e589960794007841909810b864b088af0aaa17ca0b5c27b02d5099e02a849301c103b63ec826701da16c216fc7dd054e2372165c7df0dd2) (ReplayFast.packedGroup 6 0x2ed4351837d1682002c117837306ee195413087db0fba0aac3d180f100fa1e8c16487dd055611d43ed82e912b20422078c77512122e9c5dc83c917862f1442c8108808f2f4c19f831f17862f143d089090eb6060405c849d01e224f439f87bb106e168438f872d008d042623a82cf00f2092c0c682b3023207a4156871502dd03ce03e87d90fbe1eb43bd84250bae102c083888f0b2a1c8c37686810a6a1a0c0ab8265021214d4063873f0f2a03cc2d2849d12050426084876f0fba12243ef87ad09e223dc2ca87a3022104260858109096d04461558147022201920c1c7ad09e220d20b8c7d90cba151c395851c80fb1f6c3ee87df0556124c03e88750c02139c0a3826d1326128c0b186f703761144261887b0d661ad430d861d0b9901f63ef842506ae1f743d688f70fb21f6c0b1830917a629444a3825913be034c1b4800b02e2117c4ae83d110320e6c0e789690306090c579849305562ed41a587dd08be124c1558323080a1fb44ee80570722027c09e87070b52128c139807c86972d943fd81d70ace2cb44e681f906960ddc0e58221009e048c21b8ba3067d0c263ef842506ae1f743d688f70fba0b3c3ed849305561f6418485370e56107434b888d0e220f9404b86c3077226da0b8c7dd0fb60fb43ef842506ae1f743d688f70fba271416484930fb20c2423a8171083a22341b843ed8d1e1f7c3d687e502c623dc36286c7084a0d5c24982ab0fb2146c1b882c70fda231420289dd013e0ed42d4817f04e6148a0a5c37d04bd02463ee809102950cf608e833c87d32d041be879087ab277c1e143ad83960f521d2cb4109c90d664c187de864f1d143ef842309521de4347843d0ade13142ac87350ae216c43c1832683ff25f428a41c3855607fc0e1431f917209845d182d885bf259c19f42d9974e0b7c1f6829b176a0c7a09dc13b02bd02fe097848902ce210405f409d813a139c2bd42cb8fbe0b7416583f7087902fe1a784050556051c1d680bf0ce2111c0af420186b20b620ffc1ff04020e921f2c72b139e1f3c1f4430988ce118c28982ab07f60f94184830500dd14be5e189670852264a296c7dd0556124c251452b84da24ca26dcbc3178a10a422987d68387051c27381c284ef09dc26d4527891a005a0a2c163028914865a0837d0f6914763ec855f0b1d146e02a827508ba219a28bc5ef0d361db228ac6990cbd10ce1be869087170df432c415f826a057a1c3c6c9135907c60f8838b13420e1a0a8c43302a109163338747064e232a0e3c24b004e09120ddc1c7009e06ea280c73b0ad9006600c8500808707c4021820a8a0300843808827108909f6082827c87870f441e14069849601a40fa42c181021cf2064c2c10d1e10cc06440e78cce039a059c1c70165135e13684d689f70aac4068328864b006400d8040858b051c13684df132502360468118854f0a9c162832485bb199c27d4235846a1f6a096c12d0231062e249805305ba062a10bc4e704da051c10b85fe89c71f6c40a86b70c22199c36081a681ab058c163805301aa170a270c247101d134e10f81f08387070c3c644c78c2218fa256c6570bce13321eeca1307b908d6125823487bb261421a41d78e560f7434b81d70ef910c620b8619086112660ac800a860300e44008300891f0c0c19f408b8ae6022a242cadf0a5d11fe30c834c87a3251c1e887d888e71b3439c446b97461dfa21ac21b12f110c62b08742882f1b5c34e428797520a1a1e4cbcb07910bd619382f50a290a361a7851308d505be0b78114850f2ed43438bb9179a0a1c095828d04a1103e1b88ade87db2ed4343431d8dc21ce2145cae716820c7402c837d05162d1c45588b907d9102e3ef86eb0a350c863ee8bb50e520c821f6c6a3114a0fb20aec15d0fa90fce3bd89c887df02bc08143ed97962e9c5dc83c8863f2ee40958bcd063d0f2616d89e0828b071c13a8144867f2d041be833e83fb102c28581fc85a727542f587df0f5a27542f182d2878b14d42794297852e175c3d689a6867f195419f43c184e62172078c73f01e10e2624c8388875707342e782b2871309dc207411b97a614b2065cba30f3d011e3ab841701961fac332804681b7036c08d43798fba051c26f855108821bf21bac8c30c610dbe4ad8363878a0f243f4433f91560cfa1a8c4930ec10c8633a832081a7072c0694345841e04aa09cc1cb02710cfe3c8867511720c8614d86a302562f2c18fc52d04a109365ac824c861b1ab45e442df86ea2ef216dc8690ced0ac65a68b5e85472d2c330400b801618ba14dcbfd0d290a1e5fe862484a32ff4310424197fe1a52108cbff0c49083e5ff86208117022c2c4404d8ef60132058c0b10fb90116249804480cb13b44a04063914e018c0324205902e0d120fcc73f0755008e3008484803b008c00e41bf83f21f6a08ec11d0fb5064e1e087da831303e41b1412f88e604ba07cc0f906a104e609c8962830f0ddc32c41658fba107c16f414d865a05320adc37d04a1049e3ab8417024e1ca20a7c147050d052e3ee86bf05be0452086c73b0bda1da42f7887f0e190236046820e8167012c0df40098cd20022058c4df028e207405980450d7e010c058410387ce20b2052c493009e252c23b8273095d0246029847680770fbc08e834c806b029437b40178076005c01a802708c623ca01ac0350a6e)) (q (ReplayFast.packedGroup 6 0x2f4c5dc83a508360f245e18bc512ce114c11383b90092289c04a897d05ce0c1456f40498fb20b7403d85ed0bde0cac46840358ef20322018c37d16822cb44a387d9005e005c12c89df01a6284c50d83d1004e293c1d6836904621e744b480fd06ee19543ef8bb50fba179c0e983eb0ef616f40df84e7144e09cc0a3821b07aa14ec496809b15d20e5c1f4821d00621f741f3834f04ce01243ee853b0136051c24482cf040a05dc01a40499286150424a86ab03d500c65b2807d118622e448489d50f9a1a8c5d382cf040a2ee40bb83c9134a14ba013c37d165a1f64017881913be0f444ae894704b2034c1b4801714261e7450d800b16822ed43ee87df015a01e409281cb02c60f7411580fd06ee19540138bd3006200bc00b80ad00be1f72018cb6500ea2b7c573848107d20cfc18f8bc3178a242442c818109ea012401840758eaa1de434b872b0a2e17b426a4049868613ca018c2170231009e03c87dd08360b3c01882b30c22199c024807b05560b240138075056e0d5404085a70e7a023c252833700ae033203ac41d00e901ee3ec85970c22226449e86a109ea0d5c38f83130eca110c32684910111012623a841b091201e409782d10a260f9c1a781d1009220f41f183ff0232101c1e688cd057200e403d88be815b1f7c0178017165a251c12c89df01a60da4509879d1436002c5da87dd0fb2179c0e9877b144e0e74273826d0436085c51783d5045625fc07e837700622f4c4a18541092a1aac57981eb133610dc5b282de806309b43ee814709ce081c04d82cf040a10744d6402f805e00c43ed80790fba051415980ad0fbe058c22f82e911321e6c1ab829509260392056c7db0496058c13a82be80eb050c0b640318fbe1f7401780310fb612fc2b480478fb209d422f877b0382031c44c817d03ba1f3437582e50a6a18c4179812107260b3c0a482ff022900c63ee802f0ad2117c3ef81d50ef613cc25085e30bd602bc3ed802f04ea034411d850b09fe10243ee845f07ce0d3c25f80930d42099c3e681bd0a0e146407f81b500ea050c08c82cd006100be528894704b2277c0698369008e284c3ce89690462286c4ae83d10fb220641d680fd0fb62ed43ee8ba3015a273403c81cb02c60b5c574837f034200bc46d80d4805f139c0a3826d042e064c1038b6500fa02d42478bc3178a259c42c803f005e0a7a06aca51128e09644ef80d306d2011c509879d12d2286c4ae83d10fb220641d680ad0396273416b8ae906fe08c407e81a117461f6c5a08bb50fba2cb41be83970caa0fa410e819316ca01f448488b9063e25d45d38bd31772106c1e4821712cd02e64638185010f103c579405f87ce099c12580790556124c163840501aa05fc1dc808711921464047805f0fc60452056cba314a2251c12c89df01a60da40238a130f3a25a41188a1b07a21f641d680fd0fb62d045da87dd015a289c273814704da086c10b83d5040e24b4574837f0342064c5b2807d0606016415180b5091e02e418f40b581e22f4a057c5310f1102b646d819316ca1f7c528894704b2277c0698369008e284c3ce89690462286c1e887d9075a03f45a08b2d06fa0ddc32a80af0fb2064c05640af95e610dc1f480b516ca1f7424981090fb605ec16484fd0a12266c08580ae816b2f4c18f81d70169042e3ec872b0926266c155832f0ace1a5c21f89cf06620bc41778835076e0acc0e68223027a1e32084c7db0496204a05cc65312121c942b240af976a2cb44a38a51008e09644ef80d31426286c1e883ad06d21e744b48af310c608c407e83770fb61f7456f8775166a0a2c10b8966815b1f7c44c893d018e1cfc35086eb0dda1c7c39683f30d8e1e0c3c088370b760bd203ec7d903020be41b88484804b1f7427387db04da051c103809b132612240bd86ff040a1bdc20e88bf03da02bc0568289004a240422b82fa808f011c3ef86010fba139c3ed826d028e081c0788bd301721f642b48819128e09644ef80d306d2002c528807d15be08bc0ae896906e6264c4ae8a270c1618245da810902161f7c05c87c50fb1042e5798335092614b44908973125209bc08589cd0396058c0dd823712ce2b9c3ba8ba3091d042e3ee84930dae042c35584fa8217175c318877b0fc104263ef87dd04da139c3ec8b65082e0c8c116804f0ad502e65d180470fbe18043ee84e70fb609b40a3820701e22f4c4a3825913be034c03e8a270ad225741e8839b145e026c2958bb506fa2d044a3825913be034c1b4800b14a22b7c11787df0c0205744b48373165a0ddc32a87db043607840f181db121a2b9c24083e901721fdc1f3834f0bb205d205ccb65067e0c7c3d0890903021f6440c89df128e0ba41c28297017103c604d87db04da1f740bd820508c607b43c54047856a011c07887dd0fb605143ef87ad11ee13c43e587db00f2085c08c40f382c6092c0c684cf09a207a43e440f1808e1f6c3ef82970fba0704169817b0f5a13c447b8275028a14941408183120e0fe421d4047856a01f456f8a51128e09644ef80d306d225741e887d910320e6c0e78969165a03cc4e681cb044212041f48ae703262d941be8b41001608bc1b983770caa2ed43ee87df17461eb42ca88f709e2011c5b2807d15be29444a3825913be034c1b4895d07a21f6440c839b039e25a459689cd0396088424083e91172) (ReplayFast.packedGroup 6 0x68416385ed0bde018417580690c6e040c227859280cb12a408184011265012657985f7166e10cc03281cb0fb220644ae89df0112284c01280190fbe251c1ac809b15be185c0fd86d1165a012201bc94704b20224509815913be034c3ce8a1b07a2019c0e583dd0fb220644ae8125139a001452782d715d20dfc24c822b01fa068419a87df008e006401282cb0436289c003896106061f7424982c707ce09cc03084450b0e186430b825d08da00dc044846d0fba051c00c84a909e61d14230847d0ed6256449786c7080222ec2d4849f041201942d940618716022410d81cb066a1f6440c895d13be1f7c5e98a13004a00644a385ed0bde0bac05687dd092605a44a580250bda0e2c3ec8bd300321d1405b856d0266202c044821b0fb220644ae81cb1426277c4a382d7004a00645da87df06b206bc0308adf165a10cc4be869904be098433a829b025611ac12840ad95e617dc59b84330137072c3ec881912ba277c0448a13004a00643ef894706b22b7c0fd8049165a11fc171404982960984024807d8a520df412640698fbe0c9c2118306800b022403387dd0926011c0b18079028e09b4141894b04a6015c03480250032001404488f309fe07140e487dd092609b40fe824b0fb20f9c3ef863b0da61d2424f87ab0b7e22ec1508295054a01f41c7844b07a617a2034c037058e12a4279830b020611f40348191107102562498333009e2694153817480cf02243ec80250fbe011c3ee81470bce26ac4a18493058e0f9c129804f00ce124c141824b033206540cd814d03e9019e1f581bf1185019637087de80c32cd459b8b2d0862234202ec13f0231011e3ef8025012a18443ee804700ba118c2c2404785a2059c23a8841097204bc0a3848b008e0f9c033878d135a07240e2808106ba02341b18021065a0a8414a895911aa0b0c0ce883480bb00943ef80950c2202243ee80471082026c29b82d102ce11d425c812f028e122c24383e7003209a402e87ab09ce22cc057802105422564032894480bb09cc29b87dd02ce051c00c805d02be0d4410a842904120ea202ec0890fbe02543ec8841013614dc23a82d107ce00641ac895902320fc402e849f026d01763ef80250c2221041f382d108ea1f643ee801906b2256408c840104e612e40b3812f008e051c24580ad04d209cc3ec87dd028e0f9c00c835907b20f6c4ac84010232082410583cd00ba0ea40308801025217a2057c401015e08240af844d00be10ac4008745087d02be08c83f1068e0e0c2678301022902b61048347075205ca04dc0190dc21f7a04ac0890fbe006416881670ade1eac3ee8047004a12e41f38841013626b41398727022a014c2438761028e127c04a884109720d5c37386e9011e10f41c340958b2613b404a8463088222ea04ac7d9011200940e383c7003211d42b7849f04e61c9c23880948137127c1ae808e812b21041ac89591175023e04081f0811300942748018810f1f6440c8947017101f614a836e80f7284c4a3825913be034c50d83d10759017e24987610782148a012c0190fb200940c984c8804b1f7403d845f03262d94596807b15e60cd4528894704b2277c0698369001600643ef887115be08bc325837707a20e6c0e78969124225c41c588790dc22394353827100be289c50983ad04360f543ba892d166a23442198515063e00945e9407b83261f7c18e801880bf1f7c470874a80b31dec1e2404997460b6201bc2c7055610141d880370cf9011e1498200807b1f740a3859309ce110422740358a7a1cda018c619062900be15584050c1d009e21b80870901006601387dd0032236c2b44027805e1f7400c85690cce1f7c308845f004e00c43ef87dd005e0064013856908be00d43ef802f003212fc3ee8027008e15a201ac079028a01ea018c4f50889009e2b486670c2210241f3834f0126099c0138815088a05a435e84e3026a046402581a3073211ec23c810104d5009e22f828d0a8201e40a281188033009c3ec802f0fbe00641a086190c2e150a00cc94704b2277c0698369005e005c509879d0062293c4b487d91032286c4ae83d1075a00d44e681cb06922ba41bf8027007a0124513821b000e0be402c8ba3046203f40d08b4106060a8c10e87dd028e1f7c2738bd3066a0aac2498405058e1b5c3e288b315e602f4191899b065e113c46381ad003225ac13d81b102a619f4190813504b6069a024c7df0c220abc16e86db087900f63ec87dd004e276425c803d0f8a1f7a01cc039116d00d601880270fb200bc3ee87df102a139c24982c7057a15042f389ab03d500c601387dd006a1f7c01387d90fba139c018826d0f8a0b1c24981ea806b1f7c3ec81ab10da03dc355841309260c944da88db09ad00c62f8802797460df459687d91032277c1e8895d128e09640698369005e005c509879d14362d045da87dd0fbe009c527823112d20eb407e83770caa00c44e681cb06922ba41cb83e9043a01241be8b41165a251c3ec8819005e005c12c89df01a6284c50d895d07a22e8c0138a4f075a0da4118879d12d203f41bb86550062072c4e6834915d20e5c1f4821d0fbe00d405f87dc806b2f4c01a802f069e1f743ef86110cce1b0420281c2806b289c10d800705f22cd45a3852105b20934309897d0bee2b7c01a8af280932d9403e88b912121a8c16c8ba7050e))) (q (q (ReplayFast.packedGroup 6 0x1b4095820f01262f0c5e28065085a1fbc0dd831280f7277c3ec881912ba251c03d894d0f5e0d2456f89cd0e421a5c36c86d50ef902860b18493047208cc15b852301d60b0204fc13904b20da402a89690f0a218c37886ef0442006444789cc80cb1f74155800506a6137424980010fb22f0c5e287a1085a1d6c22887ef0376127408c841909b6048c04f88a7082603b201ec1630fba0aac002835309ba124c27c85050cce08cc00b8523075600f41d780cd01d2015c07a4037801e1f640028511127a1c9412b83530996093c4b787dd09261af4141400f949e251c12c87d9000220644ae813906d200142e28a130f3a25a411887db006e273409280fd09960cd45da837d06a6003c59680af00222e8c0568b65011225c403288ab01722d94073873f1066194c56f8675084e12ec05040b995e625344a48433117202cc28a88a511a22d1c0158b40814301b421980a0815f003c00283530fb2171426582c7080a0f9c27b850304ce25bc00d83a70fb9006e3ee82ab09ba132c249817f026a04f4296844d014607bc12a80811002270c35f400f86fa293c4a382590fb2000440c895d02720da42e28a130f3a25a411887db006e273409280fd066a2ed400d80050a0613dc3ec85c50fba124c20282c70fba0aac002835309ba132c00087d9015e003c2a583290702134a00dcb6509921ec45a08af310c6019c5d188ab016e2b7c3d784970036012405688d0816f1de439086970a2e054205ac493080a0b1c155835309ba0d7c2a589dd11f60ed435f816102fe014c1a840ad93be02b2059c9750d0e01b4095820f0196026a057c7db097a0d3406b80dd0bda0a7201ac7b30ac61f64392865d006a15940838375047a17f406d40a19172028409540ad83960d2204cc3530009007e02781f880372d1c05682b10036007c45c89670d460b6c04c8093068902b65a382b111721a8c343806d0256083c049809b0f420ff43cf40a78fba124c20282ab09ba154c47f8493058e152c4ee80a681431a8c049820e800f06cc16b8ae9000d01ce1fa825b00e5027626387da81372f3408d409997960842049cbcb0235022e5d48bb881132ba41bf407197a615da036cbd3048101ae5e9861e80d325cc151406792e61952032c9730cb1018607c81ce80ab254c0e7405185c20e32025c2e1166d01264b08b36808f09cc1dd401980320eb201dc03b0fb500de25687da804300841a3401982720e6a004c2d50a9a002433386110aea1d1416e83cf0bda0d9c12280a108c21cd2009c13913be14cc1cd81cb1309003e3ed86670e7e092436c86d5087a259426680d70a9a0f2c08b4001800a0d4c01b87dd000a0414007835f0002103418e845e801f124c02a835f0e660dac1a9841105560aec0b08093045100063ee845f0fb2001400087dd006e003c18e85110fb6149c0a382790956011c00987ad0a221f6c30388510dce10f40894013829e264c32782130031003e0008037000a005c3ee84ab0fb609d40828235115a0aa411f80fb08b900063ee814704f200dc00284ab096212cc2538049063a0f9c28880130fb60fc408280cf059a1c0c000829305221b2c00785ed0bde05a421e82eb0166012c471400f896612c414884a7001e0fc427984a908fa136417b8141131204ec0c7842f0449012601b8005001e1f74399809d08021f740a382790091012e25984a70c22009404585d880931a841ef80b302d21daa01bc00506a61f7401b800509961902023c50d0a821f6a015c72b005500f610f851f026a07ca01bc7dd08be00dc02380050fba0d4c23787390dbe00f40238037000a1f6423986a106a6132c3ee80490a1e116c234828104fe068c18988428093011c01b80050e721b7c350846f08e60d4c26587dd00920514421804b0a6a275201ec1050996053c2e8839f083e1afc0b0805101c2126c4bb803c809701e418940498fb21ce436f846f009100de3ee8037000901263ed843d0e8a199c2ba89650b0e035c2a681170afa16d2023c00506a61f74399810506be0dac20882ab0806124c02a82bb02c208a201ec7db115a08d201bc0cf074e026435f4035806a1f62012c6d70f56214200cc2190fba051c067833b020a09f435f8115059a0a3c20086bd007e012c1ef80190a0601b4035810f01c6120c17e401989be13040ef81d9033e06a40b48598800b251c12c8089142612640ac802500321f7c3ee87d9000a2d9448986e1144e01c410d803712ba2064438887909921cec09c8adf0d562cb43398a1b0c8628bc1ce837306ee0f540a3897f09020e2c02384e70e721dd459a843300921f743ef86e10926244c2c9814710f21aac438810d02ce1b244d2844f007a11644ac404997a60c7c28a88d1125a293c13684151326081c1d18040808f1f7c37086b0806f06dc3ee4005800a1f742b4802512260062002c7d91032277c1e8895d0112284c4a3825901a6286c0ac879d008e2f4c24c802500320cd403389cd024a072c1ee822b01fa001452782cb05ae289c574821b06fe0684003896106060e2c02487dd0926011c00c8025000a0b2c0a3803704a6013c163830b00ca1f7424980670fb21f7c04480470032009400282cb028e00dc129830b009e20644ae8947024a072c4e68a1313be293c16b8ae904b20564069879d14360f441ee837f066a086c513800712c20c0c24c822b01fa) (ReplayFast.packedGroup 6 0x1f6c1f583c7131e250a004c7dd000a059426f86e10e7619cc004888308422602004c00509961f74001826d0f86124c26f8147041a0b143ec831d0992002425a81630161002613687dd028e1ee41bc83610129000e3ee800503ca002400787d900260c7400286e10f7a21e43c7862d0d5601fc26480030022008c3ee849309ba0d4c155827713360cbc189813d0a5a028c2268085088e1382009c7dd000a1374001801107120aac2498353005a004c00b80150826025c3e7801f08060edc1d9811911fe04f4014852d034a111c12340158006003c0028013002e29443ec8001001200b457987dd09ba00441c4833513be0f44249837d16822d944a382591032257409c836900162ed406c8567165a2b7c117864b13762e8c455813102c6072c019805512d224844b883e911721a8c34380190fba0aac002835309ba112400a80648033009c11080351399004e01687dd000a1374001801107120aac2498353001e1f6406180130826025c3e7801f0052100c1db83b3023201e409e81d30a5a0694223824680271f7400280110006030c0b1824b0026020c1a8808100a61afa009c7dd000600140088ba300122d943ec8001001e0364596837d168200b45798335128e096440c895d02720da4509879d0016159c56f86430c9626ec45580130186132c26e838906be02ac1a98bb50262058c28f803d086a006433a86ab004e1c340bc81250dd618c2016c0110fb20004004800f11321bac376805902c61f1439f82e9127a00141a984cb049e25bc02680790232131401f88370b7e0a7a001c009001e1f6400284b1094e12cc001807f063a132443c86ab0fba124c4cd88ff0625007e249801e804f0df45a08b6501b2159c5968adf004e00b202dc139074100b63d783e9129222e45a386a3114a024c3cf805a80071f74155800506be003c25984a7096212ac00487d9092602ac1fd88ff000600b402f86ab057621b44ea811f010214d439e86eb009e07e4386405f89260aac3ec899b00de0064209832d01b20632016c003001e001425887dd092623fc15584ab07f602ac1af801109f2141425984a7001200b202dc06b178e01c4095402d89260aac3ec802d02c61f6435582bb10da020442f873d076e0ecc1d581a30182088a016c99b065e01bc00c84130a3e0cb406c80f28033124c15587d9133603141ca82b301b2014c02d4003801e002400082e9000a1f643e284b309621f7444c86eb0dda016400881630f261cfc49e82ab09560fec253824b009a093c4b78003098a16dc41b40118012003c5b2894704b21f64000881912ba04e41b48bb50fb6293c04e827f0622184427a83350bde17b44e68125142602b4579832b00c2062421a8231129a23443258adf0032012421988b900222cb401b8515005a002400787db000202742f687d90bde0cac27a894712ba206413f89cd149e0c4405688d116ca2bcc092894d066a01240088b2d0a2a096409c8369142608c4325818900c210d456f8019006e10cc45c80050996199c1e7825d176a12cc5d186a300c622ac3cf8687013601ac0958071178e0c343298501074900b613089750d0e00941d2802d0ecd0096045809b00d6080c0388ba30619004615785428013002400282990fb9002600287dd001214441af801108422232008c0050012144406187dc80130094002835b001e00043ee87d90fb60c44333861103a602ec163825d0996124c275802b0aea00240a381bb00221c74096826f0cfa0c5c062885c80570b1c01587dc804b00143ee80250a220d7c02f84211119017e01280050a22030c3ee4025801e00143ee87db004a0b1c015c02b080a12c405a88f4806f0df40c340358506065c409402d8fb61cec05d863f0b0617b4016400f801e1f7400284dd063100ae1b280a6801f003c00281e50fb900661b68481092e2cb43d78725127a2bca007c7dd000a0414265803715e60cd400785110fb2000401a802b15be251c12c881912ba04e41b4800b13be0f440e580550c86192c2ba873b02c6017c2648b2d16ca0d7c5da84dd06fa0d4c1bd80a1174629444b4892112e2061c455803d0cea01b4095820f01261a8c45c869112921ebc00c826d014a0b0404840658fba124c3ec800117862f143d0875b093a16bc2d882730cde199402b80eb0372048c0e280ed0e5a049a01ec49317862f1421684510376063201ac005001e132c05587dd06a60df45a0803715e600044ef83d10a222d941af8335128e09643ec881912ba04e41b481cb00aa019445c8791015e092c0e5800509962bcc00089df07a21f642888335103225744a3803d14a2027c24b807b0f6600d400287dd05560d4c26e84930fb2144439783390ace01e447c81f9009e098a01acadf0f5e08844e689b3006902be59680a112e229444b484371242088400c8adf139a1de40b886970e560bb42eb86310c4619e43a640658002277c1e889470fb220644ae813904b20da40e58055001e092c0b187dd000a13741bd84cb174602ac1a9837d168200dc249851116ca0d7c0058bb50d4602bc00089df07a2251c3ec881912ba04e412c836903960154007824b02c600143ee84dd06f6132c5d1837d168200dc579851116ca0cd40058bb50e4a00f452889690456090c0328093041e04ac035809f0cea019c45540af965a028452889690456090c4dd86270d0e)) (q (ReplayFast.packedGroup 5 0x6001800d1746001405585850fba051c0b2833509be1c045a08947000225743ec8819144e277c1e8805b04b204e41b487d5043625e450983c312fe0054527892d01121f6c0088009001608ac07e8bb506fa019c00c86a10a8227340e58007092e0fa410e8023003a0b1c27b850307ae006a00cc37d16822bcc4a6849707d2087400c818b005d008e000895d128e072c4ef8003144e1f6440c8007078624b45da8b65061e1ec445c8adf165a02cc25d81fe80332d9445c80b3114a2d1c4a48049165a02dc468400d800600140b283350002251c4ae87d91032289c4ef83d100b6096409c83690faa086c4bc8a13078625fc00a8a4f125a02243ed80110012002c11580fd0fba137c265801906a6095c0d78b2d174625c42a089cd0396001c4a480370866087401183e1003e023c021800d009e07dc23b4019800a132c0018165066a1f7426f8bb50fb22bcc4a6849700320b1c1f083d707e2010410a8043003d008e0018a270fb2000440c895d176a251c5b2807711722b7c0ff80b2803f0b1c22a8161007100665b2807709922b7c4688b2d0976145401b8433117209840594015800a000c0774011801200143ee84df0631003e1a9831a801300143ee814709be0024258815480131f640048015001e273452787db01322d0419a8947000225743ec88190006289c4ef83d100b6096409c83690faa086c4bc8a13078625fc4968089001608ac07e81cb000e125c0348ba30fba001426f81470a5a05ac155816512d62ed41be802b00e6037c1f48b6500ea021c39481e7043a22e456f804b0cea00443518b47006222941d28024802b001400180ee8013002400284b10b090026001821b128e00044ae87d91032289c4ef83d100b6284c1e1897f13062b7c0048a4f125a109c19a800f139a25f4024800502ca1f7424981cb0fb61b8439d814709be132c339801507e20d6c44182c707de2e8c00886170c320d345968019002605840b4808f087224ba00cc0030436251c000895d0fb2206451389df07a2016c50983c312fe24b4213825902720da43ea897906da0144219800b045603f401b821d0fba124c19a8bb515e607ec03e85290f3e16043518687013601ac1018071178e2f0c4b3842b066626a200ac0030436251c000895d0fb2206451389df07a2016c50983c312fe2b7c527892d084e096409c83690faa25e41b680510fb6002c11580fd176a2d9418e84c90d622bcc4688b2d078e012428a8037139a10cc0e588b90a5209844ba868702b60092009c6bd09260ef44a5805700b90046249814709be0044275816104e61054129804f011900462498045129609cc3938988801f) (q (ReplayFast.packedGroup 3 0x3bc3ed400780121f6c3ee800100061f6400281650926002c328811d0e76001c0a384df001a09cc02384ef095e18142f78893067a0b1c1f083ef09be132c0098021003d00363ee8003000202942498147000a137c106899308ee0de402982850d7d002e00387dd000a137c0074009800a000c0774007800a001c2588584800f000400380170fb609b40b18986800f000400180050fba124c3ec86e10e7619cc00387d91306000c0028009058e09b43ee8493028e137c0b183ef008900263ee800304da1f0c00286e10e761f643398493091a21e426480a906c2058c05840078fb600ec303862906a6119423b80530161) (ReplayFast.packedGroup 0 0x1f7400283bf000a000c0038001002e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008640800000000004000840000000000001000a0a00000a4a00010000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008640800000000004000840000000000001000a0a00000a4a00010000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008640800000000004000840000000000001000a0a00000a4a00010000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [28, 45, 47, 50, 53, 55, 77, 79, 85, 87, 100, 154, 159, 174, 219, 226, 229, 230, 235, 250] 0x40008640800000000004000840000000000001000a0a00000a4a00010000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j19.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 23 ≠ false
    have hv : Q7.OrbitH7.ext p d 23 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j17.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j18.mp hpred)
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
