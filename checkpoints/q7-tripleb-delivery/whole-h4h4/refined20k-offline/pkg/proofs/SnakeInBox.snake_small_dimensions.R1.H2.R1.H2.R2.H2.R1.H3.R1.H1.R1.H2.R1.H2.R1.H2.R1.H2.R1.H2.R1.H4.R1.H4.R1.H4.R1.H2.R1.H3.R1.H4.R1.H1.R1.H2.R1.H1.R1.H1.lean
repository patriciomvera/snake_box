import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x63e)) (leaf 0x1e22c4578ad)) (.fork (leaf 0xea15429815) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xfa1d439855) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1131c7)) (.fork (leaf 0xea1b432845) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x2023c4778d1)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1822e45a899)) (.fork (leaf 0xfa1742d81d) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1021fc3d83f) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ae354698c3)) (.fork (leaf 0xda1ac3284d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x4f01e)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x17a2d44a835)) (.fork (leaf 0xb215c2a819) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1021e43a869) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1be3446788f)) (.fork (leaf 0xe21a433865) (leaf 0xeadce252))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ea3545a875)) (.fork (leaf 0x17627c4d88b) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x17e2dc5783f)) (.fork (leaf 0x1021842c821) (leaf 0xcf597242))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x19a2344580d) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021c437869) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xea1941a825)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(finish h)⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 90 [94, 74, 26] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1762d4598a3)) (.fork (leaf 0xb215c29847) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1ba36c6685d)) (.fork (leaf 0xf21dc33857) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1da374668c5)) (.fork (leaf 0xd219c23827) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xc217c2b81f) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ce31c53867)) (.fork (leaf 0x18624c41803) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1aa34c62855)) (.fork (leaf 0xe21bc3382f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x15222414809)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xf61742d84b) (leaf 0x11b806))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1d6394718a3)) (.fork (leaf 0xfe1ec3583b) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1a233c668c9)) (.fork (leaf 0xf61b43584b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1822844f899) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ca334628c3)) (.fork (leaf 0xe619c31823) (leaf 0x124898))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1e23bc758e7)) (.fork (leaf 0x11018f) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1e61ec39863) (leaf 0x1338b6))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xda19426845)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 45 [46, 37, 61] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1622bc48831)) (.fork (leaf 0x1aa1d42c855) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfa1d432855) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1b234464889)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12789e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ee3cc69873)) (.fork (leaf 0x16e27c4c897) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1762cc5583b)) (.fork (leaf 0x1ba1742681d) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1ee39c718c7)) (.fork (leaf 0x2022043e879) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1e635469893)) (.fork (leaf 0xfa1b43284d) (leaf 0x12f82e))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ee2dc53897)) (.fork (leaf 0x1b21e42c857) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x2023846f8d1)) (.fork (leaf 0xfa1ec3983b) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1be33c4784f)) (.fork (leaf 0xf21a433829) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1be2844f81f) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x2023045c8b1)) (.fork (leaf 0xd619431843) (leaf 0x123816))) (.fork (.fork (leaf 0x10a13f) (leaf 0x1da3ac728ad)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ee35c698c7)) (.fork (leaf 0xf61d439853) (leaf 0x10960b414))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1622bc1882f)) (.fork (leaf 0x1da2b44682d) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 46 [38, 14, 110] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e62dc598a3)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfe1dc33837) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1ce19c23827) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1422644a889) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xfe17c2b84f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1de3b4758e3)) (.fork (leaf 0x11e23445883) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ea35462895)) (.fork (leaf 0xfe1bc3382f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xea1541a815)) (.fork (leaf 0x1d62ec568ab) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1822e45b899)) (.fork (leaf 0x1b616c2984b) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1e639c718a3)) (.fork (leaf 0x102a03) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c234466891)) (.fork (leaf 0x1d61ac3184b) (leaf 0x12d82a))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x2023fc60881)) (.fork (leaf 0x1c62ac51883) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ce33c648c7)) (.fork (leaf 0xda1a432845) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1de3ac678af)) (.fork (leaf 0x1a22c448889) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1f23646a8c9)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10e615266))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1a233c2884f)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1622bc54831)) (.fork (leaf 0xea1642a845) (leaf 0x2023e440879))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1ea1d439865) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1b232463889)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x107145) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1aa25449815) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f22e45a839)) (.fork (leaf 0xba1542681d) (leaf 0x11e88c))) (.fork (.fork (leaf 0x105139) (leaf 0x1d239c71867)) (.fork (leaf 0x2022043f87d) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xda1ac2682d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x2102202402803004)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x16e2cc53897)) (.fork (leaf 0x1b21842c857) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x116a2b)) (.fork (leaf 0x1021e42c839) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1be33c6384f)) (.fork (leaf 0x1d21a433865) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x118a2f)) (.fork (leaf 0xce19431843) (leaf 0xd159b244))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1e23b4758cd)) (.fork (leaf 0x13e2444788b) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1be3646b857)) (.fork (leaf 0x1021c428831) (leaf 0x10760740c))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x620bc1682b)) (.fork (leaf 0x1da2c45682d) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(bitC h 27 0 2 (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1e62d459893)) (.fork (leaf 0xee15c29817) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xee1cc33857) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1da3746684d)) (.fork (leaf 0x1ce1dc33863) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x13225c4a889) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1822fc5d89f)) (.fork (leaf 0xbe16c2b81f) (leaf 0x120890))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1e23a4738c9)) (.fork (leaf 0x19224444809) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xde1ac3382f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1d62bc568ab) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1722dc5a899)) (.fork (leaf 0xf617c2d84b) (leaf 0xb956b236))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1e63ac738e3)) (.fork (leaf 0xf61cc2d83b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1a233c66851)) (.fork (leaf 0x1d61ec3786b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1822844f821) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1aa33462845)) (.fork (leaf 0xea1b432863) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1a224447889) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61cc31833) (leaf 0x10d613266))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xee19c2b847)) (.fork (leaf 0x1de2fc5782f) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x1aa1742a815) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1ea1d432835) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ba3446688d)) (.fork (leaf 0xde1a433847) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ae27c4b893) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1822f45d8b5)) (.fork (leaf 0xc217c2d857) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1de39c63867)) (.fork (leaf 0x12622c41803) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e635c698c3)) (.fork (leaf 0x1da1b42682d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x14620c11803)) (.fork (leaf 0x1d22a453889) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1b617c2e85b) (leaf 0xb5563234))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ce394718c3)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1d21a432849) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1c634c61883)) (.fork (leaf 0xe61ac33863) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1da3ac6686d)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1be35c4b857)) (.fork (leaf 0xf61dc39853) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xee1cc1b833)) (.fork (leaf 0x1de2fc588af) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x16a2cc52835)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1be36c6789f)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1298a2))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1b22e44c889) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1be17c2b81f) (leaf 0xcd593242))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1d638c5586b)) (.fork (leaf 0x15626c45883) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x131832))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xee15c1b817)) (.fork (leaf 0x1762bc5588b) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1f22e45b899)) (.fork (leaf 0xc21742d81d) (leaf 0x11d80a))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1d2394718c5)) (.fork (leaf 0x1021f43d85d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1a233448851)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x85)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ce35c638c3)) (.fork (leaf 0xea1a432825) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1de39c678af)) (.fork (leaf 0x16625c49883) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1b23544c859)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xf61cc2d853)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 90 [89, 82, 26] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1822c4578a9)) (.fork (leaf 0x1aa15429815) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1be36c4d85b)) (.fork (leaf 0xea1cc32855) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x19231c62889)) (.fork (leaf 0x1ca1b432845) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1aa2644a893) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1f22e45a899)) (.fork (leaf 0xc21742a81d) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1021fc3783f) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1b43584d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x6704e)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xc21642b849) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1021e43a839) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1de3446784f)) (.fork (leaf 0xd219c32849) (leaf 0x12a824))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xd619c32863) (leaf 0x122894))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1021c437831) (leaf 0x106e06262))) (.fork (.fork (leaf 0xe214426811) (leaf 0xde19c17827)) (.fork (leaf 0x1d62ec5588b) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1ae17c2c857) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfe1dc39867) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1da3346284d)) (.fork (leaf 0xee1bc33863) (leaf 0x1288a0))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1f23d4798d5)) (.fork (leaf 0x114197) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xbe16c2b84f) (leaf 0xc8589310))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1d239c728c9)) (.fork (leaf 0x13224444809) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xfe1bc35867) (leaf 0x1308b0))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xba1340e80d)) (.fork (leaf 0x1762bc568ab) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xb8569236))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1e6394718c3)) (.fork (leaf 0xf61cc3585b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e2344678cd)) (.fork (leaf 0x1d61b43584b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x14227c4c821) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1aa334648c5)) (.fork (leaf 0xe61ac31843) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1e23bc758af)) (.fork (leaf 0x14224447889) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1e61ec39853) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xbe15c27847)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1622b454831)) (.fork (leaf 0x1aa1742a845) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1c23746d8d5)) (.fork (leaf 0xea1942a835) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1da344668c5)) (.fork (leaf 0xde1a433863) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1e638c59873)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1762ac4d83b)) (.fork (leaf 0x10215d) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ce38c63867)) (.fork (leaf 0x2022043c861) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xda1942682d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x11620c05803)) (.fork (leaf 0x1622a453889) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ee2dc53837)) (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xb4561234))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1d639c728e3)) (.fork (leaf 0xfa1ec3583b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe21a432829) (leaf 0x12b826))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x18e31461883)) (.fork (leaf 0xe619431843) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x19e27c4788b) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1be35c63897)) (.fork (leaf 0x1e61d439853) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xea1cc1a833)) (.fork (leaf 0x17e2c4578ab) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(bitC h 45 0 0 (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e62ec598a3)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ee1dc33857) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1b22644a889) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1be17c2b84f) (leaf 0x121812))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1da3ac7186b)) (.fork (leaf 0x13623c45883) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1de1bc3384f) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xbe15c0f817)) (.fork (leaf 0x1762bc558a3) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e63ac718a3)) (.fork (leaf 0x10817b) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1e234466891)) (.fork (leaf 0x1d61ec3584b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x2023c460881)) (.fork (leaf 0x16a2a4528a3) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1ca1b434865) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x13625449883) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1f23646a899)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x134838))) (.fork (.fork (leaf 0x109153) (leaf 0xea1cc2a853)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(bitC h 40 0 4 (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1822c457831)) (.fork (leaf 0x1aa1642a845) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xf21d432855) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b232462889)) (.fork (leaf 0x390360680ca18822024) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1aa2d44a815) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1ba1742a81d) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x2022043f861) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1b635469853)) (.fork (leaf 0xe21b43282d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x2402803004003004)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x1b21642b849) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x2023846f8dd)) (.fork (leaf 0xfa1ec3986b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1de37c6788f)) (.fork (leaf 0xe21a433829) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x10f19b) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x2023045e8b9)) (.fork (leaf 0x1c619c32863) (leaf 0xd259d338))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x15e27c4888f) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1b235c63857)) (.fork (leaf 0xf61dc3a873) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xf61ac1d82b)) (.fork (leaf 0x17a2b44682d) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1762dc59893)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1c237c6d89f)) (.fork (leaf 0xee1cc2b837) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xee1bc33827) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1722644b889) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1822fc5b89f)) (.fork (leaf 0xbe16c2781f) (leaf 0xca58d240))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f23a4738a9)) (.fork (leaf 0x19226444809) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ea3746a895)) (.fork (leaf 0xde1ac2782f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xc214427849) (leaf 0xde13c1780f)) (.fork (leaf 0x1d62b4558a3) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1722dc5a839)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1d639c718a3)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1e2344668c9)) (.fork (leaf 0x1d61bc3582b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x2023fc778df)) (.fork (leaf 0x1c629c51883) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ce324638c3)) (.fork (leaf 0xca18c22825) (leaf 0x12581a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x16228448889) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1c23646a899)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xbe16c2784b)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x16e2d459893)) (.fork (leaf 0x1aa1d42a815) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xf21dc39857) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1da3446688d)) (.fork (leaf 0x1ce1bc34867) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xc217c2d81f) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ee39c63867)) (.fork (leaf 0x18622c41803) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1e636c698c3)) (.fork (leaf 0xe21bc3584f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x12222408809)) (.fork (leaf 0x1d22c454889) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xf61742d853) (leaf 0xb6565234))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e63ac728e3)) (.fork (leaf 0xfe1ec3983b) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1d61bc3686b) (leaf 0xf15db256))) (.fork (.fork (leaf 0xba13425845) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1aa324628c3)) (.fork (leaf 0xd619c31823) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1da394668ad)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1e61dc39833) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1722dc1c837)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0xb215c2a849) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1021e43b869) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1a233c6384f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x17627c4d893) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1021842e859) (leaf 0xce595242))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x19a2444688b) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x108a0f) (leaf 0x105603262))) (.fork (.fork (leaf 0xc214426849) (leaf 0xda19416825)) (.fork (leaf 0x1762bc5582b) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1f22e45b839)) (.fork (leaf 0xba16c2a81d) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ea39471865)) (.fork (leaf 0x1021fc3d86f) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1101d1)) (.fork (leaf 0xe21b43582d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x87)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0xd219422825) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x114a27)) (.fork (leaf 0x16626c49883) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1101d9)) (.fork (leaf 0xf21d439835) (leaf 0x110619430))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x20238440861)) (.fork (leaf 0x1822c4578ad) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1622bc56831)) (.fork (leaf 0x1aa1d42a853) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1be36c6985b)) (.fork (leaf 0xfa1d439835) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1151c7)) (.fork (leaf 0xda19422825) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x2023c4768d1)) (.fork (leaf 0x16a2644a893) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x1ba1742d81d) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ea39462865)) (.fork (leaf 0x1021fc3b83f) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xda1ac3282d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x5b036)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x16a2944a835)) (.fork (leaf 0x1b21642b855) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1021e43a859) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1be3446784f)) (.fork (leaf 0xf21a433865) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x122814))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x19a2b44888d) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1021c437851) (leaf 0x106605262))) (.fork (.fork (leaf 0xc214426811) (leaf 0x7e0dc17827)) (.fork (leaf 0x1d62ec558a3) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 90 [82, 74, 26] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1762d459893)) (.fork (leaf 0xb215c29817) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1c23746a8cd)) (.fork (leaf 0xf21dc2b837) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1da3346288d)) (.fork (leaf 0x1ce1a433827) (leaf 0x128820))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x110197) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xc217c2781f) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x18628c41803) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xe21bc2782f) (leaf 0x130830))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x19222424809)) (.fork (leaf 0x15e2b4558a3) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1b61742d84b) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1d639471863)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c2344678cd)) (.fork (leaf 0x1d61ec3686b) (leaf 0x12c828))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1c22844f899) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1ca354628c3)) (.fork (leaf 0x1c61cc33863) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1e23bc758cf)) (.fork (leaf 0x12223c46889) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf61cc29833) (leaf 0x10c611266))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xea1942a845)) (.fork (leaf 0x15e29c4782f) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e22c457831)) (.fork (leaf 0x1aa1642a815) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfa1d432835) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1d234464889)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1e638c69873)) (.fork (leaf 0x1ae27c4c897) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1762cc4d83b)) (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xc4581300))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1ee39c71867)) (.fork (leaf 0x2022043e861) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1b635c698c3)) (.fork (leaf 0xfa1b43282d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1161a7) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x16e29c4b837)) (.fork (leaf 0x1b21642b819) (leaf 0x11a804))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfa1ec3585b) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1de33c4784f)) (.fork (leaf 0xe21a432849) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x17e27c4d81f) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xd619431823) (leaf 0x123896))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x15e27c4788b) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x1e61ec3a873) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xae15429813) (leaf 0x720dc1a833)) (.fork (leaf 0x1622bc558a7) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e62dc59893)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xee19c2b837) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1722644a889) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xbe15c2781f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1da3ac718ab)) (.fork (leaf 0x13623445883) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ea35462855)) (.fork (leaf 0xde19c2782f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xc214427811) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d62b45588b) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1822e45b839)) (.fork (leaf 0x1b61ec2d853) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1e63ac718c3)) (.fork (leaf 0x104a07) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1c234466851)) (.fork (leaf 0x1d61ac3182b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x2023f460881)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ce35c648c7)) (.fork (leaf 0xda1a432825) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1de3ac5786f)) (.fork (leaf 0x12e25449883) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1b235464859)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10e615428))) (.fork (.fork (leaf 0x2a43483905a0a814c21012) (leaf 0xb215c2a853)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 45, 33, 57, 9, 105] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1822c457891)) (.fork (leaf 0xb215422815) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xea1cc2a835) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1a232462889)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xfa1742a81d) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x2022043f879) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b635469893)) (.fork (leaf 0xe21b43284d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x610a212422843084)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x16e2cc4b837)) (.fork (leaf 0xf21642b849) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1181df)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1de33c6388f)) (.fork (leaf 0xe21a433849) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3342e84f09c1362484501a) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x2023045f8b1)) (.fork (leaf 0xce19431823) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1e23b4758ad)) (.fork (leaf 0x15e2444788b) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1328b4))) (.fork (.fork (leaf 0x107151) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1da2b45282d) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 93, 13] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1762dc598a3)) (.fork (leaf 0x1ae17c2b847) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xee1cc33837) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1da3344684d)) (.fork (leaf 0x1ce19c31827) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1422644b889) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1822fc5b8af)) (.fork (leaf 0xfe17c2d84f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f23a4738c9)) (.fork (leaf 0x15226444809) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ba35462895)) (.fork (leaf 0x1de1bc35867) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762b4558a3) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1b617c2d84b) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1d639c718c3)) (.fork (leaf 0xf61ac2d83b) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1c2344668c9)) (.fork (leaf 0x1d61bc3584b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1c22844f821) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x19e324638c3)) (.fork (leaf 0xda19431845) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1de3ac738af)) (.fork (leaf 0x1a224446889) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1e61cc29833) (leaf 0x10d613424))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xa213c2684b)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x16e2d4598a3)) (.fork (leaf 0x1aa15422815) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf21dc39867) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ba3446684d)) (.fork (leaf 0xde1a433827) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1822f45d8ad)) (.fork (leaf 0xc217c2d84f) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1de39c53867)) (.fork (leaf 0x14622c41803) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e635c69893)) (.fork (leaf 0xe21bc35867) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x18620c21803)) (.fork (leaf 0x1722c454889) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xba16c2984b) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ce394718a3)) (.fork (leaf 0xfe1ec3985b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1d21a432829) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x10c14b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xd619c31843) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x15e27c4780f) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ee35c63857)) (.fork (leaf 0xf61dc39833) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xb615429813) (leaf 0xf61cc1d833)) (.fork (leaf 0x15e2ac5388f) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [46, 41, 37] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(bitC h 36 0 5 (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17a2e45a895)) (.fork (leaf 0xc21642b855) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x106a0b) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be344678c7)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x10aa13) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x10716f) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x14227c1081f)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1722dc4c839)) (.fork (leaf 0xfa1742d855) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1da39471865)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3a03c0700d119c32048050)) (.fork (leaf 0xe21b435865) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1ca1d434865) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x1de33c5786f)) (.fork (leaf 0x1a625c49883) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0xf21d439865) (leaf 0x110619268))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1b235c2c857)) (.fork (leaf 0x1622bc568a9) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e22c4578a9)) (.fork (leaf 0xea1742c855) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1b634c4d85b)) (.fork (leaf 0xea1cc32835) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1a232463889)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x103145) (leaf 0x1ee3d479873)) (.fork (leaf 0x1aa2d44a893) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1722d44c839)) (.fork (leaf 0xc21742681d) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1d239c718a7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1b6354698c3)) (.fork (leaf 0xfa1b43582d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x79072)) (.fork (leaf 0x16e2bc538a3) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1722dc598a7)) (.fork (leaf 0xc21642b819) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x1021e434839) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1be33c6388f)) (.fork (leaf 0xd219c32829) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xe619c32863) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x10f18d) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1be3646b897)) (.fork (leaf 0x1021c434851) (leaf 0x107607262))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xee19c1b827)) (.fork (leaf 0x1da2b45582d) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 91 [92, 89, 83] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1ae17c2b853) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1ba3546685d)) (.fork (leaf 0xfe1dc39857) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1da3746688d)) (.fork (leaf 0x1ce1bc33863) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f23d4798b5)) (.fork (leaf 0x117197) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1822fc5d8af)) (.fork (leaf 0xfe17c2d857) (leaf 0x120810))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1d239c728a9)) (.fork (leaf 0x15224444809) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea3646a855)) (.fork (leaf 0xde1ac3384f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xda1341680d)) (.fork (leaf 0x15e2b45588b) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1b617c2d853) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1e6394718a3)) (.fork (leaf 0xf61cc3583b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1a233c66891)) (.fork (leaf 0x1d61b43582b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x110a1f)) (.fork (leaf 0x14227c48821) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ca354668c5)) (.fork (leaf 0xe61ac31823) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x16224447889) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1b235c6a899)) (.fork (leaf 0x1e61cc31853) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xde19c27847)) (.fork (leaf 0x17e2bc4782f) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1622b448831)) (.fork (leaf 0x1aa1d42e855) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1ea1d432855) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1da374688cd)) (.fork (leaf 0xee1bc34867) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x16e27c4b893) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x10915d) (leaf 0x11f80e))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1ce38c53867)) (.fork (leaf 0x20220430841) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1b635c69893)) (.fork (leaf 0xfa1b42682d) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x12620c09803)) (.fork (leaf 0x1722a453889) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x102159) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e639c728e3)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xf21a432849) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1c631c61883)) (.fork (leaf 0xe619431823) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1da3ac668ad)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1e61d439833) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xb615429843) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1de2c4578a7) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(bitC h 45 0 4 (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(bitC h 43 0 0 (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e62ec59893)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1ee1dc33837) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x129822))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1b22844c889) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x17e2ec5789f)) (.fork (leaf 0xfe17c2b81f) (leaf 0x121892))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1de3ac7186b)) (.fork (leaf 0x15623c45883) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1de1bc3382f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xe214427811) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d62bc558a3) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1722dc54839)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1e63ac71863)) (.fork (leaf 0x10a17b) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e234466851)) (.fork (leaf 0x1d61ac2582b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ce33c638c3)) (.fork (leaf 0xea1a432845) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1fe3bc738af)) (.fork (leaf 0x13625c49883) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1f23646a859)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1348b8))) (.fork (.fork (leaf 0xba15429845) (leaf 0xee1cc2b853)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e22c457891)) (.fork (leaf 0xea1642a815) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x720d419815) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xf21d432835) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1d232462889)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12781e))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ee3cc71873)) (.fork (leaf 0x16e2644b893) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1762cc5589b)) (.fork (leaf 0xfa1742681d) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x2022043f841) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1e6354698c3)) (.fork (leaf 0xe21b42682d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x640a813024043084)) (.fork (leaf 0x16e2bc53827) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ee2fc5b837)) (.fork (leaf 0xf21642b819) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x2023846f8d9)) (.fork (leaf 0xfa1ec3985b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1de37c6784f)) (.fork (leaf 0xf21a433849) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17e2844f89b) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x2023045e8b1)) (.fork (leaf 0xe61ac32863) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x10613f) (leaf 0x1da3ac728cd)) (.fork (leaf 0x19e27c4888f) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ee3646b857)) (.fork (leaf 0x1e61dc3a873) (leaf 0x10960b264))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1622b41882d)) (.fork (leaf 0x1da2f45682d) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 79 [80, 77, 95] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1c237c6789f)) (.fork (leaf 0xfe1dc33857) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xde19c23827) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1b22644b889) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1822fc5789f)) (.fork (leaf 0xfe17c2d81f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1d239c64869)) (.fork (leaf 0x1922a444809) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ea3746a855)) (.fork (leaf 0xfe1bc3384f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xe214427849) (leaf 0xba1540e815)) (.fork (leaf 0x1762b45588b) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1822e45b8a9)) (.fork (leaf 0xf616c2984b) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1e639c718c3)) (.fork (leaf 0x10117b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1a233464851)) (.fork (leaf 0x1d61ec35863) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1662ac51883) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ae33c648c7)) (.fork (leaf 0xea1b434865) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1a228448889) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1c23646a859)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10de14426))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xde1ac2784b)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(bitC h 60 0 0 (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xf21dc39837) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1da3446684d)) (.fork (leaf 0xee1a433827) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16e27c4b817) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xc217c2b84f) (leaf 0xc758723e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ee39c53867)) (.fork (leaf 0x14624c41803) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e636c69893)) (.fork (leaf 0xe21bc3384f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1322240c809)) (.fork (leaf 0x1d22e454889) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1b61742d853) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1d6394718c3)) (.fork (leaf 0xfe1ec3585b) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1d61b435863) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1aa334628c3)) (.fork (leaf 0xe619c31843) (leaf 0x124818))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf61cc31853) (leaf 0x133836))) (.fork (.fork (leaf 0xe615429813) (leaf 0x20230440841)) (.fork (leaf 0x1de2bc5582f) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 89 [90, 91, 121] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x17a2e45a835)) (.fork (leaf 0xf21642b855) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1be35c6789f)) (.fork (leaf 0x1021e43b839) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1de37c688cf)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1b627c4d893) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1021842c851) (leaf 0xced96242))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x19a2b44688b) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021c43786d) (leaf 0x105e04262))) (.fork (.fork (leaf 0xe214426849) (leaf 0x15a29416825)) (.fork (leaf 0x1d62bc5588b) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1822e45a8a9)) (.fork (leaf 0xba16c2681d) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ca38c62865)) (.fork (leaf 0x1021fc3d85f) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfa1b435865) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x4e01c)) (.fork (leaf 0x16e2a4538a3) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0x1ca1a432845) (leaf 0x12689c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023c4778e9)) (.fork (leaf 0x1a62cc49883) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1be3746d85b)) (.fork (leaf 0xfa1d439865) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xd219c32863)) (.fork (leaf 0x1622bc56891) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 90 [92, 94, 26] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3c242218f0a878f03e45c043c5841223944df40f3917a230413a40ab97022ecc07940a9815202ac5c043c39dba3bc21e0c7a915e22afa1dfcf4504323d1a1decaf1158d0e4e7e58392873b2e0415f80f2843b08747ea4393843a3f4a1c8ca45096a2e120a8c5bd02a10e3610d838c871f3dec2a48f7c871b15ec2a0859b0b9508767e7821d1fa10e2e48b8956871320dc41a820486fb266c1be4385906620c4102437f8f522b1a1bec99904090dee5c18861185a21621bcca3914190dd63f68c210fdd0dce47a895486e314345f1850e86d714e45f4853a86d326545188a1086cf2674102436595ae1ea45788abe86c32e141af8be707310d7e1ce8b8486bb20bc5c34349843a192a1a3c2bf05510d1619f833904050d0e2848511017e15141034335970e209c199cb3116310cc65bf808701a90cbe3c487ec865b07ac154432b888210f410341cf83a62e440ef81cf0fdd074e0e981e50fdd0ca64ab8c3512b50c9e5c38c2916410c964b3896104110c8e5148a3317250c264f1830883f707ec4dd830993ce0822183c0fd01fe081a182c959170907ee4db81fb13750bf61d183a9040d0bd6106841b07fe01fa176cff12001095612a8e5485d7095472942e984aa3942173c2551c9d0b9612a8e4c844308846b742e3844235b2170c2211ad50b761108d6885b708846b34227844e358216cc2271abd0b5e1138d5c85ab089c6ad42d1844e356211cc2391a850b2e11c8d40859308e469f42c1847234f215ac2391a75097e12f8ce88567097c67342a784be339214fc25f19c506ce0d98cca8497092c65d429d849632e2128c251195908d61288caa844b32741128235191d0a661128c8a829f2dec0a740ad96f602b202ccb7b00b1015e5bd8056852f2e0405384b301e10a4e3fb8c130fe90a2e1f2820285132e142d38287863e0e5213ac0f31701095672480011c9509165c08b8500920e7403380f284872e04078802b01e902ae38f80ab170508e669b820f1a71089e6aa8d57029b1e3c0a68b82844735145df8d4682fb35c40be8d728443358c10b8d64801733b4005823f04be347c1108cdb19d233e40058d2119fe3422110cd111a1e33445db8cd2801709d4143825f19d608fc66e8255199e092c66082450446089c11c82430442002c7ff8ffd18a1002e0058c5e844308846364243848631da11cc2391909089e1138c948447088c6524245848a32ca143cced19f909d667f8d0c844b089463c820b18f508961128c7c84bf337c1088ce0847f06cc12a8ccc8367097c13a823f046a089464f8ca1193232346478c8918fa06cc63d427584a232ba12fc24b1979095612a8251048a32c212ac24b197d094665380031951092e65a820d196d0916111823f1945088e11382231925089e11c8227190508e6121823918e9090e12182451ffa3fec627424580163172121c22118d508fe11182351921088e11382231901089e11c822718e508e611c823f1ff63fe4626423f8016316a11cc22118d108d6111822518fd088e113822318e1089e11382351ff23fdc625423580163162113c22118cd08961118c6f044a089c7fa8ff3188d089e0058c54844b08846314223844608947fb8ff5189108960058c5684473194110cb7b18c1002e5bb8c5280130024606800a843f0024605800a843b0024604800a84370024603800a843300245fe800a800f00245ef800a800b00145d18006842f00145d08006842300145cf8006800700145ce8006800300045cd8002841f00045cc8002841b00045cb8002841700045ca800284132df45bc8b8e840f2dec5bb8b8c840b2de45be8b8a84072ddc5bd8b8883fb244400341fb921a001a0fbc907000d07c646a800283d3232c00541e78f2a001a0e5c735000d07263958006838f1be400141c18dea000a0dfc6f1000d06f6377800683771bb400341b98dd6001a0dbc6e5000d06d6359800283671ac400141ad800e1abc002419d800e1a9c002419b800e1a94002419980061a8c000419780061a7c000419580061a74000419180061a6c000418f80121a54005418980121a44005418380121a2c00541738d0600220b5c681001105a633f800882cf19e400441658c8a00220b1c63f001105862e2800882bf1304004415d866a00120adc33300090566198800482af0cbc0024155865a00120a9c32b000905161938004827f0c9400241218646001208fc2eb00010476173800082370b94000410985c60002083c2e10001038e16e8008819b0b6c00440c985ae0022063c2d5001103160b380048187059400240c182c6001205fc161000902f60af80048177057400240b982b6001205bc159000902d60ab8004815f047c0004097823a000204ac11b0001021606480048107031c002407d818a001203dc0c3000901e6060800480ef02fc0024075817a0012039c0bb000901c605c800480df02dc002406d80f20002035c077000101a6039800480cf01c4002406580de0012031c06d00090186035800480b701a4002404b80ce0012020c065000900ae031800480530184002402780520002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x13a42608e5b096e39aa260c4c11cf113a67418e8484ab38ac12a42d59c520b52160ce270581131e711829e85cb16ec17284c71c4213a471844c7898e38fa2ddce0d0b7337e42d8cde30b5b37342d5cdbd099b369c16dcd9305a305f46c042b59a520a620bec4bd02fa0b6c1688d491a4e0ad20bec17d1ae912f668982ed99de340211acc8904690ace643823484bf0bb412f82b31fcd097e12f8fee85db0bb425e82b31fc912f612f8fec87a30f447d384bd1f390f461e88fb0897712ec7d284bd1f3512ee1e88fae896312c47d184bd1f3112c61e88fac85d70bac25f8f4285d70efc7a742e985d212fc7a042e9877e3d32173c2e705d212dc73942e989823a02173ce831d190b8617082e7096e39c2173c4c11cfd0b867418e8a85bb0b7417084b71cdd0b862608e7c85bb3a0c74442d785ae0b7425b8e6c85bb130473d42d79d063a1a12ac25505ae13a471c42d7898e391a16ac2eb05aa13a471b42d5898e3912160c2e9058213a471a42c1898e390a14fc2e7053e13a4719429f898e390214ec29d05c209446a682d6853b05f46bc429985320b7416a82c11a950a660be8d76846b0a7c25884bb053a08d414c84cc8b4700fc5bf44b98ef2209c16f4391872212e45c043ff93ca27841ff8308899f18642674415882a2e0a211c20d0142108a2d0c13704611676106808700fd048e10784cb025a048a234c20d014201fa214c267026210a4213403b807611a21f9caeb15e62bc41f9853c8b330834052807e8b2f083421143fd8a8e0ff2177c00105ee132417743d9841e06040a38122801300241ec438b87162e12166c2bd0599163e5c38b2f1631162e2198be9086912be10680a307a607d42574589886e2ed4218458794163064508458585422f2c15240ab815603da065c211019515f642f8b828af7000446d457792aa2e1210fc21f0cf5035606a8b7e829f05340a740ad815202b22b8c00105dd15b610c8a5286530ca45c2456192ba2e122abc9571709154e1078122898708642614551841a01fa06bc0d716fd03460688b7e81a7034c5bf454f841600b219bc005066d0b7e107877284b7096c5c1425d84ba2e0a12cc2591705001e00382de872f0e5c5c2439f873e2e121cac3951709153658f8b868a972c5c5c3454996422e1a298cb1d170d14be58c8b8681e303c45c0452d841a1c02294c7571701149e3ac8b808a431d6c5c042c980121a1a153c54b0a9e2e42128c2c9054e34b46978d251a4633fc5bf81051a1e34546818ced04a10a9e1538cff1a0633b4128451f83d6147615c82aa8a2f0d341a982028a272e1c5aa882f08cd14166d188031b49134e269820281eb03d45c0450384161b5c35d450195d62aea266c4cd19350fa61f48fc489ff0fa47e142a7854e346a25dc4bb198d12c62588cd489fb3e7c2da8fa089f708bc5e0823289f316bc2cf8b9087573ae41d58eba89ef37d44368df689eb3c244f48f0a89e30d3c50544ef9022078c1048005040d13a671782bd1c59139e7018e051bea37dc6f48bdd1bc1139675c89691d75138e42b8b8289c30c7c29e44a7864a129c10444df95e22aea26cc2ff0a8a143226bcb7f01ae2e9406a44d59706029c3198256899f260c58e42c58f5a1ecc10242bd857a0b145c188c517010e6e1cd8b84888716cc221423f84161aea11cc7bf0f6e0812113c98b130e081207ccb8104ea2ed407c4223959e115a110ceb907763aea0d9ca0d186e2822005c223099e0884113824b1aa608e40058ced036633d467f8d06801733fc11f8d091a3a002c69a44cf82fa35f2111cd8f1b1a133c1118d7e899f092c6a782d905c60b2e0be8d7a84970b2c26782a71a3a092c11f8d0a899f34cc1538d191a1e34446988d251776348a153c24b19fe341a128c22519e1092e11281b319ed089615384cf09aa092c12884cd0449135625d8cc8899f12c466b44cd899a2e0464c86db192d133664b80551931131e71d80071c79130673a80051ced12fe25f8b811e7612e479c44bf9e720e4479d44bd9f2a2b647cb43e987d22e1a159cfe1043e3f8a12fcfe900123faa11fc1b319f6097c258823f19b506ce15984bd097606ca25ec4b119b112ee6618b7f0126331225bce690642399a12bc257170512d66fa82851bed12c666880a919a512be045807e88572e1c4c4842a894f239449b434180020d0417b82ee893f2b3c560449d8fe2079c0df8208892f26d461c89bc892307945c841e78fda079c3f8447b813e081a234c1e3033d119e5c38b1718722c7a145c3e1051509861308b82845b021403d822c88af2af46128ac488ab2e1417e820700920d820a2c42d028a10ca221c31f0a6510fe5c284b30877013c1ca41ef83da07bc101442b965a2c82214cbb10461109e1338131046510960a48256884707bc03f44218b061344284441f8992142c20ec5450a8e081a20dc96f12f208220e4cb810eb607243ab441584ae097405b840f84d2081a203c09101a110064f989f904110ffe4058b9287fb04cc1b843f58a8e04cc28643f3863e2e121f8c3150a8a0fbe29e8bc50a6d015602a86dd17090fb618a844d085d0fae05a820686cf267c1b3402f805e2dfa1f4cfbf16663f021f1c7f518221fca1ccc39917090f6651d83d887bf36a46df43dd9bea09b46fb40f781ee2e021ecc8c716dd0f467d4821b1f550f2e5eb82a08793)) (q (ReplayFast.packedGroup 6 0x2b6455f47278e7e267c504472584060a2c18d842c8e47081c20e83010a151c860d08061034906160c0818504051c7e2b38ad9157d062e0c5818d04051c763e084de8e370f747014719872228e451a8b85063e10b238bc6fb09862e4238ac17b03411c3e47b86708e1b26e461789ba8e13263c4c882048e0737d41418df68e03111c2278b908dff0ae415246fd82f60aa237dc3a5074e2e4237cca3114251bde50c8a0a8deb02341348232880f2dfc01e8489080d19fe30a867e8de70eac7568e8f1d2d0b665678ac480171bc416c800b03aa3642005c29d00151bc66a281391a8d13f627e8b8515e23e8211ac23516fd1bbe038806f01a919360c281af0c991bb60bc86c08dd705ec374c5a70af11b9e5bf803101a11b962828d7e8dc70c7c370c5a70a651b7e01885830dbb04dc0d046d58f0220243fa46cf82f21af2202c40507f60342022c045005e153a366ca2108fa161a2dbc5b70b522b1221ec315087a1622365cd25020a348a364cb7f0a8e151420e8307005e170a363c47d08ed1b1618f84a5086d1b0e39f8743040906be35e8031035e0462333ca190ccd1b0602786bc863b15c4355831d170a2bc42bb46bd8062153a35dcb8716ae14c235ccb570c6a10da35bc5a90af11ad60e281c30a751a2656786888d672b5c1bf46b1830e0afc15146af85f21aaa356cb8515e21b642bb46ab863215c2354c41d06d5026604c80808d4f05ec15146a58186081a253c325094d190632089368d470ec410346a1814201fa234c08908d119fe048867e8d3f3dbc7bf469d8282151c1b5469b9bea21dc6fb43498c5a18341a442b38c22087a112ccff044908d6159803f04691a6674b8eac8d2b05b434a41d59b4607546d246979e12114c7854695840e073401b81188adb18cc18f842d17f610e21ffc3ff0ada2e4a349c6370a611a4629b8be70a751a3e7b08f6e8d1b21ec104468b811a1072344cad90ced1a1e046827909f51a166d188111b491a0e31a85308d03372c6e9467f826e08aa33ec0ff170119ee5f485388cf337d443d8df688033c242008f0a8cef04dc287467595ae2af20e5c9bf039626da339c31b0a6519c646f857a8cd30ac4161862c8c4318842a185368ccf23a40dc466584b214ec2a1841d0a8209bc5c8465f86a20d2c101465d83fe0804101465b83e607d410146598136032a328cb850aae30cc182464f8d9e155a326c16d05450f0656b83c08c97368c4048da48c933cb45138f2e8c8f1ea43fa46459cae23a472c462d8a8618b2321c30701a5129e10484a711ca190660789348c7f2e141c884a90aae18f636c8b80822b1c34068410f9a4a348c0878115040d18ee16f82048c733c0478a4081810215422fcc0510bf118be5c28325041223bc2b0462d8a822e42315c2b9170118a66e98de88c4b1b0c312462795ae24c2312cad7078b24c46178932837324bc0dc893683f707ec184870b078914b638c852c8c3f1f04150461d97020ae4078423f840a182411f461b8c6a152a30bc32113b610b2305cac9158904660d18bbd034d045e08c8117172118263dc87b50409181e0bb82028c0b02a405385288c070adc155449d8aee155c0fb849c8c03132c26482028b2f0f942cb45ff8f762bc455d425b970609a404f825a8bfb23842bd45fb8c72152a269c6170a5d134626884d2880f101c5bf45f9806205bc2a745f7863615c22fac2f90ae107360e681d1040d165e05280870b2d17ce5c38b2d0a5d172e1aa835704050bee17c82fb0b8f28644db45c58a86188429e45c396fe035c5d780d28b8318cc0a485328b7f023c06a45bd9dca3bfa2ddcee51df116e675f8ed48b633a4c75444c79d263aba260c4c7098116b66fd8e0e8b5737ec70a44ef9b9e3792274cdcf1bd50b6e16d8dbe82fb05f46cd44cd9b06366a25ec17d1b2912de6c18d9485cb0b942e28efa85cb0b942e18ee685cb0b5c2e08ed685af0a7c2df8ec0853f0a7c2748eaa853f12dc14f82d705ca397a25bc4b71d290a7e25e829f0b76389225ec4950b72384224ac2ed0b6237f2176c2ed0b5a379a176c2ed0b563742176c2db099a370216dc2d105b636aa168c17d05a2365a0bec2b502fa3612016c00f001a082c0278345005901fe1068089040201fa169c80903b613ba02fc2d300bd01762de805c816318ec05842998ce21252112c2251a2a0a6425e8d2a856b089415a82ed1a2d0fa62e383e887a30f442e545f18b8e172a2f7cf771f0d17b67bc8f848bd73ddc7c245e99eb63da22f3cf2905d517967828f1a8bc73c1c78c45e19e0a3c622efcedd1de5177675a8eca8bb73adc76545d99d6e3b322ebc2e71d3d095670d82548bab387412a45d39be6381a2e8cdf11c0d173e6f98e0885c7371c6ed400b801636da16cc00b1b69089616c822519e50b666778d0484bf3f6412f42cb9fb23f72125c24b1b3d0a761258d9c8017092c0058da084a30a746c3424b8b9e0b2c17182d904a2092c6a845cf853a362a2e6c29d1b11097e7ed825e843b3f3410e43e99f7a0fa22e5cfbb07d113fe7dc84fe8b933edc27f43d19f260f422e3cf9107a112ee7c784ba897f3e3425d44b19f1612c2175cf3705d50ba679a82e8877f3ccc1df84bf1e7d0efe1df8f4a8b8b3b8c2e1ced30b833af42dfcea709d312dc74842e79cca0b9a170ce6305c10b7673082dc8983397416b44b785ca) (ReplayFast.packedGroup 6 0x15220f0c1e103fe2e0a424c203025a211a27ec4fd040d211e300841d06e121160cb878a820b2e0408280f4861b0f3c186857090872bc411c8ac690832ba45624561886610c41c883210ac112765c28a39093920fe5c0878f814e1e3a41ecb7f006e170a41dc78709711e2e578878a906f091c12084fa80eb10dc03a842c906b18d42a64333970e2624199408b826e196c045822a905b2e1c4ca854a905704d42a3850e904713d477a46819c06139c27b868090431854115481d8db222dc0f3481b94322842110ceb91d760884351425d97060ae412e80b704ad1b8637085a7102f02e429e48158572095a20ac09b0829203e13582651721202e04d83c6900f28642c34805970a0e7c5d5839a900327144df47ff904e20a410247fd9d72106c75d47fb970a16cc02983948ff32dfc07e87a08fef029c254842c8c8b2e1c3e8424b8c8a092c3f78d988497092c6d847ef9b4636945e88d908fd73b444c68ece8fd305ec28f4159970a0c4421b815906bd0ec64b483b117091cb630c854c83db07b426e872c8fcf024411587e597a608a23f1c03f034d1f860208029034d1f7e50c89368fbb11dc240847917210c3e18785708f472bac5678ac68e8305fc360473d8e7a1d04102479b970a014c256839480ef01dc3cd87a301951f6e5628c2315751f665c084a90485110e22185b3063e1f5e5ff853487970f2c15147d58cb60a82113c8df044e15ea3e9c79d0db73c4478984f51dea16ea1bfcaf106fd015636d805517011f464c485d28efb18642f447559bea09fc6fb473195d60dfa2e9cb2d0bd1173e2e985cf1bea37dc6f68de117ba377a1eac3d5079a2822332ca191312284a2f4cb870a5e30b42a443d9825e0f62175c6651705018628681a50342018420e42dd85d617a2160c2c105b909461288db08c8b092c6d943bf8e623d9a173c3bf1e1a3c8a170c2e10c8a0b9c750474b85c23a72399c2e11d350efe1df873285d33c9c17445b58b6a2bec5c2440f8042103a35acb8703f21d2a357c65b054919ee28b820309a21df2301c66b030e180a296c97f0e0e14b21ebc34b07ae1aba092c1250ea907165758af1170a0c7c2da85328387070c0e2867b0d6918fe252863e8c3f1eec30f46178c6a185a3e7c8e9150204dc30c85088beb132418d85f482df01340b745fd933a17f22ccc20107ca16621a0c4c907c20c6c1a044cd8b9a13323e6c3cd094a0c7c21a45bf8b7e2dfa3e5cb530a911f2659885308f8f136c26e82028f8b209429747b9965a2e1a3d9cf2505d118de31b85488f5f1b643f647ad80a2153a3d3c7a7170d1eae59685488f4f260c598881f0d751e9625684768baf175c2f4416f82de1af216dc3b502d62e42168c2d105b60f7c0ea8d90878f2e0407a8bab078d1e8e0378073045d1e865bf808d09ad1e7e788879d8e663c841df44f1943213c21cecb8100a60e723cdc07b010a08ba03bc07700fa08ba20ac02100322e0c15c8414821f008400f810f16fd0ee651c8a0882d73ae41dc8eba82d305ac0b480f4876b3aec75c83b50f3313945c247979d722fc475d43b992d20ee45c2479582b208b41034557970a28e436c85568a532e0451c85288f27069c5d381a48f23151c0a186908f1f2e0415c80f48f1b05d40bc82028f1708e455d41138c5a0434089841c8f0b05641034079845601e411847839bd237fa15acb7f19fe0ad232cc03703a206a2207c3070cb1099e133840e854f1fec3c087f48203040408182a7060d139e70284e71bbe37a23bfc995146a28223bec317079e17d2311cb83057209ac31180a704b91bde4c486f68bef136c2fb469b8a9e080a212c69b0cf208220f0cb830c6610920eec1dd03c22e423bdc0a30aa11de63988f648a7716a429d47778e921d1c10245c78122024c2e3477588662f9421843eb834a1c841f547738602081a10cc21917251dc602480aa8ec31d84103409381262dfa3b7c003089a081a3b6c04901ed1d9e01c80d28ec704bc1154761800608223afc3b717211d7656b8ac68eb700e410347598e8a2e0233ec7450cfa2dfa3abc89d03451d5609e81770aa51d4e13a807101e11d463a483668e9f1d0c1218145040d1d365c284e51d8507f65c080f50156026c024841c837324dc0dc81fd041114b639f852c8e972d542a54743970203f404e80f48d8f034403b80d283b70f3425286c681c3368c6d281db03c6081a05dc1a10176068a06dc0e101b6162a05ec22b017a08ba39dc6d90a411ce608081031721049e0938737827a154a39ac15d040d1bc617f85068c9305e40d045e7970e2d5458b448d88fa123450842b5844a0ad43658d0e88b328841c88459142113f610b820887d313f41f445d78c92179a258c4fd09610efe32483be8b9b1bc42e644c18c8a130216ec64505b90b8632282e0853b19142eb42518de20a7211ac6f104a105f611a86f102f9092e378824a853f1bc43228235053d0bb6378823505d90b9611a86450de20b9216bc2350de2191416b8ed4897b08d437884bc892b08d437884951c1d0b6e378823505b50b46378823505a10ad6378823505690896378823504490b8e00582e28be313f42f843d189fa0f4225dc4fd097512fe27e84be8bd33d4c2f442e98c920ba2175c6491e560baa399cf531ead1cc67a98f588e5f2dfc07f803701ad1cb60a485528e570ae419647298ace))) (q (q (ReplayFast.packedGroup 6 0x22865c08391146203d4183886d1141228e02a80f8914304fc217489f9432284a44ec3ab1d1d226e240821e8b7316c42dc489993ce1c323e2cb8716621f1204dc09b040d22465a185488d6b07ac35a8b82902b20545c1488f8f0e0b7a408cd911021222e0fc882f0541204625e881091131a5c10388679e1211347854861959e2b1a408c3df0dca0b423b7cf091e161a5c3b7840090132024408820883db04ac0f646d59bea0a0c6fb41bb8256154a0dbc1b703761fc2153c6d5054e069201ac1370fd500be01780348b9317241c947eb8c322cb4284405980aa0162168c86119da0b422dcc7eb0b71177e3f585de87871fac1e1417d99da05f2176cced10c20bb2172c7eb10c233b470f82e4897b33b425e449599da218424a422599da08921efc86107bd0b8e43082e2801721840058dc71bb90876433821c8727219c1c948878fd63b62442c8611b89220e4308dc28a9f1fac76d425b8a1a096c030451b8c3214ba12dc51b04b5010e3dd8acf077900d6021854e805b00d40164881825a154a0f8ca3f0d5904ee09d855282cb21843f58ced03e216e4434816490ff0f746ef487d970e26242f9487b84f62e4243cc6d915e21fc22d5c5ab058121d656c8abc90e72e1c59787c4834316540d04871825e2082218c31b08611cee5c08a390e7521be0ae80c5040d21b604180670f0912760e4849c8f932e1c4c487c890d704dc41048699d461e5c75248679f8e18d47e444e79bde139a432c32508362e142d3834f063e12941cf4863829a18d454f869085070a0c13f820690c336e40fc8dba8e372e0c6f08ded0e35217e2888bc10a19217613384fa90b701941034859811a13ea42bc7791ee5181e3dd850082ff05fc30348558b5a0b5a03fc0a507a601fa21ac435177210da429c2b90549213e09b86f48ed70ae437e47699a4a348c3b58769172509861338260856b33b415a4815814e2052425c7331d6119de2c18676908b080c052842c8f9f0bf413c86fa8f8728644df47738f860b7a26cc2ff09b22f0428846498062192227ec44d13e613f2302c0370082067a2d1c03f007a24d21a1c20706020d0a2cecb7f01fe20f20e9c7730656074c103446d888202742c541d3883a0cda0e3c0a701b907061608dff1c25015e57887db15761efc02b81c717060e143c5899f041a1f0422b8ad908da1cfc0e08b810c3614bc0e9861916fe2cc459681370e42068401886010f9e1424429811b0cb608aa0e9c61916fe2b640e983910952286450841d3959e168c5bf81d3006e00c4300884e83a710f405d859d03a5168e5988a19026e1c840d080310c021f3c34489bd10a61074114807308a6162a2cecb7f175e1cbc326446d95e22aec3df8057038e2e0c3c587c10fb6115c1c2899f16fe083430d8ad9159e199437b8391147204dc5c08721034200c429783330c0218643e7850f10a61074115809d03e61c921dcc3cf0405071e02b878b133e2bc455d87c10bfe115c422859d17021b0c1dc899f170228e450986d915e20cb41e582bd08e611b42948605038e17ec2168321122e257a2cec5ff05722bc455d87c106590ee636183b881bb212c21640578bfe1c7402b8b8101ba0ae419640dd81ba267442a8b8308ae2bc43ed871d159e2b644ce800111be15ec49d8a190b3a2e0c40f83328b3b04dc0d085e90c32168c01a865b0b39215650c8a10909f0ff4326484b97e610ba378c41d0d11168e2d1893480bb01742a5464d865610f4219809d040d190e0f582a88c2f019c07b45d58266151c283459d826e168439081a500f2030420e86f1040d1306096850881bb115c2ff8af115761c743ed805701b9118e0a481228583387c16042d79c3e130216ace1f05a90a7e70f85d484ab387c12a41f19c3e0a7a0b2ce1f05ad058630a81370a0e2ffc28440dd96fe2e044ce800101ba118c232861f0546196c33880310a9e0c8447a80eb02c103765678ad9032a066406e88f5044d03760ca819901ba089a073c65f0d3503765bf899d00020c840f8816516fe04dc39081a100621f54429865b01ce035406e82a882cb186c425816503f2186409b8721034208ac018885283a72dfc05d864282cb186c614884a80af115c56c8af10fb61c7402b8b7f007e04dc0d0406d81262cc44db405795e2115c2ff87db0e3a015c56c806d026e06820b0c45908ca117c216861f03f2186a036cb7f006e00c40b080a9133a201c5bf8031133a0004338832111ea01b407387d482c302a44ce8001083a201c338865b054211b423986170a9218642ce81178c021a22073c46d08e610b2036c6350c3615240fc8619166204dc03c405d9852152202bc71d15e22aec3ed85ff08ae039c36c8a3915b226740008a2108b22844231846508be2dfc23f83cb0c3e0a8c0fc867111be0c8447a8935127a186c216807501de01b405680b300ba1f5401886bd0c9a068c020805681cf26744038b7f0db228e422b8ad915e21f6c2ff871d133a000442788f703e2215c01b8031159e196c19082a1055211b423986630cae039c1998b31103e15245c18617049a0294091820281cf0af45bf8137034a032442980d509f608ac073811302ca186429381170a92074c0b0863510a9215e22b8af10fb62b6438e8137034121560a6853490a702342e38087083a1864428c6010a1d213e36c8af112be24542bd484b8c6a) (ReplayFast.packedGroup 6 0x1eb22c4cdd30e3637bc34043cf879e0c6c2c440cb8882027407e80ca92e318cc21c496f95b22b5c0d2496d970a0c7c25287fb0146197a4b5c4a5063e01d21b7c60f06dd20d641a855a92cb2e1c4c4852e85af378416b4963810e08aa4b0cb811a221b2c25e495f898a107433b492b9d1e24aa4aecb85072e2fbc1af448389062dfa4adcb8706ce14ba05cc0c5017209624acc82f0a95216e08c80bb10b5255e5c38b53105925560fa858492a707e42c24593816a030412c43ef8c020fba159c5930565254632b86631721253e56c85831081253615c865d0549252e0f586fe90ff33fc5bf8b811a221b2c43f49498b061baa4a3c18b0a3d21ee20e83130a79142e09a85470a15194e5c38b2d0a5d097e2bf865304bd08ae09b822a8d4721ec1d684b487770eec351413f873204fc1ca4389871214ba24dc49b073d1bee1e185e087530e8c1d486fa8ebf099c1d9880e896b37d46fb84b50daa09ec1d9875e8df709f437d4945966207ea093c12712830c4c103493f970e209419948a5970e20943d5cb310a5d01de1338077040d1a7e3d58b8686df09f4114436d9eda0e3c34f428186da0dbc069427d850209f410342c79702014c16388a48987040c261453b828214ea03bc08d00ed1e0e6e987830581202e5c080fd101524f60908153100922965c084b3114924ee0ab8266927312a43a749379bfe0b52481c733120524d603c820692673b1c2a745bb9dc216ea498c85509ee21fa497c583125124b64c48b8692572e1475184e50b7124a609b81a4924719e438185de92432e145c087450db2127248fc4790c591c562c181370e29226e44d8989170d23d647a81f08d0f088434382da923b2e1475283ab0a29226e12d856904b6300c2ae8b8302f62e1c44580350a5d18f632d82a08a5318f4294458b8146162a12fc6131135087610e825e91e31d1444f4899813a03da37ccb81116e2e145c087451472155c36c86f88e171b640e4444d8e1622620dcc1cb037226fa224c44d0891190e15b8642893b2e145c088b714721272368c17b079518ee3a58eb08c5f23c43fe4609970a0c9431786d10ca106ee304863a82ef05dc0dd491b850608a20f6c17703d9234e4698b80836f06dc10448c99192154247fc16d11fd245611284b692073ac441dcec71105028605085508893114c22489028fa716f43e9431182ba0c4421747778e8e1ddc304883a91a7028c07b48a191ea19c244bcf031e29077e6d181df1b4921fe6e582ed10aa21fc16b47cf94321f0c60a89bc8df71f3c13b86fa90f737d46fb84b510f5202617e83608bbf234c6d143d99b4620246d2408b802a003404542278332089a170c4cb03e60f6214fc29f05c1095612a82e0853b0a7c14e42cb84aa0a7210ec21d0595153e2a785de910b153c77748838a9e3bb2128c2511109092e125888485ab386416a486f9b5e220a3baca39114115863ba856083e307c45c247e98cd61fa23e8c4410c660f34252809f063e10e235bc7d1170d103e00f840e8c0713140b885830d6d0c360f5860285e30bc418643d789920f5a092c4dd024919c64c786708beb0f3c2fa4771810a21ba016c17900591be60e483248ae3286437c4495970203fc3b8430b861615c216bc49505ad15662ac8f7a903322c440c88968b5737fc2d5489f946a227a489c78909710f7e1ef84e8922328645084445888a130a487c1150e1924362ce832a921712942b648879d8a221a3c2c785086d21b64368307062a1622484c315040d1ab65c28a390d5903be25480ef0859241e042842e920b23944f987c28a2314445de850a9207077410349018e1627e438648ff857e0aaa47ec8e512c224d247dc52f16622e1a478c217044116b62d682d6914b22945c047978f1a0a821dfc3bf1ee516b627e85ac81bb0c8406e474d910e1e5c3a6425b84b623c228acead11a1096e2da8abb0a2a2e0c3e081eb0c6623f409b825b0a2a2e0c3e088fb16fe165c09b860108ae2b64324425b84b62b6422b48fd8b6a0b6247dc807170223e615c832c91e704dc2c986130a1123c62da87bb157523be018820291872864505455b8952230a28ac5b50a2a04dc2ad48ed94721b0c33248eb9e123c2c473c44908a22e420d0c03d0341145632281370a29238e0ee819e917f0444089477d86a21bb22adc77d117d14562da855b0a29237611c8aba82032dfc2a381010429236e70b82d48e031c04217478580ea01a43c248d99b5a220a46bc17508c52116145884491ab196c0dd45158a2a17a430c85068ba72e1c2e948d385a63692468cec3110d20a65c38b31105214ba467c08d0451233650c8586919700fc01e892e919308f411948c59e123c2c444845108920772461c0a3085915662ac8f7c91830f7c6ea48bf85b22b1456c8508828b051413348bb916e1eba27fc1eb0b4113f61ef84ee88670f34195843289633c24785869709f90e4e25884ff072522e674c8eac89fb27e427e48b589de2152456cec3110e3ba2455c2a903f2119a212cb8506220e8c1af40058daa0014212479f9b4636940708211101111ee77e879e886710dc219831108f50b0670982c08e6b10dc03a873484bb029c12e48a98c262e42135c1eb0c1e09ac2d0468b862e15c22adcad9158915662ac855b040d08560698b7f006e1a2c06a42138426085428448a78f621d72452c0a701e1)) (q (ReplayFast.packedGroup 6 0x2e0402c805f0102000426d82f1063617dc10280b90e921d1c10286350c662e1c5c1858b0b52223c3c3872d0272246c2be40b9879e0cac204840b170e02e43a48747040a22542d4888f027208a43b88acf07e62b1a05ccb830572029c21481430172244c29b408180be00945bf8745170201340bd80f10656020435e803101b6170a040c04d01e2017c5bf874517021d24040843d0c9a251c1c8848d170e12bc1ad40f181e201645bf87451702225411385e7170903c63a28b81095e080c32d812481031d145c087490c6a18cc5c38b83095e0d6c36d405f80b2224c4c68b87165a14ba02cc02516fe1d145c0804d0b0613142fa83fd00be0f4c1ac899306060fe402384c101fa0164101405f804a17d42c184c516fe1d145c08035009a223444a817b01020a5414d898500be00841808849008e264c20b86e680bf2e045bf8583098a0ff42fa8307040e170c07c846d006201545d582f900be2e12040c0250b0613141fe8b7f0e8a2e045c380350e9201341958893111a22540bd82b30dd215e45c285b50b4a166c0b088e917c60c040238307128e0844236808f0b86121451084590b4609bc1b383251706262c153405f829a259a02cc0310b85009630d84c50aca00d43a280f10e920134012810902c100965c383fd17022dfc01283fd17020f4c1ac805e804b05845f1830100b2011c4a38025051e0274040402596fe0c1c10385c308da009422c835b8406083c1b3435986020fdc4a3430396fe1b9c06a80fd1091017e2028403004a1304101405987fa2dfc5c08be306020c0c0238307013a170c07c83c7004a01641ac805f06b5186e44a861b0e8a2e045bf8895044e179c5c2461b8c360d342f38b848c371d145c084af0406224c5c3820f0ea22cb429745e795e221822d4c777133a21ca2c5c09116fd03c63a28b8109520f341a78b8506ae0d540268583098a010c23683fd10920cac2c5404d8cfa20f2023c3fd132d00d601a8989170d00d607880470c06160c26285a911261a743a28b7f17020afc47f8b870c3625941f8803505c207d418381090099108603c895e808f24b43358b7f0e8a2e0414a80f1098a16a434e804701e2131444983f10c6a119a023c30701f2011c10387430722206a17cc20309a22202078c0f1170e1d145c088ff13121ad2163c2f9084103c63358893170e1d145c0829b052a223444a85e71312144c5c180a7058e2e140a6881b072203c402a814b12cd179e5c0892d0bcd194e5c389890ca5179e2f3854b0c6a20524b3caf10fd90a4e40182928ff72e14259831f0ff5193e5c289670c9d1aa626286a8935b26e404980d0935707e42a547cb96a61f2c614854a9353196c15449a783f2269644982a89297252c5e6872a932f081c20e8996908b18cc422432f8db22be4197415d82aa057428349a3947219924bac58307f9251e5bf830712ea081a2fdc5fb06ce2e1a45fcb870e121f122e0c31f0b810a2645f82888deb07ac37a456d863e15b2464c82b17c2142a33cc3dd0cf22e0a267c4cf170d08fe10286d3047d18ae02a86d90c5603c2128c2511b46092c11a8d7f179e3692249ca1d092506ee10088c8832306440dd488f8322223a340c0110d01227e4bf889e8ae325fc2b848f1970e153461e852e8e832c845c342ef86720bba065c08f019517e61a885f88e1f263c387422786a61d020cac195044d15ee4ce857a8f971f2c5c346a5803a0064070460b8046007c070456d8c6610ba235cae10c15098e474825a828b0514131414988d615b43a28149069e2e1451c8665170d15b65bf8b8102920d5423a8597128d11ae36881488847143c35281a4829311d4211814908d62bc455d87c1079511ae5c2834b06a21e343ea438786960d4432e834b0cbe1e34231422395ae1ea455f414984461eec211846b08e2140431989a306961e4418f865f134a05242da83870d222afc56c8ad7025a269c478856d0e69269e5c080a70c39269632f834f0f760d4430085010b81268e5c285fe8adb1e3439044238b2e2dfa111c7bb08d611c41118abb0bfe115c30385b5170a2b641a8860117fe18cc18f8b87014a14d421684390ada050c4ca89a3065628644788b81084604dc049870d092e18644748506934723c424a8b7e92b30e7c02583948fb32e0405387d8911f0e1444746db92b22e1a174c6db05d10e261c48b868ebb2bc43ae49a180c6069a4cdc61505f225ca4ccc53d178e14e2368c66b0da1265e18085108d4b1c843524993811e107442f498b8272223a45fc34f1709044e08988bf021610724a4c4c50cd60d3c4a448f192fe23c2138c30704e21ce20d9c745147206ca4c3c1370dba2f240cf498581121dea3d6cb850b66014c3d687fa93030e442528a0884c309845c147b1965a2592177c31905dd0a265c284a5051119d63d88674885307ac214497d872212a4506497b959e115a40bc8170a6512865c08103094203d24bccaeb0d6521ee43d82068dc30c7c370403996fe00e407f80d286ff2b5c1bf49778e06038229dc207083a14ea1b9ca3106e51e76789879c809b2e04101804d01f1203e1d6880e81772dfc05d83070b8525d604780d4889311442244899970203f444c440f81120352139c0a30aa109be207826f04e62e420ddc789037501de1338077026208c24b9c13708411eb65f583968567122c1594681830a) (q (ReplayFast.packedGroup 6 0x366443b493b904a2e1a462cde1118a2e0a498c8d10e95247e4c189448de718ec37945c19d2e1702462c8c11189247646083de9093374c424414b8c66052a2e0c73d0b81246e5c2831f09661eb247fc8ff006e2dfa47fc8ff00ca01045c080a701ed23fe0d3819f0b062bc43e088f795b22afa475c20302fe1b7a3afc5b50b4e1d7a463cad90b06115a3f7c41d0fdd20764c48b228b5b2e0c6f083dd0b591bce41d86f310391e0e1ee8782918b37a4457c3dd038122966e5888483f725fc0fd488f89ea3bd477e443986560f3421c443b970a169c21d475f8f762aea27bc4f71b9616222e6ce970b99196602a875e82e305c432c47cb81261f2a263c41d040e0c544cc43d39d32131a1dcc3d3077109861548bcd0549026e5c1809b04c11e662c18720844308843cc48278a8e209a2fbc2b50bee35fa413c1430a69071e18f86330966071a3f5cd91104d170641d881d10d23ab214dc39b17da0e5a14bcb81095a1252078c0f10405090e5c080a704850a565bf892d1292286414a8587115d0a56447892d114a2e1c4a48a190e6e03e45bf829b12c614bc14a85c109a2282c3a282968b8304dc2c185c10fd50a5e5c0804f052d223e4a4888f170d22be5c084b30929223e4478b811312201a447c17b0a3d170630c8b2d0b4224ec33b43a1863e169c2628873111e10742e083a1170e252445743a1970212cc02480a7074122be4c488068b830c7c2d384c50b8221cc447841d069e145c0528b87115e262440348b591b6212a457cb8109660ae412148a98e862dfa447c949111e1d445bf488f970e2624403488d87221294508486f8c1e22a23f7c4c510bd0ad615a88d910de1fbc25b488790aa038427e488587be0704160888387ba216a43bc1d511b121d60ea84fc8c8705b432147e78c2a1f9a439c5a713311d7e02987ec88770c7c259843a876f1d7c1db8266901f236c35e475f901e1d7a21dcb850a2e10ec101485b9bbe13f2426c39109522822424cde9126d20b64c4891085f32e043a282f8844b089446c886f0fde2452413c7e11b3221bc2fb8d7f1229208626688c10a0a35fa2d2c2e30b490b1e41382c682fb1f840be481d9d92220a3a5cec91109153e764854e8a9b1d2c2a6473d8e963aca399c7330a9917363998eb285ab380416a42c19c020b02128c2511bad13a61288dd880170944005424b8496375a168c2d109d113361688dd4856b0ad42664463856a1732112c225099908fe3c684628143003405041998e7a08fa0c8c19903211c9e1a7897a86770cec39344db8cd6136a3d8c7b1170d0cfe0fc89a481e30cfc078405d80ba2e1a40ac3e50ef50be617c8b8090232e1457885568b4b173c2d2825490171ea456b8abc8fe32e0c6f083dd0ba11f8611285cc8f6b2e0c6f083dd0851052e0a5844289ef2e0c6ef84f708510cbe18380d883b318643a041d7918a075c0ec88ea85db1ed445b832e85af0bb416b47cb944e035216bc93105ad031606282308f4b266c36f82028c6318c4211478f97062e0405382b904ba1d3a318c1570a110b2631882c88eef008400c8267011a07ac27d452d8ffe14b23a8cb810572202a3a6c74513451d1e5bf8021003e0c1c2e147379126282a207c40f16fd0c3e262835505e60c3a396c91d0e9a234235dc1f903d61aec5c140ab81222082025c04b00ce02aa2d8c8d1110e21a42d8472788fe1e9232ec2f70a1114de0a185470a6d118e32e846304051ba633582a08d8f1f1c371426d90ee09b45c140a18cba028235ecea5170a15342ee889d0e651ac634b886708a91a061d7880e850f2e1425282868cfb02044a6464d8cd61ac230dc15504b5185e0bd83ca8bef364428284b88b4b162446d459b8b3616945c845e794721c9a0d1c0290082068a277c81109dd176e3dd8aeb158d0e8630b83a08acb2b642b284568bb31cd429e45a98f6e2b1a2d1c3130a8a26622c5c45901a915362ec85db10d23ac2294cb85147223dc2bb44b7856a12da290c0fd013a03ea28ac12102aa10da25ccd9911b1097612e8b828253132c09442df937e28744d642c7841e12e416f820302720b1a26dc17b11161fa45c144d3855a0aec5c844c18902247a225c44b12e112760f582a4891b2e04254878e890b034c363885a887b1fc442687f2886725fc4df44299bda380a20bc9590e69105645788c71725102e40888b488132e1475184e50a291016417854c87fb2b3c56343f98f962e1a1fbc41517050f3e2af887486e7186403c435b970a3a9411085dc86b304dc3904325894a10ca185c6350e590c0e2da8aba834304dc0d04301964e2d1429842f9970a1b6424e412982521cda178c2f306150b163f0836100d2268209dc129027506de40e81b6839302a40538b81116e1d1429441bd839214840de820885671194510858684df18cc392416196fe006400e803710b620f2092c65b054103e630c89890a5d03c6019868081b726744cf82c5157902e61b98b84810305e41e5405f946201664bf8910809b0af445882a2804b00945c3804d17062d5c449882c809b2e1c012804d112601645c28745132a28c45c08b7f091a017c59688f080bf160c26283fd128e008402384d280b31d145bf84c5004a2e1c5c082b910160164026889300be2cb4478405f8b4e25d4319887a80b300944498956804b0134449888d112a00943a287470e92) (ReplayFast.packedGroup 6 0x14dc3d281ff0bce0dfc5678843133a1b340b0808f03a500be5c082b9014e12840f08103098a25d401780250b3a243421880310e8e170c0e9886d0eea0f52017c4c505a2029c15c817b0c6601fc35386fd0cc215d42b485f5047e00bc17582370196131a081caf1159e2cbc02185a910c21bf43df81f912b5038e1d08876817702ec0718877038e2e0420c8b8681c72e145c38056813f1e44099885b0c01023e319807f013e023c22086e7086102ee43b863300fe0adc4478b8515e209243dd80430d66072449081ff05a213142c1817b004a16744ba8819121a10c401887470eae170c05d83430d92038c08183150c1a093a124c88f10ee18cc4a58b810d5a0c8430b85690ade0924299424f8b362662124c24f04921bf2447c3a110ef2e0c5c3881f0665216e46386488e172e0451c870a89c3169c27041fb943207ea261c3ad09851eae4ac887a88f73bd41e4847a8bcb225c44785e48c5713dc45a44199312233213bc2770aa90fee5c389890f5505fe50c836881430fec20c80a0827713440bf813a877f22b41df885481bb18ac06e4009969a0022346cb87165e1a345c387ff12b5002e128800a89d313a400547d990ee13a2347c91d058322bc42d82c0877f1ff44b886d4838b1a3c3d983bf0bae07122f7c7b30c72173c3ec85ee8e0718e438143e99d462e1445c83e88e07175c3d985ec8d431944350838f0e0520a64148b868f170f4c4a2475b918a22b23a5c89b072d153e3a588230a9d17b642b85ed0e050ca675183288e071724249875a8bdf0f4c4a28efc874f2e142cf83a7073d16be15e88b705490e9647a8238817302e43c541c59efe17bc1d281c487d31394498439389ca1c0a15ac4e5115907161c983e90439063e6e582b483132bac0e24183831e06240c142c98b5e0aec1644681802e05d434046f388c61bcc2fb48778fd61f8443b43a59f060e92249cf8107490a6614c84928e7b3a6439e43939f120e4a2e4cf890b910fa67c483e88ba324cc2e8454f8a9e17421e1c3c30ba1178649985e08bc724cc2f1474b8a9e178a273c8c109cd16c62d8874a914b16c4775470391a23baa15ac703056921d638188a48097012c5c243f787ee2e1a32ec5830cb9208643a84ee83ff07fc46b429b85362e12050c01501411c0e0be882088731e3431e440b921210e2087cdcb021e1c0c20544919b4636940ef849086030c045c3409b8032026a38dcb871662207c38d443d900610f2414c991105105f60be85f6908b0c7c252884482ef13740a381f302ed240e053826e80cb1e34022405b80ca016a375c583098a1baa47ccef5079218e2452c1d5114915563fe855491ef0c7c4ac43838706074a462c8c50d311f565c084ad063e18cc1ef80a7104e10e21b6cf6d071e17ac1b6468d8f6e244a1bec7b706f909b6136868c89b3165426c455592e209f416d4553825e07cc2a944bb8cd605b425d83550aa9016e02d81188aab0d5c3ea41578b1a142428781570aaa081a1cdcb8506320ce41cd41a782da069a028cb850b6601441a88286915316043f747ad8cbe04fa3a9cb851702014c3d6875312810996132823081b72b5c06d47d79dfa25c4456479b862e1e6a210c137084107162da87d70389224629a8bff0a65221e032819e910b16d41f9843f0c010e663e087bb11f1012e5c0804900960e6233dc4af0cf50fde592889081372e0c15c81eb003e00841fb8bc70135197656c84568a5707d432d86010cb9148e291852b0a1d1f666e5869710ce1f6444348839b9617dc6e98d911afe12dc44247d993021d543b746e5847e004c42242d5926e220c16a432986523ba21efcb8105721f621b6cf5d071e0db215ac88511520f7c37282b491ab166c2bc48a9915e22166ef8de91706070449188848bef118c2fb41d383a6081a2c7cb87133a163a38dcb8716ae2352196c4e90e350ade49f88a9056e05b4196443184060ee421848d98472140246ac9830a6122a65c38b83103e0cca25dc66b0c0512ae7708902859312ac33182c887a3082c2cc860086db3d847c0836d07a212ec1a4821c8f432e1c5ab872c83a70c540e9472d8f422e1a194c72d0651227e56b84568f43265402e43f9970e26541fc47798d86227a3adc3490439148615f8520897f034c3d0875a874b3e2425f4377874a121c1bb475d9dc222b2379c1d50971066e77e819b115905f60ea817c8d430e3c2f646519ec21942173cf1105cd17b63bc85ec8ca31de47ba45e59e063c5a2e8cf010bc9173e7808f1685c70b8c2e8400b8016173a2f8c2e30b9d17267d985f087a33ecc1e843499f6617220c1c1830691037632880dc8d03003c46a44cd8b0623da245c7a90eb90ede3a288a8832f1a041db4191832e0642168c65509150ad615a82d0860b1bcc18242b5856a13321edc3db0d41026604c82028c231634287417d82fa23622bfc3c30bc50ca67478328891715fc308848b043d148625980530a411fc600587f092073a3c5c28ea309ca240a204ccff12c10ca674b8408860b3a8c5c2863b12cd03761948305072203724c6c70904b520663dd8818931717d410149858ab618021f3c3e70bd11cb674c8ead0e5926066fb826d1be91ff601180210441066e0cd819d0ff925c600c801b0441259e272883a92af12f4462494d89661d644c0494786ce282a1efc3df115d25162d88ee890ef))))) (q (q (q (ReplayFast.packedGroup 6 0x1fc11f80830cbe01920ccc043004a19ac44f419397021d0c04e82b10e01064645c878b113a22b2082c3d70efa04120c1c989170d008e5c3802303061efc3db836683070094021866b170a2bc455d4023970e008c40f88fa826712a40ff89028047008c0218025170e19ac02b8b8481c336443f882cb0bba0382038c633062a10bc30d8998804700940218b8716622e0c3358b850782198c32b88a100e21f043df82390ffe1c1c29889cf13b61c340f88023170203f42464071970a0094021866b15e22aea011cb830c662e0424680710572029c01181330286164c0d282590b1a09c2038c63317020f7c05384a9081501be229842f00e201bc06c410587b608fa071c6fb1076038a081cad915ae1922021cb8700862e0c40f83328087010c5c389890f89010e0128043020a085c5c381030322060c04083cb02ea0a2c59884a51312052419a8477090211e418f8633108a132421a896b00021a2c17888ed11d20bec10387cf012600dc4ac845101ae044427c4191970207ac37f4183970e009402189950206043608683350ef105fe310810b172104165c381051706207c199410b8b3e15041b54105970e26243e28b871312009408283cb02ea02043e08617170e042c021828b094a2cc40a48501063e18cc4228075086e132448289010a6e0bc43b04105970e26543e28b8702162cc40fd800307f2010c0128995066a04343bc8751083a2e0415c84ad1292286415b83cb0f821bfc33e81f90632132418087c90c661a444cc8863169e091c2da861d020a2afc02a865915922b4c3f981e9037e0c8c1ff410d94322e1c598867111be1cb44e584328217010c08180248087010c5c3881f0665010e5c181eb17060094021817f02162e1415b861f17062bc445d814d021a2e1408582b715e2187c17c417f97021474254817502f20a2c319878e821b0ae426a410b970a2e0c30f8af10c2e2aea021cb8300862e0437f851d02f62e142ff404397062e1c08582b7170a2bc436c80250c3e16bc0f38a3f0c121c4c108864f0086185c1e5808110a62afc394852707161d9448f883d08fa170c2078193108d042e5c38825166223c2021caf10086185c24f41038292076a012cb87004a26243e240598f820aa2012cb87004a01640818b81021a042c4c48b31007a12cc2f4852f00ba2e0c0fc84570c6a029c41f81c704ba0c1c1f6892505bd042e0818b81170e2cc44c4810a82c31bec2e080e38bae18e4071410d80b22e1c5c2805702062e045c38b311312042e19985e903f21dac5c14103970e262440340e18fd6245477a832d11b6212c41d83c301c2175c071c7b300bd038677a86390b9e1a5c4338efd01c21d6a02fcf6d071e17b202ccb8701c6017c012899516621cb422b805914322494400405f80be2e1c38d8b83132a2cc41fc841917021d443b5810303f21a4a02fc05f1709040e26285a7010612541c8891081c7101c01240dd814e1282065c8e90395030e2968204813f3bd477086390b9e1f5c2584025804a2e1c4128332811f2e0415c84b3060e07f2012c025170e262459880c3011e3bd47058ee11d1e3c7415b8d91013e2e1c4c480c31432161c4a58b80813f25ec4618911100e3d741c88b811a2220fc15c80a70fd61f6407f80fd09d2156416580cb013e14041fd87c1134d027e7b686330ada241448083d90c5e202c6bf891509ce236c39980571d4a212c41d83c30bae17b43d986391112027c0a182010bd2095a065cb87170a015a061cb83170e207c1fd40bb9dc218e42e7819b080102864b787e30789023e1fc8025005e3a945c2897f09ea382c7708e8f1e3a0adc6c88f6d170e1c6c5988b830fe21134165808f0e362e0c5c3802f170a169c4bf882d100e0e443a884c5092a18cc041408f92f6201c7ae85f7170234443a8838f065a1b2c31788db0bba212c41d857f0bae17b43d98897115a1a6467f85df12ad01f62c181370c6219da012c025170e01f44ca87c480fb00941fc8025170e265403e8807004a2e1c0618b810b3a00945c3897b011e0ae43a8841d0dee0ccc0fc833f0f8205e405d83cf0c02022405080a508d2034417a84030326141a05dc59d157618cc05d40c382fe2e1205dc5b50105023e3d38b8281071e4443d407d804a2e1c4ca808f02f602ec30b86610caa161c36680c300fa26542c3877f0e7e20441d28917077901f650f8a170b4e1b642c184c5132a0dfc578816100ba18d45a2879110f616fc03e8083021a042c0898183172221cc431821b070210540e7838c8187023c1d08b848177023c4a58b80811f2e0c01287a0805f28c450c897f1421009615b802f017621dc0478b870c0e0a540658b8102f62e144a780250572072457c882500fe25e43dd85db01c6037410781910f1204e43cc8649034a134416383b906e20c2c061832b0e9e158448b897c81c7140c4938989141503765c281c915f217ec1b38947109a245c06e40cb970a2be43a286d905da0de42f385570a5224640cc40bb817621dc5c080cb170a2e1c4a58056819702ec43b81c7170102ee20c8b86811f00bc56787a30f6e1efc5c3868d165e0d9c2fe858f11c215245468839150900be017808f10ee2e1c0e384191701023e5c28b8700ad00be05d88770c6601fc5c380e3170a00bc43b8b8701c62e140bd863300fe1ab4408837f064225a426281ff0b06) (ReplayFast.packedGroup 6 0x1c8418d83e1061e081c108807510ca18fa073c583098a2dfc0b883f10a7503265bf817b00820a840fa82a30c8a160c262857904be04dc0628b570c6a039c30c86770916150c28c88eb034a01f41f080c900ea12642cd40e7985a262429740c5985a2dfc0bd8041000e05dc26e8681029a039c0f9812b15e2031401b84210c32083c026861f0fda1b5c384852e81cf2bc40f98acf0c3e2b1a062c17b0b061c540d487a9100601743fa404182f62dfc0038c2d0ac615bc4968645026e01040f981770d02053402e80e70e2a06a43d48292808319ac416839108322d545bf892d0ade15a432a866116ae30b431a8041006e00c406b8203063614f42a08193083901065aa8b7f000e19ac09b882d072210645c0892d0ade158c2b485750caa19840bd8b57185a18d438a81a9018a2dfc18d86730a7a05342a285410226064c20e81cd0082078c57880f30c8d031606281f5010e08ac28d40e7806e108428d40d7800e07d4043822b0a350316101869b02de015457887a90879026632d80988187157c2ae836a817f007c00d8c2d0c8a26244af851a811f07cc4384089930219e4253407f8f3a11ec2dd407b86ae0d5432d85cb0516021c3bd40718e1217ca037c5cd008e0f0c2eb85ef00bd01b601b888701a5019604680fd01a9017615e88b104c1016e05f80c480b302dc348404591720112023c30510d220ea022c931113a16c2021c31100e1009637d8702804724e45c04007804a001c0218b870cd614043db87bf15d620a402e870911b20c9c54e8670800f00940218b870cd6008c18f84a50332001c2da8045099220a446e804700ba263c12d881f118e13b45c186490dc901160128043000e16d45c380451706207c02e404580b6010c012802303fe0194012802300b6129418f8b8700da0094011805b052e011402c406d886a26240cc80370046001c2cf8045004a010c5c386630cae19ac12d88e90f9e239c08880d301ae120c036405b8086009402d8b83000e2e1c2da881f00bb2e1c335882911ba263c47d405b800e16d402180250cd601145c38b310332008c252831f0cc6195c31981ff0a6e016c22e898907c20f94145878d0062045408c870d0892011c037856d083a1a44123824d05521f1202dc043004a19ac3198023063e14dc0cc80070b6a12945c3805d004a010c32b866300460c7c25280070b3e18cc29b805b008a016202ec075086a081c30d8991131e237202dcb81091a029c183844b0e7101665c389830219011e5c3882911ba011c4ed8670808f2e1c55d805d0f7e0df2003c05b000e2e0c5c3881f0665001e02180250cd6008c18f85c5008e18cc0ff89990a66016401280430cae198c0898541004600dc0228b871662260c06980d708ba11e4260809303ba134c38680070482242a02cc0650c66129418f842d014a091c126838712b22bc402c406588de0f841f28065051501662ff80591575011e023805b804a010c2658bff099201145c38b310332008c252831f118e01ec22e898907ca0a2c1f387c511f601743c68031170607e431a811500b60aa429a870d049a0fb4242407b970e231c03d802509962ffc26480450332008c252831f170e18cc29a814d00b62114216820b02f21924123824d02720aa44128773117d01ee5c1881f0665016e5c38b31130623c402e89cf13b61c34338809307a21ffa023c043004a2e1c5988023094a0c7c3318657008e016c5c1881f0e36262434188170a7a21ec2a0819280b70c7c31985a3133214dc0474047808600945c38b310046129418f86630cae011c02d845d13120f841f28089170601fc40f86830dde14f4217811300f6035202dc025170e011c011831f094a016c5c1881f00fe25ac31a87c8811300940228b871662008c252831f0c6608fc041803100de243a03fcb83170e207c011831f083a14f431a87c880b718cc29b85d8808f010c0128023063e198c32b87a717062664089802500861e9c5c18b8713060cd40228b31105201744e789d713b61c3433880930f96081406a8599137e082c369845d08c223a418e823e808b06640128023008619ac1eb8045008e16d402d40478332011401b8023004a010c335847d094a0f5c18f80470996016c57889590cbe022406c802b00ce0e5a023c045006e00640128043170e11f401184a5079a2cc418f86630cae066c5c1881f008e18d435c853d0826044c06c4047830614c2022c025008619ac01184a5079a25ec0cc831f034616d407381a3004a010c3358023079a25ec0228525118e01fc06186c4808b068c2da8025008619ac23e802312f606640228b8311361c6c5f1840d0f9a2b1456c86ef008d039e5c0877d020a2e0c44d871b17c611b4073804715b22b12022c7d10089068e0128b8700460f34598831f03462e043ea877d1706207c38d81c7106a18020e3c025170e008c25283cd03462e043ea8b830e3611b420e881f063e14f431a87c8834700940218b870cd6008c25283cd12f62cc418f88c700fe068c18f8633104e0c920d1cb83103e207435c80c3882210342ea832a80ff008c0128b8707ae260c3d3833500ba2e0c4ed807f047e065410580c281cf14944c2405b806e11f44638abb0f82016c39081a301b204b404480e6837f02d409e88ef023101161eb831f0c6601fc11f8537070e1e3436780450705066e1eb863303fe)) (q (ReplayFast.packedGroup 6 0xcf41a9834d0742131437086e309c205342a280750406062c04a89890832286428d8b81010a2234118805d060e21ec00180490f32257407b83bb015219041bd88e504d901d65aa8041170a18d45ab84c509c215143708b7f000e014418f8419170212cc1838b81010e028c46984fb085e01243b840718d6e01045c28c2d03ea07cc28b806080d730b435b8041170a145c030cb7f0aca202c09b86490c02080c08485091312146a028c051185a2624596852e80a32dfc003805103ea30b44b189890a3501460358b55018a01c40208b8516ae129418f8635016a18d45aa8b5700820314028806b16fe001c5c2831f094a01d4216807100c230b412980ad016602c40a882cf029e083c0078017099602540f9809701ce2e1418f80750b6a0fcc43d84170aca115c56b835881cf2aec3dd87bf0c3e26a43848663059a146c0638230816b062455d87a90f8204dc0738bff0e6a1a0432f82c480d72d545bf863516ae01045c2831f094a03142168071185a151c09a806b01ce04f432f80ed016a1ea43e0865d125103b655d85b507e60e542648601004e202c0df40e796fe0c7c29a86910312180455d820b0f521edc32484eb131901ae0038135041a07d40358233017a02dc28d898f03122372028cb850886051c0a085b3094a0c7c028865f082d03165bf8b5707ce2cc431a80410c320f841f28b85094a0c7c0628071101503163c6813701ae11c432e82c50c92107442840af8f1a0682038c66b16ae18d40208b85094a2d542d384c50dc20d3c18f853d082e0f9c598861905121b8c05f895910f62dfc2bc84f301ad01860208b8516ae03140308635063e1294057842d01da0a1c2da828916fe01c407a8aba80e301045ab80c500c218d45c2831f094a02bc21680ed050e16d4144815900ea2aec3d487c101ce01045ab80610c6a2e1418f84a5015e10b40768289018a0a1c2da8abb0f761ea43e080ef0552196c3fb87b70f7e30b4038889b0e12047428d811281cf081c09b82c4815f18d45ab8b5500822e1418f80e7015e0434007813d0d8e0412086cb7f00822e145ab83e10c6a0c7c0738203018a10ec07a843f0b6a2aea057cb5707c201040628635170a0c7c0738b7f021a2d5c0308b550082031431a83e70c322cc40978105001e2e1418f80e7094a169c14486c7100a256407680af0f2a10ba086c203087610fc2da80f5157504165ab83e7165a2cc431a8041170a0c7c073800f0c0218642528b7f01d704bc22b868915b22b5c2a280d708461f0404b81891575035e04e88ce818b018431a8b5716aa01045c2831f01ce2dfc1a8865f018a1c9c2b28601025a035c22d83e70c32143c2a283070429035e5c2831f01ce03140778b85069e0c7c073865f06960d442b2845715ae180409680d70b6a1d7c55d87c11351035e5c2831f0a7a14cc06b8097034903165c2865f06a204f42a386010d2101860208b85018a18d45ab8b55063e039c32f8351022a04145bf87270aca115c56b8601025a01843af853d0a66151404b8307034a035c22d821481af2e1425287350f0a012414d4061863e039c32f812d06a218041a584a501ae1e34030863d0aa611bc28a83ea818b04545bf8041170a0c7c062843f01ea16d455d40c596ae010431a8b85063e039c3008b57008204545c284a5063e2dfc31a80c50b6a047c30c8abb0f521f04596813701ae0b1420e865d0a1d03160828b5516fe01045c28b57094a0c7c31a8395100a256429e853302b6105c0628207051603ac04a80af085e04341f3411f8b6a04546168abb0f7e1edc4ad4115820a18d45ab8b5500822e1418f80e716fe12942d3834f0512201421f89590f8e1b1c29e815b082e0314103828b01d60254057842f07ce043630c8b310459041631a8b5716aa01045c2831f01ce04142d386e1069e10fc3e341058c6a01045ab8b85063e039c08a810d020904562a3863500822d5c5c2831f01ce2dfc61689890a36044c26586010cbe03d40888aba822719744154111970a0c7c442410d80822e143be8b7e820b2d542a38041170a18d4300869107e604f4101800111ba26442e94051970a0c7c02883ee81eb1f0436040e787ca156a04ec073120d00e67478363007102165c084b3000e023403a8899013a047c04240d7970212cc003808d00ea226404e83e1010b013c217865b010a13ea064cb85009225641af85b500c601a41118119026e1f0438f819e804b2e042598ef5040e222436a8899013a07040278725060a3c7401240c5970a2e0425982450e86081a05fc097004e0a2a04cc24b0b1210a44bb84b880f70894424404d806e07440d3404180822d5c02b404195e2013420c8b7f0c8a01ec4c4858316ae010405f817b185a18d404c8b810636160c262817b011a03f404e858b01ea10b421782b10236047c223844f11e6235204cc099026e0bcc10387210d6502664c489730a3501ee5bf80c5185a01ec47586b280f726245bf80d6809b2d5406280410c6a01345bf813702f60d5c1aa856b00f60a2c0928099170222cc07387bb15e2160c5bf87af10f20534354803703c606a2026cb7f1292160c262804102f6180c2bc85b501921eec02681f5010e0f9413982f8809b02fc02080c90c06160c5bf817b009a13142bc85b5026e1eec1538b57018a18d408280410192160c0bd84c50af216d4453410591d6) (ReplayFast.packedGroup 6 0x136c5c341598e9a2e1a0a8c70f170d053e4768b8680af015c5c341478dee2e1a0a0c665170d04f62bd8b8682731bdc5c3412f8e122e1a096c37b170d04ae1b48b86824b0e145c3411f90622e1a08ec833170d046e4c48b86822b2dfc00381f512c5044e179841e821b185439141058bc6175c44b87b300bd03f6770854f0bca1f4c0e240f7839a069a07ac037130d03be34e882b15b216da00cc019003a1152076cb81060e12cc1ce40eb96fe1f043d481a081cf001c5bf40db81b62e02070c0ff0ecd037e2de82e881b703fc3b640cb970e2624065817b170e1b445c180110cd6222c2a540cb9292037c5c088b70e8a038407380df1702032c5c288b70e8a1c2c39d81ad01b5039e5c08b850db228e42ab857703ee06f2070caf11709037e5c380df0fd22e0c00886da81bf26245c340dd970a169c47b40db916e2bc43dd81b68197032c5c340d7970e032e065830d1705032e4c4805880cf2e0468886cb02f9018e031806701b1031615e88b1135102c60438814813f23e404f408b970a13947518e8f1dea212c2f085d1079212aa03ecb7f01ae36946d181d50a0a0314169860b044202c4045807d03be35fc40681e510261a9406d8b87131201f450c8da51b460314169808b026e1a9406e808708ae231c08180ca81bb2e1c0088989018d036e50c8007026e1f9c770826b03d62e1c4c48f5d08ae015c46381031d4a036c22b8ad3170e26240f5850107ee0e6430f8b81004a002410c895081b7032c04389630b32186428d8f1d0dee00940e588931a2224947058e8f01c1035e5c389891b4a368c06282d3011604dc03e86a51432035c0438457118e040c06540d7970e26245c18011018d032e20e860106e2143c28686190195031e00380a30a92186411540c5970e262400381370dea2e0c00880b581460dcc2a440b389f608a430c81f90a6102c650c80b1170e260c342864b061201f40038da51b46203440980b30d7626ec4df809311d208ac27d860f0c26239446f82090f3e1c1411c8549016a151403e85e915762e0c5788b8506260b24248819708f20cdc0af80d4816b2d144168abd15a60c8a059c619011604dc05980b5170e186405886850c960c2400388e9092e024c11580a2816b14245ff8506816701f456c84568163001c33f80a2811725ec03ec92d01622e14282864b0d0a1a9403e80b3011602cc3358419170d022e5c0864501162e0a03ec583098a01f2045c66b01622e143308655014605ec39582b90c4606cc06e849080fb05ec0458715034200fc50c88fd0412084403e8619039623a43f740b381662e1c051817b016a02c45c28af10166028c0bd864b0dd201645c1851f0df102d620c8b8105420aac15c8b8300b102ce4c48b868163028c496850502f6001c05980b1125a1a7a059c1370dbe02d430c896300f202ca05ac54901632e1c0088b83016a19ac05840b580222e0c0bd83cb00220a545c140b389a201f2058c98902f60a5439588071701002657b8008813b02745c3408b8122001c4cd8615011e022c475409d83f207ac04e854a815b06ac0d8853881472e1c0fc81eb08ce02760088b82812f286450840858022021204ac82f002214c2042c3850a6101ee233851312a501d600389630f1901c6240821e80c32e1406f80fd10110176063816302e62e4202ccb8700221b6a020c041170d01465c183dd1bc2372c3f0824b0f6a01ea020c011080900964c48806801f001c0088025170225ec09a80ab03f207d40038091011e152c06d8061001e0212012c97b117a001c048801f0036004409a8615015608a40fc81eb03ea09fc2be87870a96115c1b38ad90416211a00bc00716fd00465aa8017002201740208c2d00a21ec401281f50c020a3c4b286190c6a044c4c48b85063e253437b8807076e09143af887a802330b400b89650c321ec44c4802516aa2dfc003805d16ae01045c2831f0c6a004402c84c9129a01d440585a709c22564038841c80eb001c09b865d01ae142428782f30236108c20b817b0f7a0c0a038c08d013a08ba02ccb5516fe001c0128017185a1ec44b286190c6a2d5c020805d170a00444c4894d04562dfc0038b85063e023404382030c0203ac2d387aa80232dfc05e8547026a021c118860100b1003e008800f001a23ac03a402580a22dfc02e80410049005e5bf801700e2202c03a40259312201c0128b8080eb00c40bc845715b21b72012c6ed1709005e4c4801700a2201a00bc0711c162d545bf805d16ae01046168635170201d44c4851b002e023404386010145005e00b81f5012d005e5bf8b81010a3b841c78f5d000e372c68887e104961fec3f585a50b12236c35e8b851d4a3db43008113012a005c04b81eb1bbe18a4051801900420092051cb8509660c7c06486f108ad025e5bf80070455025632d8763040502160038091095e023c4c5407592f601c60388041170a0174375407196aa01045c2805116fe2d5c18f86350cc219542b784e10a822624038805100822e142d3805d063e25641c8882c80e310740388391105901c6403819280d71a8c1d784b480bb2624028841916fe001c616851b00e2258c61686b70a36017403a8b7f17022d5c0208b850966001c61686b70a36017418f863517fe03ac035407588ae0184265868880bb2d545bf800700e201445ab8041170a0c7c61686350b4e))) (q (q (ReplayFast.packedGroup 6 0x1c52054cb7f01fe2e0c0088b850966012406d80f30152138c0a680dd0aa6145a07aca190236161a04fc09f16fd035e08d8b830bd218644af409f812204ea028c027030e0afc028409d96fe063436f8227170a0dfa03dcad71eba1944398836c80c7130c5bf4059800e372c2f882cb1d4a0d6c2bf883b0bee18aa028c11b013a0aa2025c66105860a8a020c041002d00ae04f819d00a1009e013811b01962864505889316fe046c01380cb0056194c40d839102b2001c09b848b00b2146c5c180d711fe257a015cb85004e05445c183a116fe2e140a88b8300c6009c003802b1702089c0978aeb0b4e1eec07a858301960ff403d804b040e24f43f7406396fe001c01381ed023613c41a9834d0a2e1d240f789630c32018c0ca8388825f009c2d384c50b06001c08d812f0286151c18c853f0c6a10ac0ec882a82a3046c02c41478c26087a09dc08f0cf503e6010801d05fe22a207acb7f011a213c07a81f901f104be5bf81ef084e021c09d8202808f0ad439e80470bc904b6498854e8247044c347403180622dfa090c5e50f65044e2048b7e822309dc110410787660124251836081cf372c41081990d320efc0c740278bfe009c08d805917061d145bf8b811126041c043854b0c6a044c00480e7170a0a5c3af87bb083a020c55d84cb0cbe0442089c5ff004e046c02c8b830e8a2dfc5c08113112604dc4b286190a9618d45c2865d063e029c259812113ae057a090c42f092a057413381928227009c449887c820f046c3e2811281cf2dfc08381f901ce0234089c11b00b2146c07a8b82820f2dfc083846700222e0c073884e820f24ec1ae884f170501063dc804081ef24c42a740f5826e1f9411540d7811a068205dcb85011a021c3d6820680a33bd447c80ba8013035c5c181eb001100ae3a280268013181c280800701ae2e0c5bf87a90f821edc3df872b025e2e040048aeb05b10026075867f03063b8401282a10552195c33182ad05b6035c5c1872b1d1e2e047ae83f700123a940a8814e8013001c6e58e0b1afe08d412580d717061cac68782250b4a0144015854d0b9a011c03e8b810c86364448a85ad07a6153c3c585e505ba04dc1ee8de115d616e42de80df0d42002432e8ac508d60694569876903ae0b9c67f82e481e30bf41d4885881af028c5bf801115d6119c55d811f023a1ea43e087bf12f62374562812f00022b6409b80c70bd2192404386190406148c091407f90aa01fa05cc05b126902b61f187f50fe60af445140a18786208c2bf409b8b660e6c17080f080f728640a94035914a03f200bc017143201340b7873701722e0402c851b022a026c00b813702de2dfc50c804d0e6e051c01a8895157a146c081807a802f013400b8b7f026e05bc06b80271126225455e80a30a36040c08a807900f7180407a404d82da01345c08347014501360128017026e05bc5bf804d02da0b8425d8643170600440568b850b6617e409080f70d6a01ec2a480c7016a22ac30c8087083a0af4157823101ea055c28882030cbe2b14083811315361a540e6827d050604b410b80a112a21c4420d849a80f7004403d40f78c862e0c0088137016a190c5c1801116fe02b45c285f9024204dc026816d083a03dc2c282a908ea2e142d981c3050d04860b78b7f0c02021c06340f7802205bc4d540ad8c862e0c0088137016a028c0b682a90b0a190c5c18011097605bc05686190a9102b65bf816d022a02b43008475035d02b609b8b7f009a107407a8511108223a40568a19119502b60b6813701ee046409080ac81eb2dfc56c868901ea107203fcef5170a24ac1c98efd00fd0366223820680c72a743a0402b970637843c1402980c60d84015802901b1058e1c88a350929054e1c884b30eb2283205cc745028d015e5c28af100ae1b6405c41338b5601f427e4043890e1112013c043026e009c0d48b7f028e04cc5c287bb006e05041c8831f0292256416285b50e3e18140a9819e804f04cc5c280270ebd054e0348360804f009c0d481a302662e145bf831f0c66209c0c582068087069c33a4027834615140998b85062606a40d38b7f028e129431987bb1016054c0218149170a129426484cb079e1d7c1ca8597040600c401386dc80870fcc55f8ad9000e18cc2a286910c322dfc0b1897b0c2a217c0a088e90f86171c4e488370085054e0d48133170a069c0a384a50f7625ec0a48545062606ac1e7875f073e054c09b85068357069c3dd81a90c660fcc3448abe83532e0c008835d08cd069e06581468347051c065860682732e1418983a3072d04ce09c81a7034615c40d48b830f762bc42668b7f0b2e04dc324813283530d740088466834f05645c041a386ca032c0a341a184d208a2050c79301422dfa05ac16f000e02d2011c02316fd05c60b885c882232bc408840e5897e2dfa030c0e500c1066e00381ba80db01b45bf401980360062070c0e116fd01960328b7e833321d40b940f981f22e1a007cb7f001e2e1a038c65700e1023e003808e832f004436d4193800e13fa0c8c0070b41011602283e8831f0644194418b800e1dda0c1c00704d505f60038dcb08c6092a0bbc5890b4a203a0b9cd91097a063a0b8c3490439001e0038b7e82df26245c34095812a2e1a042c085170d00960128b86802300445c3400980122e1a0b1c989170d057e4168b8682b7) (ReplayFast.packedGroup 6 0x2cc0b382b31d1e18ec34c827900e634440258045060e2dfc1c78f6d000e0f1c0b4828d0aaa16e433f803480272dfc00580370e5e02447708b7f01fe25c400e80271c163c740018b83023600342e98009071e3db40038dcb1b2209447ae802f1d4a1b2c6ef8cff0072034c23185f7056602640bb8d110226236c0b980e710961a642e085e501ee0b743d985ec80172dfc0098021060e002c01b872f0122034c0068167005e2e1408380490006046c1598459003209d414c82c30cde19b2005cb7f0026009c70580071b96364400582511bbe008436a842911b6095401786bd040e046c0018b83001a174c09b8011011a02cc039836f060e3c74004838f1eda3d747528b850d9600940158d11078e05a406a863b19fe135c089804b051a059c74783d3008a19fc3438ee10b72039c07e402196fe004c0138e0b1e3a000c5c1811b0ba600240178b850dda00f40038137071e3db46e58d9104a23d74752801d00421ff4433854509b204347478ee10bee13dc02c88db0bae212c2f6883b0f661794456802b0d31004e5bf800d1706046c2e9802f170a1bb401e81370022004c01d8041008600cc0468087040e01343c6820305520314440835d012a053430c857d0322055c13d828512a100ce020800704561864019404d87c20bc2021c72f005e2e142568043005e2e1400183190191010e5bf808702362e0c3c682a9032d01065bf803b005e2e14256800d00062e0c08d85d30dda00f400881f90cb614c418c83e105e218640648b7f0cc6195c0038137040e0234114836f04f2254431686108077028c5bf8479005e2e1408384ad0dda00ec01ecb7f02362e0c0088601010e031a01dcb830236174c0038137005e2e14019861900f2081c20e806302aa1442019cb83023617a2009cb7f005e2e1401983e109920bc4009810708f20194103401380661324009403396fe003414680b116fe00bc5c2800d051a0a4425686ed0c02080c440814d002611e4032802f170a041c006828d05220af41038127075a018c402836102aa16d402a83751135004e0018b83023600342e986570cd20a3400986191706046c2f44013826e0644344850f0b1a01741f98ac4801b2e0c0088137016a2dfc5c18013026e040c006811b00662dfc0068013026e040c3008acf15b200ec5bf800300262b5c0178b85063204dc56c811b002a00dc30280c9033e0424034874a8077081c20e82f310bd00ce21c8196802b0e4425689108027000c22b400d801a004c00a806b000e005400680331d1e00bc75280031b962e0c78e8025004e19140048d111c162554357817d1eba1fac15882c309ee05dc46d884b00561a6401d83b502d621bc08a402b804a34443f580271c16001c6e5807d00561a3a01dc9310a9e175c02f87b30bca12bc3ae403382362e0c2f480330c320452019cb83023600444d58b7f005e2e1400180090966009c15282a105620b0c020801900c200cc19d803b00f6010c01e836080872dfc23f8b85063e0e9c03d8361017e18840bf871700860362019c02f170a12cc02086b1004e246c7058033000e372c6c8825111b617dc2c4403d809e180201dc03d16fd00ce78e80071b96000c0178b85001200ec48d8d9100162e0c32280331dc23bd47ae80271c160eac752807d04aa1af4071863b004a17dc0914041805e2e1401382a106721e3201ec6130b2201c2019cb7f170a12cc0488489011e0d142fa82030066013c212832e80772dfc5c1802f170a1914013802d007a04dc2ca807f0c0200ec5c1801103f2133c295403b854a1e5c19c82f710be0ddc334402f80060f045bf8003005e04dc46386490082000c578803b11b9010600085ff0cb61c74150403b9706046c008811d0a9500be5bf80071b96377c03e80411b2235fc11a84b90c52094427b8003009a12dc16a80271c161694441854d1e3a2e0c08d85d3014619fc77081371eba2bc400484e5004a00bc43f8ef50e7a038c03788670ede222474783070f0203ac2ca803b0159013605180071706046c2e986570cc601345c1811b0c3217a2026c1910456231c5bf8115026e1924300850f0202130406780cd033d010608d8b830ba6010400183c0808301040264089868201aa03fcb7f091e051a03dcb7f000e03c2001cb830c8a2dfc00184c5004e03e418384d716fe160407c83070502039442f8487091e19a4109826080d72dfc32d80b10405000e0658b830c8a000a028ca191d1e028437d883b1dea212c0958ea48007009c7058ddf000e372c02885f70c52000c03e82c100573644012811280072dfc001808d0055012e00380271c16377c67f810e80572dfc08d8b830022031a001c17b16fe088474780271c16001c6e580511b2209442fb84f711b617347ae800b05961ccc78e809d0096035c07f80f501b601ac06b80db044203d40018a19013e02245bf80511706046c50c8a0b1a22009c70580071b96364412885f709ee236c36580a90236025c0178e8f0b9a3d740138e0b000e372c6c8800b05961ccc78e8ddf12863a8c04586990bae24c40158cff0f6613bc03f807a8153190446f8125036a189a04fcb830022119a035cb851d4a12cc04f80490d323b84469812d126222b426885d70bca02a43d981f900f60a843e986550b7201ac6c880071b9601f46ef811309f901ae42a806b063e257206dcb7f006e)) (q (ReplayFast.packedGroup 6 0x1ecc6bf85e505ae063a002c00f0012000c0a58b848003000c0008391004e07ac00882a508e6001451c8a31170218cc12180a70046050c0a240058006009c0f58011054a11d432b84730cc611940028001001a2dfc0018b85002627fc1c8811b000e07ac09b81790f1a180418c86ab05e223a400a80930b8e26f430c826500ee058c4ac84350b3e239a00acb7f000607ac003802910b9004e5bf800303d6021c05285508023000c0008391001e002400282b9170228d451c8b8502922dfc001859705220aec156818303fe05e4145860104de1f74126810a800b000c0078009000227fc006811b004e001c0f5872b05520a845c082ad057611cc32b8a3514722e143198719063e1b14126823d1122062427d859f0126239c1118263137900065bf8003001e00240a080270316046c00381eb0002117c23986ff0c3e0a8424e8b810e7e202c22b8abb118e015c09b80810b6a01b400284c90c0201d4043861909f6217431b823b002100065bf8003001e050401381eb00022dfc0018027001e00240c5811b03d616d45788b850592202c22b8183026e231c3248015000a004c30080170551000609b84571576040c3db87c107320aa45c086c3000208fc00bc087033500565bf806d006e11e424088e280272dfc001818b000e07ac00284c90c0201d404385510c32217441b863700230c4c44840058006107404180050d11003e001802712962e0408d86d1100d00360018b7f000e02440f5886a800b186431b4003800a000c0128b8080173d7402f4005800a046c5c180110a9500165c180050002047c0068003029e2e02002c0cb00160012006c00d0016032c002400d970604740658b85094a07e4003811b00020c5c1a584c9009a23742f484570b6a18644ac8689026e02e2005cb7f1706046c0438011018d00165bf8b83023617a430c8011113e115c56c878d026e0d6405a8649083a045a001c0030236001c5c18645026a001435a85e90c3208c402d80c10012002c2b385730a1d002e4bc892e800b2e0c005811d0236000c32281f9023e001400686190bd100365bf8007026a151c05e88c9010e132c26484c5040602bc075820b0fb60f3c10285b50a0e23a409e832109be2e141a2843e800b2dfc00581f90006001c5c181350236001426584c9098a17a430c80bd010e080c0818456800b2e0c08d80050c3217a2002cb7f000a009468880271c16001c00187551bbe002c0fc817d0852236c6e582e3053e3a3c3998a191706191409a80ab1dc2151c7ae8f1d042e1b2c08d80bd046220ac2858689012602dc4748667137a10041848ef519fe03bc061817302c1002e5c1811b0022152a002cb830c8a2dfc0058b850efa00f40018005001a30942a3811b17062b142f486190d1100160028b7f0006002c0098b850efa1324035400596fe2e0c008811b002a14c40fc835d0032001c00187551bbe372c0028d9104a210a470588db05c6095400586bd001a002400985470036007c2ac8f5d170a003c7708f6d0efa04c4752807d002e2b6456b868907ea35fc30988e9046a12e431481c1060a02840448e8f096e13f442a818f0bca0b742f581710926215c06f85b90b8e0444059401796fe000c5c1801102360054298800b03f200340098b85001e1df410b80b1002d006616186630549005e08d82030cbe0f8435582ef11d228640dc401596fe000c006854700162e143be8619022a18043448abc801b000c00f801b02362e0c008815b0a6218643dc895e8017032c5788abb16fe005c0488b7f004e382c00380030eaa377c03e8dcb000a36440058d7f001a12dc27e885501d63b842728235097218a40998e8f07a622b41288429126e011c0048f5d05c60a7c2a6873d01ee0b7402f80df0f8224c400a87b700261b2c04382030002053c6888cff02c9005e5bf811b17060044063401596fe001c001813102362e0c008877d006224ac08c83930182179405982dd0122017c77080de802707cc0ba8128801b19145c1400b81960f02002c11b1706065c3268b830236174c00283c1002d001608d8b83002226ac0028b850b662dfc5c283470162060432f879b030900165c1811b032d000e5bf811b000600bc5c2800d00160afc0298013002a006400282e1060e0e7407d896d004900660018008800b2dfc5c1811b0ba6007443387fd1d1e3d747528b85000e372c6ef80170b660b841898ad7027e0e5c1d883c50c4a33fc01f86bf000a118c171824b08520a742ee801916fe02ec23080d080333c7401280270fbe019c70588df0c52236c04281c1109626cc34c89311dc222b4082401396fe00bc5c2800b00a6046c006801305fa006415980e1040e16cc04d813901d20cc200ccb7f005e2e1400580ed09660074017800b057e1d4a009cb7f001600bc2908b848017002c00984750019004e5bf80031706046c00685d3000e04dc6e58d9104a200247ae802f1d4a2e140088ddf1e3a009c70580130bee18a427b817711b600645bf80071b96364412880271c1600bc00185f702ee2e0c08d8ea50d9600440108b830236174c2a2802f170a00b401e84d880430084770867f1355008643387fd004e382c0038dcb1b22094467f85f709ee236c78e8b830236174c004838f1eda3d746ef8e8f00a2009442585d71a22044c41d85ed01ce048200cc2070daa023403287f90382) (q (ReplayFast.packedGroup 1 0x2dfc006800f000200945c086cb1a2200144bd8f5d004e001c6e58d9104a2382c37981770b12236c0048ea51e3a3b8403e8173060a02842eb800b1016) (ReplayFast.packedGroup 0 0x6003c000802517020014013872b15e21f0455d400599fe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000804082024000000800010000000000400a0008000001820200004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000804082024000000800010000000000400a0008000001820200004000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000804082024000000800010000000000400a0008000001820200004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 45, 53, 59, 60, 87, 101, 103, 114, 156, 175, 202, 205, 213, 219, 226, 235, 250] 0x4000804082024000000800010000000000400a0008000001820200004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j14.mp hpred)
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
  · change Q7.OrbitH7.ext p d 57 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j16.mp hpred)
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
  · change Q7.OrbitH7.ext p d 101 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
    exact (j17.mp hpred)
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
