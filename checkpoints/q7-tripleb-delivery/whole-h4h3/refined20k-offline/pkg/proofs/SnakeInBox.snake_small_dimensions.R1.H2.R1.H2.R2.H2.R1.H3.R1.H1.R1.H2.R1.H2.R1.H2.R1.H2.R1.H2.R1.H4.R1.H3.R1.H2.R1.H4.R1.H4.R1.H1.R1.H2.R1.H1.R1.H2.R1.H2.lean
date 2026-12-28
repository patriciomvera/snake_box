import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1646c1298)) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xc21742a84d) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x18628c41803) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1d636c6588b)) (.fork (leaf 0xe21b43282d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x14227c4d897) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x2b7)) (leaf 0x2023045e8b9)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1da39471865)) (.fork (leaf 0x13e2644b893) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1c2344668c9)) (.fork (leaf 0xfa1d439865) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1722a452889) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x176ee62a2)) (leaf 0x1762cc5583b)) (.fork (leaf 0xd619c31843) (leaf 0x20238440861))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19e27c4780f) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x19e32c6388f)) (.fork (leaf 0x1021c434851) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x114a27)) (.fork (leaf 0x1822844e891) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x19e31c61847)) (.fork (leaf 0xe21a433849) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1b627c4d893) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1b235c69857)) (.fork (leaf 0xfa1ec3583b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1762d459833) (leaf 0x1576a7290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 51 4 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(start h 3 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 56 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x14e8ec)) (leaf 0x1722dc4c839)) (.fork (leaf 0x10915f) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19a2444688b) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ba3344684d)) (.fork (leaf 0xde1ac3382f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1da3ac6686d)) (.fork (leaf 0x14227c4e899) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1aa334648c5)) (.fork (leaf 0x1ce19c31827) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xd214424809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1422644a889) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1b635c69893)) (.fork (leaf 0xee1cc2b837) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17a2b45582d) (leaf 0x14f69752c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x15587a)) (leaf 0x17a2d45683d)) (.fork (leaf 0xea19431825) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1e63ac728e3)) (.fork (leaf 0x16626c49883) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf61cc31853) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16a2b4548a5) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x19e334658c3)) (.fork (leaf 0x1d61ec3786b) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1d239464869)) (.fork (leaf 0x17a2844e88d) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021f43a86d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x640a813024043084)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(bitC h 46 0 4 (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x14d86a)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xfa1742681d) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x13623445883) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1da374688cd)) (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xd219c23827) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1da394628a5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1b6354698c3)) (.fork (leaf 0xf21dc39837) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x153876)) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xe61ac31823) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023846e8a1)) (.fork (leaf 0x1a224446889) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1de37c6788f)) (.fork (leaf 0xea1cc31833) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1ee3d479873)) (.fork (leaf 0x1662ac51883) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1d232463889)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x11d88a))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x1d239c728a9)) (.fork (leaf 0x1422744d895) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1ee35c63857)) (.fork (leaf 0xf61cc2d83b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x5702e)) (.fork (leaf 0x1e62ec598a3) (leaf 0x15aeae292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1706d929e)) (leaf 0x1f22e45a839)) (.fork (leaf 0xce19431843) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1c237c6b89f)) (.fork (leaf 0x15a2744680d) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1a233c6588f)) (.fork (leaf 0x1de1bc3382f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1822844f891) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x19e324638c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1d239c63867)) (.fork (leaf 0x17627c4e89b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x1b235469855)) (.fork (leaf 0x1021e43a869) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x188f0a2ac)) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1ca1d434865) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1d639c718a3)) (.fork (leaf 0x16a25449815) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1c2344678c9)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1d63346588b)) (.fork (leaf 0xfa1b435865) (leaf 0xc658523e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x2022043f861) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1322240c809)) (.fork (leaf 0x1ee2e45b897) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(inc h 54 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(inc h 61 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1656c3298)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xba1542681d) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1c23746d8cd)) (.fork (leaf 0x15226444809) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x19a32c6284d)) (.fork (leaf 0xda1942682d) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x13e26c4b88f) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x2bf)) (leaf 0x18e31461883)) (.fork (leaf 0xd219c31827) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf21d432855) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x1f23dc798b7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x152874)) (leaf 0x1822f45d8b5)) (.fork (leaf 0xe619c31823) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1be33c4f85f)) (.fork (leaf 0x14224447889) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1be33c6388f)) (.fork (leaf 0xee1d439833) (leaf 0x12589a))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x2023c4748d1)) (.fork (leaf 0x1141a1) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1101c7)) (.fork (leaf 0xf21a433829) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2943283505a09c1302580a) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x17627c4d81b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ee35c698c7)) (.fork (leaf 0xfe1ec3583b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x7)) (.fork (leaf 0x1762dc59893) (leaf 0x1596ab292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 51 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(start h 7 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 45, 53, 5, 101] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x14f86e)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x10218428821) (leaf 0xda19426845))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x15a2744888d) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xde1ac2782f) (leaf 0x123816))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x14227c4e821) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ca33462845)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x11a804))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1de3a473867)) (.fork (leaf 0x1b22e44c889) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e636c69893)) (.fork (leaf 0xee19c2b837) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x185703604)) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0x1ca19431825) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1e6394718c3)) (.fork (leaf 0x16a2644a893) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1c2344678cd)) (.fork (leaf 0xe618c29833) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ca2d452825) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b6334658c3)) (.fork (leaf 0x1d61ec3584b) (leaf 0xc4581300))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1de3b4758cb)) (.fork (leaf 0x1ba2744a88d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1b23544c859)) (.fork (leaf 0x1021fc3783f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x12620c09803)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14b8e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(prev h 60 7 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x168eca592)) (leaf 0x1722dc5a839)) (.fork (leaf 0xfe17c2d857) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ba36c6685d)) (.fork (leaf 0x15626c45883) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ba3346288d)) (.fork (leaf 0xe21bc3384f) (leaf 0x122814))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1aa334628c3)) (.fork (leaf 0xee19c31827) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13225c4a889) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1e6354698c3)) (.fork (leaf 0xfe1dc39857) (leaf 0x129822))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17a2c4568ab) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x154878)) (leaf 0x1822f45a89d)) (.fork (leaf 0x10c163) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1d639c728e3)) (.fork (leaf 0x340580a012223846010) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1e61ec3b873) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1b234464889)) (.fork (leaf 0x1d61b435863) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x1e23a472869)) (.fork (leaf 0x17a2744d81d) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1c23646b899)) (.fork (leaf 0x104a07) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x79072)) (.fork (leaf 0x1722d452895) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(prev h 52 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(bitC h 48 0 5 (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1736df2a0)) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xd619431823) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x13e2444788b) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1de37c688cf)) (.fork (leaf 0x10c16f) (leaf 0x124818))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1c22844f821) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ce33c648c7)) (.fork (leaf 0xf21a433865) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1762744d88b) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1ba35462855)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x2023f46e8bd)) (.fork (leaf 0x16e2d459833) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x18c7112ae)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1ca1d436865) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1aa2d44e895) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1c234467851)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1f23d4728b5)) (.fork (leaf 0x15229c52889) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1b633c6588b)) (.fork (leaf 0xfa1b43582d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1de3ac7186b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x14622c41803) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xba1340e80d)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 55 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(inc h 62 7 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x164ec2298)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xc21742681d) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x15224444809) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ba334658c5)) (.fork (leaf 0xfa1b43284d) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x17e2844f88f) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x2bb)) (leaf 0x2023045e8a1)) (.fork (leaf 0xee1a433863) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ca38c628a5)) (.fork (leaf 0x16e27c4c897) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c234466891)) (.fork (leaf 0xea1cc32855) (leaf 0x128820))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1d22c454889) (leaf 0x14585a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1776e72a2)) (leaf 0x1762ac4d83b)) (.fork (leaf 0x1c61ac33863) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x11018f) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1de33c6584f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023c4778d1)) (.fork (leaf 0x340380600a113826048020) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1d21c434867) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1ee39c53867)) (.fork (leaf 0x1b627c4d88b) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1b235c63857)) (.fork (leaf 0xfe1ec3983b) (leaf 0x12c828))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x5)) (.fork (leaf 0x1e62d459893) (leaf 0x149862)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 51 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(start h 5 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 56 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x16c6d129c)) (leaf 0x1822e45a899)) (.fork (leaf 0x1021842f851) (leaf 0x20230440841))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1fa3746689d)) (.fork (leaf 0x19a2744688b) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfe1bc3584f) (leaf 0xd259d338))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1822844f89d) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ce1bc33847) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1722844c889) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1e635c69893)) (.fork (leaf 0xfe1dc33837) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1161f7)) (.fork (leaf 0x1da2f45688d) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x184f022aa)) (leaf 0x17a2d44e83d)) (.fork (leaf 0xca18c22825) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1d6394718a3)) (.fork (leaf 0x1a62cc49883) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1e61ec39853) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1d633c668cb)) (.fork (leaf 0x1d61ec35863) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x1422744681d) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1b235464859)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 53 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 60 6 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1686c9590)) (leaf 0x1722dc5a899)) (.fork (leaf 0xc217c2b84f) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x13623c45883) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1ba3446684d)) (.fork (leaf 0x10c16d) (leaf 0xced96242))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1aa324628c3)) (.fork (leaf 0xde19c31847) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1da39452865)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1b635469893)) (.fork (leaf 0xf21dc2b837) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1d62ec558a3) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x17def42a6)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x105163) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0xa611421803) (leaf 0x202384688a1)) (.fork (leaf 0x1a228448889) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1be33c4784f)) (.fork (leaf 0x1e61d439833) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1b232462889)) (.fork (leaf 0x1d61bc3686b) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xda13425845) (leaf 0x1e23a4728c9)) (.fork (leaf 0x13a26c4a81d) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x5b036)) (.fork (leaf 0x17a2d4598a5) (leaf 0x14a864)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(prev h 52 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(bitC h 53 0 5 (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(inc h 58 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(bitC h 48 0 2 (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1508f0)) (leaf 0x17e2f45d83b)) (.fork (leaf 0xe61ac32863) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1de344678c7)) (.fork (leaf 0x1de1bc2782f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1e23bc758cf)) (.fork (leaf 0x14227c48821) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ce324638c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x13e2744d81b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x10b133) (leaf 0x1aa34c62855)) (.fork (leaf 0x1021e434839) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x110a1f)) (.fork (leaf 0x16e2d459893) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1578fe)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1ca1a432845) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1e639c718a3)) (.fork (leaf 0x1aa2744c895) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1a233c64851)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12789e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1101a7) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1d633c658c3)) (.fork (leaf 0xda1ac3282d) (leaf 0xc758723e))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1de3ac718cb)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1b634c6585b)) (.fork (leaf 0x20220438841) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x19222424809)) (.fork (leaf 0x1ee2e45b837) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 5 (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x165ec4298)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xfa1742a81d) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1922a444809) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1da3346588d)) (.fork (leaf 0xfa1b42682d) (leaf 0x121892))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x17e27c4d88f) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x19631c61883)) (.fork (leaf 0xde1a433847) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1d239462865)) (.fork (leaf 0x1ae27c4b893) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf21dc39867) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x17a6ed2a4)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1c619c31823) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x10210418821) (leaf 0x2023846f8d1)) (.fork (leaf 0x1a224447889) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1de33c6384f)) (.fork (leaf 0xf61d439863) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15629451883) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1151c7)) (.fork (leaf 0x1d21a433849) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x10914b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1ee35c69857)) (.fork (leaf 0xf61cc3585b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x4e01c)) (.fork (leaf 0x1e62dc598a3) (leaf 0x159eac556)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 51 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 57 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x16f6d729e)) (leaf 0x1f22e45a899)) (.fork (leaf 0xd619c32863) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x19a2b44888d) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfe1bc3382f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1da394668ad)) (.fork (leaf 0x1c22844f899) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x10f1c5)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x13e2744d893) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x10d1d3)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x2023e4748d9)) (.fork (leaf 0x1822c456831) (leaf 0x15269d28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1568fc)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1ca1b434865) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1aa2744a893) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1a233c66891)) (.fork (leaf 0x1e61cc31833) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1d636c668cb)) (.fork (leaf 0xe21b43584d) (leaf 0x11f80e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1de3b47586b)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ba36c6989b)) (.fork (leaf 0x2022043f87d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x18620c21803)) (.fork (leaf 0x17e2e45b837) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 54 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(bitC h 40 1 0 (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1696cb594)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xfe17c2b84f) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1c23746a89d)) (.fork (leaf 0x13a2444688b) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x19a3144684d)) (.fork (leaf 0xe21bc2782f) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1ca354628c3)) (.fork (leaf 0xce18c23827) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xd212422809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1722644b889) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1b635c698c3)) (.fork (leaf 0xee1cc33837) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x15a2ac5282d) (leaf 0x14ee9628c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1816fb2a8)) (leaf 0x17a2d45689d)) (.fork (leaf 0xda19431845) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ce394718c3)) (.fork (leaf 0x1a625449883) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1e61dc39863) (leaf 0x12681c))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1e634c59873)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1d236464889)) (.fork (leaf 0x1d61b43584b) (leaf 0x11e80c))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ba2844e895) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1b235c64859)) (.fork (leaf 0x10a17b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x610a212422843084)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(prev h 52 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 59 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x151872)) (leaf 0x17e2ec5983b)) (.fork (leaf 0xe619431823) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x19e27c4888f) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1de3446788f)) (.fork (leaf 0x1021c437831) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1c22844e899) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ae33c638c3)) (.fork (leaf 0xd219c32829) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xee0e41b833) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfa1ec3985b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1762d459893) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x2b3)) (leaf 0x118a2f)) (.fork (leaf 0x1ca1d432825) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1d2394718c5)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1e234467851)) (.fork (leaf 0xf21d439865) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1722a453889) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1d633c6584b)) (.fork (leaf 0x1da1b43584d) (leaf 0x120810))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1d638c658ab)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x14624c41803) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xde13c1780f)) (.fork (leaf 0x1ee2dc53897) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 59] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(start h 1 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 91 [83, 75, 123] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1646c1580)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xc21742a81d) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x13224444809) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d636c6584b)) (.fork (leaf 0xe21b42682d) (leaf 0xca58d240))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1be2844f897) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x2b9)) (leaf 0x2023045e8b1)) (.fork (leaf 0xde1a433863) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ea394718c5)) (.fork (leaf 0x16e2644b893) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e2344668c9)) (.fork (leaf 0xfa1d439855) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x1ea3945a875)) (.fork (leaf 0x1d22a452889) (leaf 0x149e8c516)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x176ee65ca)) (leaf 0x1762cc4d83b)) (.fork (leaf 0xd619c31823) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1be35c6789f)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1de33c6588f)) (.fork (leaf 0x1021c434831) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xb615429813) (leaf 0x2023c4778e9)) (.fork (leaf 0x1c22844e891) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ce35c638c3)) (.fork (leaf 0xe21a433829) (leaf 0xba56d236))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ee39c63867)) (.fork (leaf 0x17627c4d88b) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x2023e460881)) (.fork (leaf 0x1e62d4598a3) (leaf 0x157ea8290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 51 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(start h 4 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(prev h 56 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x16bed029c)) (leaf 0x1822e45a8a9)) (.fork (leaf 0x10aa13) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ba3546689d)) (.fork (leaf 0x15a2744688b) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1de1bc35867) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1e23b4728cd)) (.fork (leaf 0x14227c4e891) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ce1dc37867) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1722644a889) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1dc33857) (leaf 0xeadce252))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1da2f4568a5) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1558fa)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1ca1d432863) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1d6394718c3)) (.fork (leaf 0x1a626c49883) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1e61ec39863) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1b633c668cb)) (.fork (leaf 0x1d61bc3584b) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1d239454869)) (.fork (leaf 0x1ba2844e88d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1c23646a899)) (.fork (leaf 0x1021f43a83d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 53 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1686c929a)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xc217c2d857) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x15623445883) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1ba3446688d)) (.fork (leaf 0x10a16d) (leaf 0xce595242))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x19a324628c3)) (.fork (leaf 0xee1bc33863) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1da39462865)) (.fork (leaf 0x16e27c4b817) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xf21dc33857) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1d62b45588b) (leaf 0x14ce92522)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1538f6)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x2c43883906a0c818c21022) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x9611421803) (leaf 0x2023846c8d1)) (.fork (leaf 0x16228448889) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1de37c6784f)) (.fork (leaf 0x1e61d439863) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1ea3cc69873)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1a232462889)) (.fork (leaf 0x104169) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1d239c72869)) (.fork (leaf 0x1ba2744d895) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf61ac2d83b) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x5a034)) (.fork (leaf 0x1e62ec59893) (leaf 0x15b6af292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 52 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 49 [50, 53, 57, 33, 17, 113] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x150870)) (leaf 0x17e2f45d8ab)) (.fork (leaf 0xce19431823) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1c237c6789f)) (.fork (leaf 0x19a2744680d) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1be344678c7)) (.fork (leaf 0xfe1bc2782f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1c22844f891) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ae324638c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xb6565234))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1d239c53867)) (.fork (leaf 0x1b627c4e89b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x103133) (leaf 0x1aa34c62895)) (.fork (leaf 0x1021e43a839) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x10ea1b)) (.fork (leaf 0x16e2d4598a3) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x15787e)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xd219422825) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1e639c718c3)) (.fork (leaf 0x16a2744c895) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1e2344678c9)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12781e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1b633c658c3)) (.fork (leaf 0xda1ac3284d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1da3ac5586b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1be36c6985b)) (.fork (leaf 0x2022043f841) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x15222414809)) (.fork (leaf 0x1722dc4b837) (leaf 0x1616bb574)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 1 (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1656c3584)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1ba1742a84d) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1c23746d89d)) (.fork (leaf 0x19226444809) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1ba3346584d)) (.fork (leaf 0x1da1b43284d) (leaf 0x121812))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1be27c4d897) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x63e)) (leaf 0x1a631461883)) (.fork (leaf 0x1ce1a433863) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x16e27c4b893) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ae354698c3)) (.fork (leaf 0xfa1d432855) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1762b4558a3) (leaf 0x14be9051e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1528f4)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1c61cc33863) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x116a2b)) (.fork (leaf 0x16224447889) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1de33c6388f)) (.fork (leaf 0x1e61dc3a873) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x2023c4688b1)) (.fork (leaf 0x14e29451883) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1131c7)) (.fork (leaf 0x1d21e434867) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1b627c4d81b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ae34c63857)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x87)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x159eac292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 51 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(finish h)⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x14f8ee)) (leaf 0x1722d454839)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xea1942a845))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x10e1dd)) (.fork (leaf 0x19a2744888d) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xfe1bc3384f) (leaf 0x123896))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1822844f899) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xb4561234))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3a43c86b0d41a630849052)) (.fork (leaf 0x1ee1dc33857) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1622b454831) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x15687c)) (leaf 0x10f1bd)) (.fork (leaf 0xda1a432845) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1e6394718a3)) (.fork (leaf 0x16a2744a893) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1e2344678cd)) (.fork (leaf 0x1e61cc31853) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16e2a4538a3) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1d6334658c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1de3b4758ab)) (.fork (leaf 0x1ba2744a81d) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1be3746d85b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x14620c11803)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1606b9296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(pinD h 61 0 (by decide))⟩,(bitC h 29 1 1 (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1696cb29a)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xfe17c2d84f) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fa3746d89d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ba3346284d)) (.fork (leaf 0xe21bc3382f) (leaf 0x122894))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ce1dc33863) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1422644b889) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1e635469893)) (.fork (leaf 0xee1cc33857) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1622b45582d) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1548f8)) (leaf 0x1822f45689d)) (.fork (leaf 0xea1b432863) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1e639c728e3)) (.fork (leaf 0x12e25449883) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xee1cc31833) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1e638c69873)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1d234464889)) (.fork (leaf 0x1d61ec3686b) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1422744a88d) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f23646b8c9)) (.fork (leaf 0x10617b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x2102202402803004)) (.fork (leaf 0x1ea2e45a895) (leaf 0x15d6b3564)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 52 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(bitC h 60 0 2 (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x173ee02a0)) (leaf 0x17e2ec598ab)) (.fork (leaf 0xe619431843) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1be36c6789f)) (.fork (leaf 0x19e2444788b) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1be3446788f)) (.fork (leaf 0x1021c43786d) (leaf 0x124898))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1822844e899) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ce35c648c7)) (.fork (leaf 0xd219c32849) (leaf 0xb8569236))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ce38c53867)) (.fork (leaf 0x1b62744d88b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1ea3746a855)) (.fork (leaf 0xfa1ec3986b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1762d4598a3) (leaf 0x155ea4290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x18ff1862e)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1ca1b432845) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x103145) (leaf 0x1e63ac71863)) (.fork (leaf 0x16a2744a815) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1e234467891)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1622a453889) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1d633c6588b)) (.fork (leaf 0xda1ac2682d) (leaf 0xc8589310))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1de3ac5586b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x18622c41803) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xda1341680d)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 55 7 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(prev h 63 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 13, 61] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x164ec2582)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xfa1742a84d) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1c23746d8d5)) (.fork (leaf 0x19224444809) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x19a32c6288d)) (.fork (leaf 0xfa1b43282d) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x2bd)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xd219c31847) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ca38c62865)) (.fork (leaf 0x1ae27c4c897) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1e234466891)) (.fork (leaf 0x1ea1d439855) (leaf 0x1288a0))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1d22e454889) (leaf 0x14b68f28a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1776e75cc)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xe619c31843) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1fe37c6789f)) (.fork (leaf 0x12223c46889) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x19e32c4784f)) (.fork (leaf 0xee1d439863) (leaf 0x12581a))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023c4768e9)) (.fork (leaf 0x1101a1) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0xf21a433849) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ce31c53867)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ee3646b857)) (.fork (leaf 0xfe1ec3585b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x85)) (.fork (leaf 0x1762dc598a3) (leaf 0x1498e2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 51 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(start h 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(prev h 56 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x16ced229c)) (leaf 0x1822e45a839)) (.fork (leaf 0x1021842f821) (leaf 0xba15426845))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ba3344e85d)) (.fork (leaf 0x19a2b44688b) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfe1bc3582f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1c22844f89d) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ca354668c5)) (.fork (leaf 0x1ce19c23827) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1b22844c889) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e636c698c3)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12a824))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1181f7)) (.fork (leaf 0x17a2b44682d) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1857032aa)) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1ca19431845) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1d639471863)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1a233c668c9)) (.fork (leaf 0x1e61ec39833) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x19e3346588b)) (.fork (leaf 0x1d61ac3184b) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1161e9)) (.fork (leaf 0x1ba2844e81d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1f23646a899)) (.fork (leaf 0x1021fc3d85f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x11620c05803)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 53 7 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(inc h 60 7 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(bitC h 51 1 4 (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x168eca29a)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xbe16c2b84f) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ba36c6689d)) (.fork (leaf 0x15623c45883) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1da3446684d)) (.fork (leaf 0xe21bc3582f) (leaf 0xcf597242))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1da3ac728cd)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1ca324628c3)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0xb212423809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x115197) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1b635469853)) (.fork (leaf 0xfe1dc39867) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x17e6f52a6)) (leaf 0x1822f45a8ad)) (.fork (leaf 0x10a163) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1a22c448889) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1de33c4784f)) (.fork (leaf 0xf61dc39863) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x16a2a4528a3) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1d232462889)) (.fork (leaf 0xf61b435863) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1e23a4728a9)) (.fork (leaf 0x17a2744d88d) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1b235c6a899)) (.fork (leaf 0x102a03) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x6604c)) (.fork (leaf 0x16a2cc52895) (leaf 0x15ceb2294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 52 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(inc h 58 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x172ede2a0)) (leaf 0x17a2ec5583b)) (.fork (leaf 0xd619431843) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1be36c6b89f)) (.fork (leaf 0x10f18d) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1a233c6388f)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1822844f821) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ae33c648c7)) (.fork (leaf 0xe21a433865) (leaf 0x11b806))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1de39c718a7)) (.fork (leaf 0x1b62744d893) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1ba35462895)) (.fork (leaf 0x1021e42c839) (leaf 0x12b826))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x2023f4768dd)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x18bf102ae)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1ca1a432825) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1c234467891)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1171a7) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1d636c678cb)) (.fork (leaf 0xfa1b43584d) (leaf 0xc758730c))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1de3ac718ab)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1b634c4d85b)) (.fork (leaf 0x12622c41803) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ee2dc59897) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 55 5 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(inc h 62 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x165ec4586)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1ba1742a81d) (leaf 0xda19416825))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x11e23445883) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1ba344668c5)) (.fork (leaf 0x1da1b42682d) (leaf 0xcd593242))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1e23b4758e5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1a631c61883)) (.fork (leaf 0x1ce1bc34867) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ae35469893)) (.fork (leaf 0xf21dc39857) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1762b45588b) (leaf 0x14c691520)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17aeee2a4)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xe61ac31843) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023846e8d1)) (.fork (leaf 0x14224446889) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x19e31c4784f)) (.fork (leaf 0x1e61ec3a873) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x15629c51883) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x19231c62889)) (.fork (leaf 0x1d21a433829) (leaf 0x11d80a))) (.fork (.fork (leaf 0xa213425845) (leaf 0x1d239c728c9)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1ae34c4b857)) (.fork (leaf 0xf61cc3583b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x4f01e)) (.fork (leaf 0x1e62dc59893) (leaf 0x15a6ad292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 51 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 57 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x16fed829e)) (leaf 0x1722d44c839)) (.fork (leaf 0xe619c32863) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1c237c6d89f)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xde19c2782f) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1da3946686d)) (.fork (leaf 0x14227c4c821) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1181c5)) (.fork (leaf 0x398370680ce18823026) (leaf 0xb5563234))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ee3a473867)) (.fork (leaf 0x13e2744d88b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1b2354698c5)) (.fork (leaf 0x106a0b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x2023e4748b9)) (.fork (leaf 0x1622b448831) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1887092ac)) (leaf 0x1822fc5d89f)) (.fork (leaf 0xea1a432825) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1d639c718c3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1a233c66851)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b63346588b)) (.fork (leaf 0xe21b43582d) (leaf 0x11f88e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1ba2744681d) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ba36c6985b)) (.fork (leaf 0x2022043f879) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x12222408809)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x160eba572)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 54 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(inc h 61 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x14e86c)) (leaf 0x1722dc54839)) (.fork (leaf 0x2bc3783f0600be1682701e) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1c23746689d)) (.fork (leaf 0x15a2444688b) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1da3746684d)) (.fork (leaf 0xde1ac3384f) (leaf 0xd159b244))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ca31461845)) (.fork (leaf 0x1ce19c31847) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1b22644b889) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ee1dc39867) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17a2b45588d) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x181efc2a8)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1ca1b432863) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ce394718a3)) (.fork (leaf 0x1a625c49883) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1e61dc39833) (leaf 0x12689c))) (.fork (.fork (leaf 0xb215422815) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d61bc35863) (leaf 0x11e88c))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1f23a472869)) (.fork (leaf 0x1422744a81d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f23646b899)) (.fork (leaf 0x1021f43d875) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x2402803004003004)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(low h 47 [48, 45, 39, 63, 15, 111] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 59 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1518f2)) (leaf 0x17e2ec5583b)) (.fork (leaf 0xe61ac33863) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1be36c4f85f)) (.fork (leaf 0x19e27c4788b) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1de3446784f)) (.fork (leaf 0x1021c436869) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1422744c821) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1d21a433865) (leaf 0xb956b236))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1de39c53867)) (.fork (leaf 0x17627c4d893) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ee3646b8d3)) (.fork (leaf 0xfa1ec3983b) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x2023fc778df)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x2b5)) (leaf 0x2023045f8bd)) (.fork (leaf 0x1ca19422825) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1d2394718a5)) (.fork (leaf 0x117195) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1a233c48851)) (.fork (leaf 0xf21d439855) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1d22a453889) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1d636c658c3)) (.fork (leaf 0xe21b43284d) (leaf 0x120890))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1d638c5586b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x18624c41803) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x420740c815)) (.fork (leaf 0x16e29c4b837) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(start h 2 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x49c254449b96ee2d8224bc2e50eb61e343a9448f8436307c10b448d87660ebc16c448b876216541d1448382f22f42237cb7116622eea232cb6d170a2d9222ec8230851112e42b885f17c910f64ae8c8112c110ee5398a7505a910a64b6896705b9109e217857a884b1be45e644218dfa2f3220fc2b105a10d4e1a9835105a1106e2c387de88170d0c19f82d088032f3420483ef8106036a1ebcbcd0812021c06d431b862a0c6c16c43d1a0f6422a198c3311d750f3e1988eb8878f0cc475b43bf86623ad21dec3311d650bd617a8dd087770bd46e743b985ea37321d5c2f51b950e7617a8dc885f70bec6e1439b85f637021ccc2fb1b7d0e5e17d8dbc872b0bec6dd42ff85fe36921c9c2ff1b450e4617f8da0871f0bfc6cf438d85fe36721c5c00b1b290e261978d42870f0cbc6a04381865e34fa1b8c32f1a790dbe18c8d20864f0c9c688436d864e343a194c3291a050cce1948d00860b33cc199830519c90da61998ce086cf2f2c46343659796190a1b1cbc70c69043e5e2810e812f2f2404b435d8d8e211a1acc34d05a10d5e398873317c90d56170866f132a199a198ceaf00023ac2195c17517a10c9653b8a7905a90c7668c8d1b062f19ec5e940958d2602545ea42ff9b320b946cd42fb9b6e36e4094c12917a10be66d38c111b510bd66e282e91b8d05466c38d851aba30346af400b801635cc6c1400b86aa05441978d45065a34dc1958d27064e345c17d82f905fe0c5c18e82f5001642248438ca68017002c65a42f585ea330a18ec31d19990c5e18b8cda85ff0bfc67542f985f233ea17dc3251a110546197832d06320c9c1948d591ab635246a18d331a6a34ac6918d111a060cc418282fb19c6339466f8cd302a23342198ccf3066233ba1aac32f065a0c646b78d711aba357c1a38d551a8634d46908d191806346a1a3cd5f1aba351c6048d4886670ccc66782df19a10cce17d8cd286631c245e7432f9a720b9c69d432d86320cac6924319865a0cbc18c830505f633d467b8cef19c6339466f8cd302963342197c3291a090cb61938d1286570cac19483251a0d0cae1938d14865333f40018cfe864f342c1708d0c864b0be418c8cf885f30bfc17c8ce885ff0c5c17f8cd8862f0c7418b8cca863b0c741929087210a3292192c00b19650c7617a8cc086330be41828ce685f30bfc17c8cd685ff0c5c17f8cc8862f0c5c18c90852106328a18cc00b19610c5e17a8cbe860b0be417d8cd485f30bfc17c8cc685ff0bfc182908321023282182c00b195d0bfe17a8cbc85f70be466282fb05fe41fc83e8c9c85ff002c65542fb85ea32e217cc2f905f6420483f8c9e85f7002c65642f999760bd65e48cb680172f1465440098012313c00542f18012313400542ef8012312c00542ed8012312400542eb801231040054007801230940054005800a2fd400342e9800a2fcc00342e7800a2fc40034003800a2fbc003400180022fb400142e580022fac00142e180022fa400142df80022f9c00142dd97962f1c5f042d997922f145ef42d5978e2f2c5ee42d1978a2f245ed42cf80162f0c00442c9977a002a15ccbb900150a8e5d5800a85432ea4005429f9696002a14ecb4500150a6e5a1800a85332944005429791ba001a14ac8db000d0a4e46c8006850b235c003427b91a6001a13cc8d1000d09de447800284e3222c0014263910a002a12fc8810015097643f800a84b71e1c00342598f0a001a12bc783000d09563c0800684a71dfc00342518efa001a126c77b000d092e3bc800684931d4400142478e9e000a122c74d000509063528006847f1a8c003422f8d42001a0fdc69d000d07e634d800683e71a6400341ef8cc6000a0f3c6610005079632f800283c3195c00341d98caa001a0e8c653000d073e3288006837f193c00341a98c9a001a0d3c64b000d0676324800682ef191c003416f8c32000a0abc6170005055630a800282a7184c00141518c22000a0a5c60f000504f6003860d000904ee003860b000904e60038609000904de0038607000904d60038605000904ce0038603000904c60018601000104be00185ff000104b600185fd000104ae00185fb0001046e00185f90001046600185f70001045e00485ef001504562f38008822716dc00441078b6a0022082c5b10011040629e800881ff14ec00440fd884a002207dc2a3000903e6150800481ef0a7c00240d1853a0012067c299000902fe14a800481630a4c00240af84ba0002056c259000102ae12b80008153094400040a7848e0022052c2450011028e09d8004814304e4002409f826e001204ec133000902660988004811704bc0024089825a001203dc101000101e607e800080ef03ec000407581f20002039c0b1000901c6057800480df02b4002406b81560012034c0a90009019e053800480cb0294002406381460012030c0a10009017e04f800480bb01e4000405b80ee000202cc0750001015e039800080ab01a4002405380ce0012028c0630009011e03080048063017c002402f80ba0012016c05b000900ae02c8004805300bc0004027805a0002012c0270001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d005e002801b000d005600080170005004e00080150005004600080130005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2f32070c0e1179900ce16f803282f705ec5e842a5800a0a922a2c2ed0a8901b6001806c849f0b943a941d783ae2f520eac1d517a9001e003824e83b7076c5ea477385e22eea3b6c00917811c763ef8bd28e331c645e7466785c2199a38dc71d179d1c4e3898bce8e2f1c6c5e747158e2a2f3a2f5c717179d130600485ea872313042638be287033214494432987220e046c78d9102a22f3c6b98d791ac60ca43b0cd470d9635221c0cd7307011d7615e82c305a11d5e2d48127070d1d465e6884d0cf210923a7c9f9190a27fa3a6c335091a0dfa3a5ca3b11c625823a1c43905a11d065848c8716011a8e3518cf087030e046be46978d2e413a39fc69720990c7618e8d1c82f305e4696473d83162f4239dcbd3102a1f8a399cb0f162a14ea398ce591032396a38fc00505b11c2e74a82391d251c267338e691cb2396c7268c211c891c06790896f1e451bf64018bd48df7000419b86748df30a3c25946f3824e12c2378cbd50b5202440e946418c822f3a226c443089a1bb658c865e8dd32f4c3b38bd316ea29843f287eb16c91b8624686e08dcb28b44fc46e1866a0fd41be466d885219b416e417d82fa2f4236fcb7116da2f92338c6710cd62f341fc80da8db716a40e944a197aa1a4425046d78a5213aa369c78d0f260b5211cc23917aa21ec5e746ad84460852354c223042a1a9e0d681ab05a11a9634887128c3700dc0ac438b8f2a1e5c16a43878a5e18c21b7c2df0c350d1e4728b1712590cbe5e987e718da1f8a196cbd316ea1d7c3ef431980f602bc16842ff97aa1dbc409880685f726544c882d485f30ec41d68be285eb27f464689f880170be435282f505f60c9c6da82ff070e0dbc0058319065a0cbc6ca8d97068e0e2c6a48d471b0e361468c8d1b018a1b445e6438b9a4234d41c58d491b0e34ac3808bce8717350c6988d411aae35ac6b98d7e86df0dbc6a8838b02a2359a1c3c38b02a20e1c6b58d810016365a352cdd31bb90be66f78ded0d4a0be46ef46a5864e36c41cd83bb0727374c6ed432787261a941c08d81064e0e1c6b646a59b260e046b98d7c87030c9c6b48d67068e0ca61828d4c864f0c141b78d52860b0e0435286a7064e0ca435183048d4f0c7468f46a582f234ba351cbcf19da190467746a19d42001c751469f9db6001476e469d9dd2240c775469b979e3ea45248faa8d334084597901e8d2f412c30b90488d2b41ac178906c871341cc0049074870f0dbc6ab838902f20cb4699436f870e1a5418e836e8d2b05e4698431d9a32346c18e808717991a4e76782911d99074e0e98bd48d1313f416a88f313f119fe5e98b750ece1f7a33ec11f030605f20bccd29012a34aa0bac8ef142e1894492408997a205d404481788aaf18bc50b85568cf72dd43db8b648ceb0a2415e82608cdb22844964665902a204c214426980020abc134466392f62f92330c95912c618f432b82dd12e62f9232bc9710cad09a613482608cbf2c246458b028cbb1f945e9465b8ece1f9232bc97705b9195614a827b1535188e35786230c35194e52588cc8ca31ab435782d48c9f3ff42628ffe8c9b2f4c128824b0fc1192e32388250a2d19263ee8bd28c8f20a441684288c87024416c435986920d620eec1dd17a918d65ca8a6d16bd18c614784a88c5313ec0ad461994c6299416a44d1800a2b84268461797062f4a30acbcf0e2e07e4309c72305b9184601f80dc8c1f1bec5e6460d91ea23ec16a460b897612f416c42b98532098c15c8be48c1302d405c82d088a3114422782d0822713bc27c8be2820f00140898107054907e65e7871703f21c4a303c18b17a118162c284350af5180e7fe8ad31ffd180614384bb0bff12cc60a84ac8bfb28b451c8be48bf726a436689f889fb26a427e45f991d20b522fbc9a711d227ea2fac6b3140917ce4758a77160517c6609817a8bdf10a449445ed94e229bc16a45e991d624922f3ce0b1c41178e51d8a048bc31a1440445df98ae1c7229dcb890a7517765e8817f182a120a2ebc517124d16e63c5875d0ea516de36986dd0e2d16d60f9822f0e3116ce81982ed2069163e50b858e8b63306c10a4539846a14e22d2cf6f076a3dc204ac095179d167e7a28f568b333edc1758fb88b1b41542c64597901a2f522c7c8e30a4d15462a8905e8b1b154482e4587959a2b2c5f245798d661bda2bbcb8f170a2f922bac8ed124915ce1428295124506be5ea81af17a615c6409880c8adf250c49e89268ad72e3c43b8bc08ad31b4c36e87188acf1ab433345658d7a27fa2b0c37918560dea2aecbd10a52120a2adcffd097e3ffa2abc9251906248a2a8d05905de416a2a6c8e9134e224c448453d8a7a2f3a2a4ca170a4d151e2e98a1711c6149a2a1c43b16bd150647689fc8a6f269429b453f92d62c9c493453d8e26318438a453b97262f9228ac5151799026e3c88b088033006404d45398346084a29bc9a305a905fe0bf8bd08a572f544068c771009149e359851d947627f228cc24104aa0b7228bc96912d62f9228ac6f518c21bca289c95b19062562288cbcd10a6129a287c8a716e62a62285c4af186212c2282c99f146a280a27fcbd50f962e5c40144fd934e0b5226fc8e51609135e4768b0489ab0bbc2dc44a7979a285c35e86f4894b0ab415382d089472f4409385210655107e15b841e89432f545cc8802893f) (ReplayFast.packedGroup 6 0x247e5e882330945245e0438905862e2f320eecbd503b630140ee45f197a217c424148fd8c2e2d8247ac79116322c323a1c4370e8508ce119823d17c5237e46888c9010a158246ec26704c1236e01b80bb00652366146826091af04340af48d5908e068c4398bd491a709ac13048d18306061c24648cf82421dda466c449088e0b42465c1611193060c0c382d8918f16142bd48c19236247c54c48bd846a088c10e46ed8f221bb245dcb7314c22d8245ac0390065225645f88c10a42110c44a48b38d7e199a457c2c5058e0b42456ca6914d60b5240dc517103610a2455ca69117a1dea452c90113f122862d28f7c913f12e42c984b288df2854178885f08dd22665e680e31802037244ac5a9024a12a2414cbcd01d6203604280de901740041e748099fb23fca403cfd91fd90ee67e58f9f077120167ba8f8890073d2c7b247ff9e963d7a3fbcf271e790da61b48f108fe73bf478846a19dfa3c5a34ec6a10d391fb672f8e728fd3397c73c47e78bb239223f2ce331c911f8e7198e4e873b0e74710438d871a37f23f0cde31bf91d1e1c68df68e17378c6fb469f8d36400c4068fea8d371a644068fee8d331a6c34c880b1f991a6e34d8fda8d331a4c1dc88091f411a4e34988071f151a4e34988051eed1a4e34988031ec11a4e34987ff1e991a4e1de87f71e7d0ef61c7870b1e510e3e1b4869f1e250da63498369071e0ef476246938d263bfa1b4c69706d21fcc74546978d2a1fb473a46958c8a1fa473046458bb21f9c72545d98bb21f9471a45d9873a1f8c711439d872a1f847064395871a0e746fc438d872a0e346f2407d85c202d404181a100f916e61728a6b0fa216e22d7cb411195108e5da874684872ed432241b5848606d2166c423059911562d7845489a717642694305860a20a218ec3051af20c7434c8d8c872b0c141ca86951af516ce2d98696904b16cc412482190422092449cffb201d22467fc900e911f3fec806488d9ff24032445cfd31fcd22267e98fe4910f3e541e348859ed63e0a441cf6d1f0122067b58f8090ff3d147ac487d9e3a3cca43dcf1f1e65219e78f8f3490c30eac78443319cfe0cc242dce810661210e72b8e6a9077395473548399cae39b2418ce291c7d002e0058e18905b002c70b48299af20e52182c829060a353a414cd4b1ac90e268318388877741841c4439ba0c6419a1c9d06120cd0c9e1938e0086670c9c6ff400b864e002c70143298666379a193c82907260eec1cd8329064e36ca414c3331bd5209e1998de8871341941c44551a0ae154234bd0470d2d209682286968e7f410c39f4823a0821cfa2d9d01d0b65208680d85b28d474064351481fa02e1a8a1e7d015079d203e80983ce901b3f5c34dc80b1f910f1e7d383c6877f3e941df45999f46166434d8fb08b3316647df480b9012202c7ce869b1f59202e2cc8fba90133e1c403cf73100b3d74401cf490fff3cec3fbcf250e173c3c34fc6931df50eae76583aa87333b241cc43979d8e0e5a34ecec3071d1a4e1de869d0d3e3b043498ed08d3f1a7c76f469d8d3a3bb2198ce9106610dc6747837086db3a341b646a19d120da21dec7f3077a1a84743870b1d2d1a863508ea48fe739c43f6ce5d0fd3391c3f3ce310fcb387c3f1ce090fc337d41cec38d1bc10e566c5831c871b1a643f0839d072a36ac6c4838c8fc3374c6ea46999aee1a566a58d6082f3337c0bc43d199ba05e21c4c3d107121a548384389871241e21e8c3d10d321a548374699871241da2d9c5b320621a6481345b38b6640ea351c6a3205e1a6481246a38b6640e21e7c3cf205a1a6481143cf8b6640da1e3c3c70d363ed21e3c5991f850efe1df869b1f650efe2cc8fc087730ee434d8fae877316647de43ab87560ee43498ed887731a7c77343ab8d3a3bd21ccc39907561a4c76b43ab8d3e3b921ccc69d1de50e5e1cb83990d263b521ccc69f1dc50e5e34e8ef0871f0e3c1cb86931da50e5e34f8ee0871f1a74777433186620e3c3858e9e871f1a847564371879e0dc43858e9c86e31a84755436d878e0db43858e9a86db1a847544369877e0da43858e9886d31a84753433386660ee41948daf07310cce6e98dd8863b0c741d58397071e36b218ecdd31bad05e61b88179063a0db419983690d451da63b48bd28fbf29ac3af87c3049d198e5248bce8cc3204440a88171026198445c82dd0c7a257432b86628c471b4c30682d50c7e188a081c2e50242040a3eec00111e622fc44847af85e22eea26fcb1f09bd1be62cd86f88ceb000433a47ad85ca10cc08481028f570b7c31147a585c2024c03e47a385c2020c19d807c8f3f0b940918102801300245e045b78b6e2f3a2a6c0010a99159e17085668ad315a45e7456b801215aa0d7c1a3035d15ce5ba8a6916c10e061428295070215ca3cdc3a518620e9a035c06b00be0e8a3ccc06100e20e8a3c4c9fb18ce280a09fc2e9097a047c0c1810d027d16d62da8bce81670b9c059478790162f523c2c80717a91e0e3f18bd28f031f845e9477f90122f523bec80517a91dee000889085db0bb45a645e585e2179206fc0df17991bd637a8bcc8def1bdc5e646ab85ce1aaa04bc095012d098600082608cb3000c32c477985d6295a3bbc2e5020510ae175842a8eeb0ba43c4475385c201f206cc0d91799038e0718bcc81b7036c5e640dd81ba))) (q (q (ReplayFast.packedGroup 6 0x304e15782b505a130463e58b9916bd303e4db85a9181b1f2c5ea4c0987f21582601cd870e52361255dcf470b4a2aea5ffcbd50b52049c0ea4bfb94b6248c54f4bf9915a0b5444e8aa297eb08d410c4bf39ffa2eec7ff4bf182f2288c6f9839c97df28d45024bed941a27ea30fc6390c3e0dba5f5cbd1046a2fa6093817c97971edc3df8bd5034a08d410d47c98aa2208c2c68bca8efb1df463986fc860b21cc3e4830497cf238447382d48f731ee45e94be1963e28aa5efc8150d0a1e125eec417066a0e7a29ac5290a6a23b45edcb1716152f664258bd2905b227454c400b944620b40058a8f1be1002e199800a955b3f1453d8fc69447369c3b48da887a3288c5e8417982f22ab45e6863307a1287e7cd8f99143e2f5e5138bcc979741a41c44bc98d821a2c3334bc780c2017c06f4bc5972e29b45b24bc38a3e13aa5e0cbcd0172088c01b80da977f0a3c5dec51f095107be0f781e50e25012e025803500652eee5718ae105b914c6298852116092ee6201840d17c5235e0c188d6976f104c1f84bb594320fe43c44bb39522262c16c4bb1812a1a441d14baf972e29b45b44bad8cc628dc1d44bab8a6214845854ba994762f3a5d3c3f907e12e6e44d8a9897230a3c20b83a8971b2f3c5c5c6c10d8a0b522f6c2d50bda1dc424b4b8794c22da25bfc99f16fd074601b8032834f069c0e88714940328641fc8a0081eb2f3420180f501bd067638c819d0e252e0e16e897711460a544964b7f97322d8a18bc3170cf20dea5bdcb990b560ea24ebcbcd0e4618ac4eb8b6d98b21bda4f5cbd50d0a27aa5abc7250e4e2f924ebc9d717992d3618b86790ac125ce5988c5912e518565e782dd0c7a18525a5cbcf0e421a1438c4b49806a01240194b4797a604d409c876512ee096c32e4b458a4213aa5a1c17302e212c22b3c68b0acd2d065e6885d0c5e1452004cb93001125ce5e9881312e52cc65e988130eca1972595cbd1024e25844b186410a620caa3d7cb1b0f5d2c9e135828a84f7249c13d8924964b2f440278bd10a5e049c1954b1d90ca085a12ac71d04aa1e0a145c28b04c12c4e1368a99162d00ee01d803293c32f4c5ea864d13c11cb6305850a80ff023c03f472b8e5a1cac5f24b078446085a57cc4a909620a1c05182d895e710a416e88a312592bc65ea8b97136908be2ce857a83f708bc0fd85e0870b08d410941fb83f6090438a4383870a0e0c2ff4aef856a0abc537422f845e07cc38a4ae79fe240120cbce05032e381a572c11f097a142a56dcdf30e152b1625c858909a919de5e988150cee178255dcf4f15733d8c7bc45e197a61e046348782863b2f5421486650bc10c1634586fc82a30c140a8831c956f11dc2584ab5810a2322558c00309192ab61e8804502f12a9e34582d4808f037c06d8799008e0b6254acffd15c63ffa549c0df008e036a548c08507661582547ce050316381a1e0cf6f07823dc2545c2d9119200f44c64a899fba3fc2543c39307752a167178e368eab1b4c3aa4a81986212ba53fc0451319002659e800894fb2c7c5814a75851a12a2539c53117a129c616082bb05a129be0cf81a105a1299e542871c94af088c10b4a559d7a22a475f4a1f9f32103c7cd44b98972287a529c8a71545143e5308b170eca143a110c22704422f8a3aac755049d205e4088816936b2f5440989b494a312341bd4a4f9b0e361407580f105b1293612782d494970a342ff4a4984ae1972522c23b0a5a130240bc81717c929067b38f7c80ff01fc3a94a3f809e236a0dfc1bf02ee1c52516c75f05a928ae3698b0294533fd48044a23a05214c48154a219042207c2a88823072616341dd4a1f896e2f8a50ec1a903b21c52509c81505b9283e40a86aa94172cd41764a0784762f8a4f8c2c105761a9a4f6c92718f224a24f5c8150efd27a621482dd11460d1a4f3c4b70a3612c24e4cbcd0c56249c4e481d918b2183a4f2c66b0ccd278e54c825715411886310836e93c3204c3c349df962e277645389d9924a073c49649d78c561c8c30749d5962e29644e04687979e1c84343871893a313d436b49cf8c5e2cb4492468d8d1a199a4e6c7230a31272e1108231091d27260ec81cf0ded271638e823f0cb9270e5e687210ce610924e0c92312ed252621e897e839725245ea41c5838a072c19540bb930e0e7a05bc0b701760b424dfc84b0f16211a4decb35161e2c2a4ddc0b701762332119c23302f926e63b28ae3152d26de2cd85ab16bd26d63b7878693672cf43b649b1834624e24d7c0950e2526b659a89ab96222c2a4cbcbcd007a03c406e498f85422f9247ec58511f926360ad8c0f02c1262e13983af06f9207604a8712903710a440e881a81e703d40798be2931318941b74987812a1c4a44bc89711621dea3c5c78f0f160b524c2c62706dd260e219843105a12606091877692ff049c2d4875712c2257414885310951075e04881d692fb1b1c5e6884d0e4219cc50b842492f707ec12087188ae32f543b7857092f30b7421488b912c525de5508a9f11461d9416e4285953e0a1454c4975941228542c349738eca1e024b8c89b0ef5256e425894d8f22211a4a4c685102a25162cb8c6f0efd250e30b858516c524e605e88bc9267014402980e0832716842d68b5e831b06340c9848c9263067c0814923959e2b4416e4445888a10fc490cb7516c1) (ReplayFast.packedGroup 6 0x30847214cd196ea2a6263bc33d066a1d3a626ca0d13262812622c901160531065e98b751389222e5b08c7716cd222635f86c306491a4e5e78d730ec205420ecc1d903521c5a05dc5a101750f1e1e38692872f0f1c444436d86da0e5a199c3331c250c9e1938e148d273104445459998823f8a1dcc5991eea3e3a1d5c3b914aa05e4511869287330e6452a83ab1e152fe61cc8f0697b30e6478245998b3231121dfcf93077d21960608d168d6b1ad45e746cb8d962f3a116cbd310ca08b45e646c98d922f3a48bcbd9122e19fa46acb7317f11f063e08791109623525efc1351a252c9e0978cf8950304bc626433f8eba0b443a18cd085770aec19f8b2692e72f7c5ea417392e62f4a0b8c17102e62a045a14d1d88622c9a58ec84d163909b6133826d162e24b2589c26b1625336e358886f0e4a17aa4d8c5d1136122ae4d188aa8f7b1ef433788b299931efc5e948b5856e22d2469c431051a234a379c59d0de50af615e8d1c8bdb04c42f649a1888e336a4c0c2b1088231ba0d2c9a1034923a64d388e88c9f3ff47ff864f199110de21b833704d619d2341c44313010d3605c81d086931ed433486830ccd0c160d080c1069a1e92134c30517a903e62188349051a09a205fc0bf01f212aa3f0c8270fc134c611c8873091d20364068bcc9a5f0cd45c8477d8efa2f52696c90111fe0b52695cb9516cd09ee58f827a9a53229c58b89249a4f2ddc5b14d2597322d8a691c44108860b42690c7bf16c124ae315892a9a3f217433f4d1d88820a2a68dcf91077d346602780329a2f030c1684d15817a0392689c9230eca2a6a688c75f049d343e0d1822e9a1b038460380d88c932f4c324871c8c3b18741b74d0b81821d4a2f6c12d02361ecc2f64887910e2222684ca59167623d2683cf791a0b31147c685989a072b647ff4c51979a1094628860e9a0321cc4234cff8042007c5278bcd18062f3a67ec8f7147627e267dc8f718c533e630c889d0ef530e67908c391e45201640283b899ef23fc1c545f991de17e267acbcf14761c4a679ca3b14222812678c8e5165e2c2a347c6b70cd61ed4347499b93362f32639c76716322a62324cc730c9133be25c80e901de182a676cbd51c861cc4675ce4d1cc530c629084af186232f2674c0c1115d339e3c28c5d0f0d19f633e8bd099cb28ec5e74ce3807a061c0b14c639406318c4fc4ce196ea2a8266fc32511fe1dea66ec4a9019e12c24cec99d13420b52347c9a10d1e199a66dc34504ce0a9c1454cd98d8e334a384ce690e12390c7264cd7867216843024cd58432301c1094cd3933e28dc3a74cd185120cdc4694ccf979a21746634485890a121c1cf4bed93262fb2666c44111b1332e1688609006533262658be2998f2f3450b862f0ded150e3db8542998b39646148e5a9947088c0ad419b994627e20ccc19903362f8a202c40517c5330e6208fe09983213c5948772984f309c1bc4c8597a214846428c16997f14842544cbd8a4212c265dc6cf0d9a0b5265cc273180132de50c8a0d06f12a5e3b48a96996b1f2c5cc8b68985b0e9461683a298030df46008376996709cc16c4cb190e61bf2482c84d17a5021e0438904995713ec6554caf9776000c16c4cad8f962e5c5b44cab80860562654c1230951329e00182dc9187230c3bd4ca596ea2da2651c8f90d1123a653488e899431af450b89fa91d323a44b84c9f963e2c3264ecb1717053246028802b02f52e6e16a88ad1735323e50c8a0d06e9322611c8786814b029417c4c878d8e2f3a288cbcd0c5e1442641ca5b172a2da22a6c8b10a99042e5e9810b19053216017817c99072dd438e4851909621440ad4481821a12f424047b99e561c022d6c59d0b5a2d920d2c6c10d1903763dc81a517a9019e06d806701b92c1e2e980bd160d2e9e19a80bd082e2e9a309c7210c2502760ac809d02b531fe5e785eb18ba1c5a63ec8e318f3285c4fe4c6f866e0a3446e40fb81f60b62635c8f718a931a604987a298cf173c5b04543972e150a630cd7302a11e3e361878f18b718fc4c2437386e630ec1ba4c5594761b1c4fc4c4f97a2047c0c1817a989b22b44b84be791522f9c3bd4329944637cc5e88ddf151e0ca46fd8e0e94430f44510469b943e2ab40bc8a5514461a6a443ca1f110d0ee65568a1f0771202e1e8880a901f0f44407469994462ab450f817914aa1a647f94599943e1662413ca23104d1a7652a869c872f29541cb4695944605e434a8e78873329541cc486194aa2182199ca230665312e5118328871b05e4511838c864f288c193438f944629540bc838e86d305e45118a5506d11f9e51181790fcd191651181790c890ef60bc8a2314aa0ef479e474782f2288c3a34697944605e434b4c4982f2288c34a8e72873b288c0bc839c872b288c0bc839482a3288c0bc81508bb3288c0bc85d91c9d20c6005883090430f4441045b387a216ca412c3d110491a8e1e886a2903f0f4440f488b955a222a444caad11110efe50f83be878f287c7cb83c6988b2ab47e74c41955a3f4261fca250ee530f636089a913f130d609381da98170864605821a98671efc3db8bd5046a2f2c6058218985f1c247168e3698572c3c58a8be4985320bc41582dc984b2f4c3d88c23902a0cba60ec22302b1266e0708bf701bd26664cc899b05a9305e29081230655305619a848d0ac1)) (q (ReplayFast.packedGroup 6 0x1d14022891912261d2421180d9087a1d2c2d7886b010a0a441b38869000a09e45ba88c9152e05822dcc0bd016a02e47098e1713062f3c1068c6b067a32345488bd117a62dd43df85b9051a1824084879e8b73084405e8bcf18d60cf45308d7d11ee269c51d85fb0716342410680b50172260c46385b9097618046c18bc517a934265398521160116e647b80b50172260c0fe8d090252047c54585b9179e28ec3c78db09a1312a425a8d09097a2a2a463c59b118d384e5e78a3b0d92384a70bcbcf017a28ec3648a191c25385651d8e1391ee27f2706cdd90ec21d1c54785e68c7318e431040c991ee2f3c51d85a91afa2f5419288730c7e1b8c064836e9c171f943f4c7e906d9232e34585968193011406c407180e21b2405e8bcf067a33f2063cb2f160502ae5ba8d2080e302f45e786c900e2264c67e4071817a031c104805317a201c406480c5179e0834364856106f60de430b8e0b14c2382445488ed19b22c5c6e28bab051a02ac132879905b235b44654e0b8c1237fc3b48e029c1337946be4e0391da298417286831bee21043cb84fd16c1232e08f84b4818f2f4403880c9018e03145e780bd017202d4106821103fa1b242cd88cd11962f3c4668bd11b82380c19e8cfc9c071da42cd857b0c2e37fa465c60906a60a342bd86171196264c67e48cb8ac20dec454826517a629846398b1319b21da43cc88ca9c0319041954dff97da15841bd88a914c22c5c54c43a18cc628dc1d04dfd8a1205626fcc33d13260dea6fbcb1714c22c0a6fac339175937c651d8c5505ea0cf41bc83a30b5622b42a54def851a0e8a4adc8730f62256a029c02d00a617726f3c41d0981148e37d860888f72f5409381dc88f311e423d837480e31b2405e8209075e2f3c51d874f134e26a40388a6111da2c5c1c58b0d1606148c6f34ded888611043044deb94c22f6a6f4c0a3013e05826f3cbd10cfa2324246802d0bb9349e4c98d269bcb16a46064c3998723c326f1d0510b56414a384ce530e11378633985191bb5063e5368b64831b06340c782f89bbb161430b88fd19362d8a6edc42518a61082524c25b1491206640c81ed17a9146638e85190f05233e08488ce9bb3386c06e8e1c985f2f547228e51185d1b8e2f586e306dd375e2e986ac9b6f3de46db4dd599863fd247cc8f311f20b523f6c7ed0d3901f6049833b00f9374e1d38c050751075e2d081d69ba339640f48e5a9b9f02f41118bca9b9b04340ae4dcb8ec22f3c6b98c030729318663087618ec22f3a6b4ce391c9a35a26e4ca0d05f61e226e3cbd91e3123ae47588f105a9371658b8aa09b87219420b8d7a995323341478ca89b8323343cf4dbf8f2a093a6c5c03702b1015602a8d8a996732cc24682d90c160a926dec66312b933963658a1719ca28126ddc36d1cc639da6dcc33705a1028605082d89b6f34147ee4db5971633f261dc39f18760e825b3cb6716bd34e639d8d389b6704943d6436d9a9e0db21d5cd4f07551a766a7869c86e3353c1b8485b9a9e216a198cd4f06610e3e6a7838e86d3353c1b443bd9a9e0ef26d8c0bd1a6d2d9e63a8b669b5f2dac5ab4cf38d6633ca6d6c2d9091a09bc1bd4dab8d66285c5024da98eca184a6d3c5a901220e8a6d2c0870cce1f145e94c299b4a30a440981dc9b4b0b74614881503b9368e19b827f04c1149e50c88f70a4e10245e64da194da367e59d8b0a9b3b13cc2754d9b874a0e8c331829112c53666320804f175225726cbc7f90ffa1c626cac23504252ad61be837904de2ad26c9c57f0b0634fa04cc28f0df202642544d91915211d46708bd29b1f160c2f24d8d8b9e301a6c5cbcd007a22626c4ca9b050a096c16e4d83824e12d26c0c63f11c628ec69b4d7f875201941cf4d7d8b3616ac5b24d7b87ea0cd41f84d7989fa0b9419f449b9326126a6bbc043183935c6358884d108d32265328d10950b399c3848731150927b610b85b1191119b6214866d0c5a27b26b7cb7517a535b626684cf05b135ae6148bd2980f2fd460383849ad3399471687e4995f133c6574d6797a619bc3e2871c995f13346574bbd977a147c6b2c0990965358e28f84b49ac302543c24d5b824e32fa6abc9011aad35664768a0d0f1110463e187c505a9101620884049aab35541274bed91da2fb25d7c7b7175d141647b85049aaf1b1467c4d5582521dc45e8852f0951354e30b858516c935465e882350945065653081949a9f3a141168e82864f0c9c6f98dfa9a9b3ce419e8f369a971ae44c44a4d915a29321aac6b706a9352630b8b7306f10926397873505b9079e0f3824905a9152e30b854b16c9351e01581609a8b18fc16a43ef979a0b4405b83ee85030a041304d438b3a127a477c8ef0c412a6e54d8c7b153d350635f86c305a934fe0c4818517c531c65858c711601310e1c3852f051e310c2554d3d9bbe1f847078e11151e37c43854b9d817a088c2d8c5b1042d1db65ce876c9a772e5c3db8b75170d34e612a82dc8a87000409786a714de150c5ea4d378d9613f44fc4d3590e61ac438c4d33847208d43bf494d90e61ac44a64d17871621cc35888468f5704ac3d549cf9136273a689c44108862192515d0050d4506564c98a2a831f063c0ca848c99f3267c51b89f88f571b4c3d54c218cc628dc246879a94572dcc4454843963228aa41cc8431072396472d8e511c8a) (ReplayFast.packedGroup 6 0x1ed264fcf2b0c4132360218ca2863f0c7c2154bed8d962fb2642c70b0bcd2ace022804312491ed63da8bc8862b0c54152477591ca2aca3b7c76f15a21d94409877498fb179c71c4c518bce1f92624c3350c871234321463b8d0a18ea080c73f0b1903fe07f810102bd30364538dc497f73fc47a78fdd1ec6341a321c3a9074a0a0c3214bf19cee0db207dc3a91afe03ea5d7cd5d179a2f3c6b98c030df52dae04783a6945329645ed46978d2e1a721e8ca2907a12c4e31589269567296459d8bda955b3ff40518ffe952f3d447b185a51ef12a1e3638a3b14412956114815a94a31dc468846479a820b5431f836e8c6f29b43c8894c88bb191c22e4243848618da1a9c35305a128ae5bb8bae94470d2c1fd80bd07e1288650688ed14091fce4538b1717022a623a4c7f30e91287e05e86cb19fa2f3a42fc85f0ee5284e5bb8d20931323b4586497f9cb2206472d495f979e290c3488718929b239464f49198f962532311c2df0c4519263b3864890ff0efc1dc888d198621fa092c6a30249245e40c82d88ec316cc39f876092272c5c4728b0c8c2b2d2c30a48c7826e185245dc2e7119121fe7fa8fdd20123fc4515812490a304d409c876517f518ee09d81390c261c6c62b8b4a8c3b18ec1c5861d05a920c647b8cf290473144307863302b119363b8864d0ca20b54309863f18fd13fe27f82dc86d30da43a447f78d76189437a47e792be315c4b1421f843e08c410c47c98c7e26222b3c7b50acd085e10f8231042d1d862a8858d150d0d4e1a986748d3f208c2c6457d8afa16045f143ab9a9a1d846ec83aa8d3737643b08bf087a3378c51043cf9bb21d846a68d4f0d3505e66a68dd90ec2353c1e88a23155a287c52a81790d3e0f3a34ccd4d1bb21d846a786988e9335343fb46958ec2376434a47479a9a21fa2cfcd4d0b3d0e363b0838c86d31d846ec83688df71d846ec87e68c8b1d846ec86448ddf1d843a346978ec2376434b46878ec23764624439d8ec237641ce43958ec20e520a8c76102a1179e6ec85e68bb337643b085d88c973764418400b9bb2002c7148e408aa3378c2a8458d9bc61632310cd4d1e81177e6ec8e268b73376471245af9a9a3d0a291c38b161913fe45c897918ae257a259c5df0e3111e631f895888bb192c22e8516877b204c509438f82121dda1afc6bd108d095e5e786b114861a1c30a41d99bb235343b0838f0fee30e41de41259bc620943e440c994de24e2051cd6d05ce2eea028c8f700a101c656987691535014609280510b5e1d2453080bd179e1b2467c80c91176147c2dc828f04122c5c0428bd300e229843cb87950cfa13f469b848d1bea02aa038c0a3161a123416c8071067a0ce40554071975a0ea44fe89f9082a269c05e80c9051e2f3c2468bad0bf61efc10882090a3e379c53085b9041a2f440388abd157e2d9427f857b1b262faa038cbd10192147c2dc828f00e208240fe86c909661bbc0688522824b01442d780cb010e07f45e987bf122e049441b871d17a21da412b41258d922f3c06488bb14c2014406585af010e2f4c3df8917162e1d242dc820d041208440fe8b0d03b22f4c2d78a610a3e0a3c5e780bd017202d457681250c120cfc37d8337162622a41b5835f0ebe33842bd8bad05362aa45b289fd1b6212cc1508a09142a2b4c5e7863f162e2c341b78621167a244c5dd8be517a225fc0fc887117a907665ea887306ba11e45e9800309ea07640c38bd083b305843b481d90ed22f4c3c08b7488f321440c38bd084af061c0b041d9902a3622028ca51017a2f3c2c788c70e92032445d851f0b7201c405e80b5041a082410881fd0d92036402280510eba2f443cf8123123101465e78bed162e298467c851f051e2f0c51d89f90bf631dc4d3838b08f22c3405181d9005601442ee41d9962e2984147848d06f630b46a488a9012a37fc550892904ae2aa41c081d909660b741738d6c824b04946424a51817a2f3c3648a19147627f248cc14302f9028e28f8bd1023e358c051817c918f22ec10885b901920aac27d8bc28e9329843a48bd2917702f45e78a61162e2c0c3cb8795147634da435cb190f222c0a434cb2f02b513fe5ea887309fe12345d847498b56166c2d4867b17a90ede1db82d88b7302e405a820d119a16e405c80b5119a29ec3a489a901562f4a3a4c0011bda0e2c6fb88ec8b7318246b780771c062f422d7cb7517a5108e6b684aa84c7264c45d40c9979e02f40648ded18d623dc4d489a7071637da064cb170d9202f41048bcf18d626a44d38bd1071628ec47b89fd14c201c40fe8b03161a2cec3778609051a03243a28c0c81931b2410480bd14c22f3c63589a713520e2c47b8b0d16762c0c5e88d09132628ec4fe840f067a16e403881fd051a260463e874517aa21cc06486411b0224f404485dd084616bc49480d91152014452840c9979e28ec5308c6b134e26a41c588f7160631f41468b0d166a2cf459d8bd11a1227f4207899f19ea07e42f5835d012a098c15c84fd16d616bc06480d91be212a408f803d09191bbe684840f05ca048c60b82d502fa3214320836f008a1bbc06c808517a62be45ba8e088e8b16a46ad45af94d61f4408d808717a60cb45ba875f106e35f45268a9f02522acc65f442394d624645e982798ebe3342131c8e30f1e103c5048a15147620dc131836f11de)))) (q (q (ReplayFast.packedGroup 6 0x25b449546879c8a1a1a3a4cef70e912f5e21f8db087ff0ffc5eb4971917e25c265fc4fd16c1065e21f8cbe832338147038bd1032e064276bc33d066a1e2231ac99f0c6917d650b899f0be93b5619e83af18013b4e2468c009da3061c02685f09b9b12344688dcc8f5f21545b787ae9d9f260c2ff4ecd8b86172c5f14ecb91ca2c8427a8da09d932f4c5ba87809d8f13ec5e14ec589ea2f0a761c8eb164e0b52656c6a315ce32b480346db97aa049c36d45d791ca175a053c0a706553b060938bd49d7f1b1c4ad49af935e1e8a75ec0931d39393e4c98e4e9d77047416c4eb99a7e05f275bc8c90301281e1188a069d6b1a445ea40a7814e05ea759c7bf09353ac62d38de698cb1c5c63287149a4b1f2c6924eaf824e32f2756c2d1009e128a755c5d309d506460c882d8816303440584ea99632298454c44c5899613145f140b1816212aa753c04b05b11dee148877a86370b6418d8ea5809a0c4a573cfe90ab62b9a367ca8f19c102662cd80988d9b1b3c3668cbb05f634b43bd4ea3823e32f2681cd031ff9187e30f82d481df03bc0364ea18b362efa74fc6410e253a765ea859d024e074a61acbd50b3a30d274dc4fb0dad2b6e3f08adb0b711a9643986a48023166c0084e99897226ca74bc41707e132d65308cb49d2b2394291cb1714b2148a1ddce2d1c6e0eec5e94e938d8e3852748cb6319362d82747ce6306e11ed63da82d09d1b198c4fe4e1197b238423acc76b0eb22932745cb1711ca2c2a744cbcd0c561c8c37b4e87871637d24a2c94517a93a165e788730c293a0e00d8e829ce30b1c7384e83802e00745454e819e5e16ba73fc29112b12ebe5d78e7c8e7f239439f463b8d6a18ea73ec7ed0e622f4a37dcbd30df61cc43f64e7b817a295a73cc8a712491d2678687010e9133b671b8cec983b2acc60e4e77850e0a9273ac6850b2d0e6e1cd838886bf21341af4e71858a39c2739c8d7151539c63538dec9cdb1a2c3894e3189f638c2735c371073138c60218e309cd321341974e61885213fa2f1c6c70bc5397e21489790c7a10f272ecf79077d2a5e54b83be9caf2fe478c4e558456363a1a9c45106a5317e62f85969c9f2dcc5cf4e4b8ebe2a6a3f1c75f15310eee3f1869487270e4c1dd4e4982e61852723cced17e109266c382491b0938d60a8870a9c233c646edcf2f0bbd203e7ef8ff12016207c2d98393101e0eea6e1c63d0e2903ce6c380f31b091f1e53287c70eb21dac6df4dc18f6235c266fcfdf1fe2402c40f85b307360e24407c101101e4014803855b195b3f544034ca99dee1a825cfca5b19592ad67b48f7c93670a442ff46a18d421c0464f458da00a16324c7cb9f136524667fe8caf1ffd239e5cc8b868d73268420082d08c3b1ae408c861c90b7102455a40118022003c654463b8c762f3a429c1ab002237023e4c853123104be095812f19bd1abe47386af0f910e6642d839886630cc41cc486190b621823a3c33110c10e6e2a8839a872715441c945af8b5e1d1a39cc5af1ea9177e2d78f5286670ccc2ef4327864e177a1b8ce7d06e116e670885b88c9b19345e7472f8e721cbc39a8737131e25da411c8231799366e1548dc299cb238c6724d35985a366a2a1c12b0a8520c64c988308c6f2cec31b47f78fee2f320ebc1d717a9038e5e6803d01e2038a619cd35179d1eae08c87aa97bf04e45ef4b2782562c9a5f3c12f02622f9a540c12b1501297e06e8c328cdf10b427a8b448597240c16541b181ba06c2229ca7b08a516f64ca866e87fb16f41fe4a5194be29422b3c66b0acd368e6ed8bcc886309946d142bb88620aea66dc641047217aa3c7c8e70f1d305e60b8bd091a7336c5e741e7866e234a087c769021d05be0b781e68d3b38d434e4e099b0e36147048a4e99632f543488cb084fb09f41304e41979e21cc12b46878d0e1a72709c8f7160135a60e9806303b51a567098d6886db1a541b647b3962e229c54c478597aa1dc43d987849c7f055c16a4cfb946a33ea1e8c88d07a1179e2f387e29c6b38b43434a03941a23b450145f591da28dc2fa4d63a00a1d8640f880f0ec12ae655c83be97ef358c582415d82be2fdc0ae4329865216e269ecd3d0b7126e64dc84289ac72c5c3ca879711d6358a511c5d1144538ce53d842f1425384e7098e629c630fec179436785220d9a715cbd11be62a3c0ec4e299636218c61f4e27844638963008a8a9c47304c01d4e218cc614f270fc8ed0e7f29845ed458d8b66203c2a8873f073616341c4458188262f8a0ccc19905b10ff6283858107fa08ac2f247bd8d161ef270ec1cb136a0b7270dc5d116c22dda70ccc5d05fd385e1de87869c271cc47224e0f9702380a704c0050491380e4c681610ed22a626ffccd5091e02e435349179cb2396c0f4c1e9122d07b672c8e5b198a07b40f4871e9bfb015c06d4df591ee2c1252ac18514a928ce2cc8ff49447105c1548a2286cb19041b24661902e28cc3304a518f6629426f8c63d18fd32166ef8bd11be62a3c64247b98c121ab2310c6210f7137b605e86ac9bc700dc5e64dd99e2a327a6d8ca7b17b50ede6e98d7f076d360669f898c9adf29cc53088e517b5358e30c8b0a9ab70cd417c879a9a9f010c6fe4d4d866a0be41d440ed81da33ba6a4ce7b06e134867fe8d6d1ffd338670785b8960b2c1464a8b008f6b304c46c466f8cde) (q (ReplayFast.packedGroup 6 0x2c5c02282e7010a2c4c1bd87650bdd39e65068e7894bb29cc52e472d885a1cb2749c76716320a12695cbcf047208d475a8712960329b459d8b00972b2e546958c7516bd31a6634833e9cab298433d4e318c2e2e1a37ec129024e1bf259fc0cb01a60dd253ec32514f915ae59f856a9c5328ec6264e078c82313a2e3c5c70981291e3358da28ad7291c2b54be997a214845f44c5398a624b2702c19309f9130620c84c09a9b35345e987be9a9b353419a843b179d35363c88bd109ea352c6a68aff0f2e1e546e08bb314320fe47498bce9b83185c2c28cbe9a9b1e445e882231d05352e086818302b9284e4cc8a128d0308e4439817d1e4e1bc457c46698cd21a043334d17803e005c19e848d1859324e09d813904922f3a3b1c76315c62a8a641caab154a144a60cc663061a144a302c5cf0c092e8e116884d04290cce1998e05064e312c6ef8c191c0d26162d58ba286c72f34022836283bf077c5e847b58bf226123aacead17a10e761ac87b486db0e741b646958f96345a096c12d0ea90e761ce869498cb0e7478348e7933e239a30ec12b0c39317e08c8d4a94bb3b445e84a259dda2f424b8ca5d12e1230e52e88c28f5f28943d746a58d4a2f3a566c2ab1d352a1e2068e54947f0acc7184a3590e637024d5cb6519262d823e7c9a90f9d19d65ea8c5f0f0d0d461a88674933731945e742c1858228fa4bacb711c51214e0078852825f269c09745818b02353249cc9a913c901de03b8bce904728f459c856a8ef32ccc4d5449f81ae0562212c425045a208a03bc3ed17a201dc24f83eb1b2a1de4481897509fa28ec4cd8bd107d6127c49c499b9b562f324bac7951bed02b605680af0951225652582d08ef3240c3cb8df6893f01dc24f802917a2049c11a832b1add127e537807717a202b405781211c3d0976504877882870bec543412194e62cec2d4849e80ef2f441f583ed058a0b1c03b8a6f070901de03b82c7058a29ba081cb3b122502ee2d4860080ef240c1f68bd11e96048417283d5112a32ec03b899f146a281450b8bd30f7e320c2d484450d06148405d82351db902ee5e680850286266c0be85f101d6336a03bcbd312060f941ef82bf1e963d4c2218bd1024202ec5ba87bf05ca040c4678f550ed22a6c5658acf159a09744f984fd00ee2f3c43b863f10de10f47a2896d109e292212ecbd102423d5405d88cf16ea040c3b48a9b15a21efc6528b8f154a2f3c51d8e5f0bc601dc4e2825d12e902ee53d8a5b1ea901de5ba82e517a2225465d81210ed201dc0848f5514b62a6c5688f5714b62dd43df8291155632945b284fd017618fc5e74f5796761da43df896312f610a27aacbd10b52148476e809100ca0e927a9c23517a125ee4bd85b51d913a5659d8e94912b22544744f4b87ca0fb448188af01261d4c5e880871e962f3a7a6c5a70b2a34fa7a5c09305c228ec6348cc9179a2f4c50b8dab109a269c11a87f705aa3d2c43986da9e972f4c3ca8d709e9312346e94f458a2e17f421e4f43938627527a0ca6101553cfe52d8b75138136be5b78dae9e7b067416e40a182fa3c9c0504f3ba00a049681e81249e73174c5ce4f37886a274271fc74313a119664b68658848f091c71f4f3587ee0fcc69f4f338f7e2dd45b24f2d8ba6344c5a24f2b97a62dd40b9473b8e762f4a368cbd3109a211c368832c99df013424140ed99de03b4073860a9d8b22a449445ef915217ba0a1c1430282036a589c3790ac20dec30b88a9162e2a623b5c42d0ba60afc76247558ed61d524f4c42911ca2c4c4f44f2984ca0a02629cc531251351e46482d91a8e120a39dc6730e75352e478838b1a950af613382bc9b632f3461f8db09d772f44294823503bf17c40be804d1d750196039806503bd3c5e5368f169e4f05f4017832a9e4b1b1c51d82f49e470ecc1bc4f2182520caa78fc4fb1919349633184170e9d21ae530886a992f1d9c5ba82849823267c6928c971821347e1bd80871a3e2f4a78ec76716ea2a7a53ec79114f93c5e59d88f718e13c4e5e78d4118fd35966b284a891ab12fc46a48c39136230a3e7c7cf17913c465e68a1713ad3c3e06e81a316c93c2e3db8b9716c93c26203858b04ea0df2783c69517e13c163318a3507493a8e16c860b1d453bfe7bd8d049dfb15341de4efb95460a4425f85fe994b1efc6524a939526123277cca2f17c93b564c982731da93bd6464817c9de71d9c668443b98d61e543cb84fc86ef10ec16a84fd0fb901a603483769de3234442d4eed83063bb2777c4fd1a753bb608e817c9dd7020c4cd4ee38306061c46482871dc5320e5ba899f19053ba65e885291da131364718c4c9493271452482dc8aeb2c5c2ba4c9989ae3264581466d91c619b233ac44f0ce93b9e5e68085080603a406c4eb98446123a729c8ed18f227f45e68085196d309e75c8bd086ef01cc61383768d9f209c5e88df31bf61b3a542ce37185e394c5424c7991da31e2324cbd310ba1922462ca3511ee23144ac437780e601a41bb498585aa2e2c4c24221979a088444c48d789ea235a590cb21163e057a3acc11b0eb13b9620b828f1afd029e32080a69dc703ec2ff469598c2209c6fd8ce11c72176434a8bd2813f047c0ae809f09553b8614684410e893b7e3178b2d0f513b765e8817d19ba232276dcb1916053b660c3803d1c0536c65ab86f69257) (ReplayFast.packedGroup 6 0x2f4c42883ed0eae2f3c05e8bcd0d922f4c09b861307ba2f3450b89d717a50f7614b83dc8cab2dd45e943dd94b2248c16e88a31b890e7620b828f0a5e2e441cf88d1012a3a7c24143598f962f4c5308b751af90a2614488dc83cb16ac2d08b64823b04740c18bfc82430fb4364820d105602f45e68a61179e08240f283dd14e62cec59a8c8b167a31b44b08121179e2f4c3df8b751afa3b7434083590de10486432812114ea2f546f2839d1af90f7647281e504122564320832b0a4235ba1cecdaf18fd0d663bb876917a63cac5ba86550c2909a64728e5e83cb04a441580bd179a1b2453081e516760e740938bd483cb0fb4094882b017a2f3406080c303b60824093811f024621941ac826717aa2f3c43980090d922d2c14680010f9629841ee8bd5179e21cc5a58b1711ca1abc39e8b17179e2f544398a61026a04f43e382d504d207945a7852b186627346c4473d885220f21eecb1711ca1abc3d789b714960f745ea8873103610a429587c7154d0f764b08c530c8222a42ee88d9030e0f7407d439d979e2e5c439873d1591099e133839c907b32d430a482b97a6083436488f713f220ac5308b750f7e35f40288bcd0bf6269c1c5835f1a122f3c4398ec10d0120ae47b85fb0d9227e44d3838b14c2082459d8b0112b219045e987bf0a423c8469b863f179d051609181448e7b2b3c39e414582fa05143bb47d3882610aa3e8cf3f0e420a5a39ecad10c291b8e28b8b6f187d1b4631e8b128d4b18e44ea41db83b601445e6468d809a061c0c0453797aa049c7938c351d3a018c7b542578082061c0ad422f824e190463684a31609076e5e78a61045e2f545e881271056083410486c9133e28dc47b8a0503b62f3c41e88410fa61f4412b88970a6e0b520edc5a903a6076c04a80630d4a2f3c51b899f000a225c0508a730a423424743883f0ad21a32352c2570c2620fc4cd8d091c0114de31f86e2852f213460b4295852a314a149c8c317a108be67e86c914362e641178b15017a2f341048bcf14861a947c586410bba21cc149895f0c7e32c44d289a30a6e091c3684293979e21cc4af87250d2228c452188b713a6276c149829700123044615873d05d933f60288bcd133e33ea57fcaff146932d64518c528d4b32c409486c918da1a92608cdaf196909065e7869110e60902550c1a912c508be106821115422e6450d899f182238c419c822e962b20ac05e8e41179904de09d813713a909067c08a3704823cf250dc7b117a5230e297832a905720ac5e68bcf017a1b244cf8cfc9057230c5e8820d041224145e987bf16ea3d54795865d105630d2461c76517a509f6132827c90ab0b542fc88c2818f29ec26c80c68ee72c5442a8a1b16de1dca550caa117a528c65e7872714621c62636c64114e60caa550ce130f7d2a765508c6d15393e863b387a89c27384c5e680b9016a23347aa4e139eaa3e9453d820d041210fc5e78a3517a22f547d08127004e0cac5398e129f4b3e943cb8795133a33ea528c79514a13e9606080c3119a3d527d1c32b0c8217aa790cf211a213e8646680591d393c9659d8e12998b28d45ea43ed87da331406180c1130533de345838a9893105c624454b8b56152a0eec0a103b933166628bce960323dc5804cc580a22f342c747e591ee1f9238fcdd10e3e33123f2c43b16010fb63f283ed19ee285c0288bcc99ef1b2428e8bce982f19cc6d14adb8c82305a4f2cbd1030e263401585dc884f161421347e58fca2f3a4c5c4f316891f960288bcd0b1e08343f281e710c91f963f28bd08d5f1e5c357468d934a1a324bfca79064a14dc34640eb8c2e16144d540d981d6021406c4707831a077a2b2c7bf18f2285c38385651ae11fa65e8818719dd1f96084879e8e070cd44c545658f2e1e5427e85650f121c0c4f28cf6834b19ac0d2451d91c614721b6c69b1c5a1f946308adb07762f4c3f4836d12fe33140028190920321bc1ae436f91ee3c92128c90106dd092e12582509f3f18ac31982dd1176380a7cec58517653c8e0428f2299470b64464803d19453e6e63d892684a3094432e4f9985221d2a4d9c961087a26ca75ecebd17a93e5e4768df69de33bc40ad48939126337a7cac38b16053e4e4d489a70f153e4619581c90c850a764ac829d12c13e3e5c585f913f93e363058d6d1b893e2e5e78a430d493e2628f843f0df1109e2cd842682432f4414681209f0f2f3c3638a3b03f13e0e1298a4c936b048c28544ff94b602aa18ec1cb136a0c7427f4039817200e468c4bfd97a205f45fe817e9f032f3c3488a3710e61b1c38c41d580c201bc0ea4d018f9634027bdc6a70af53dde4d389a909fa1b4c6224f75933e2e527b9c79117a208d410d4ced834617965e98e2d19d9089e11385e49eab29847aa4f6d850e0ebc1d14f6b8142047c16c4f659476238c6d54f6187f23052541ca151412205a533ca8314cd230e4ce88c29ebf0ef45e94f5d85ca13f2705cbd51c861cc47054f5986722d82594cbd3065e11745be8b29187d3d5e4568f5596ea26aa7a9cbcd04460fe401e83ee871f0b1c162838f115d3d2e59a8b3d102d0e3e091838e9e8b250c1438b7a9e0f0acc7554eed9a7e057a768cb2d1de53ad63638bce9d5b021c1974c2597a619cc6124e9b8eba1b5a589c96d08792a4e5498378871f0b443a1838e82c7060c08681628bdf))) (q (q (ReplayFast.packedGroup 6 0x20e47168e3a95a3002c71e8838866f14240b14289866e0a22567c00b107238b471d4ac98ada3af446642af856a0aba553ce1906391eb659d8a288d0f048c3d646458c8a1a1a207cf0d1e2a1882157c3f9055e010c1f740df979a103c06f49638a2e2f9459b89628eff13d427546879cfa1a1a11fcb1719a107ce0f9823f0efd1a661d78cb8879f1a641e79006954324a449388a9191d0d0e28b85fd12c50236040808d068606846854a35942a27f246ccbd1046a068c46c425b8d8e38a2129c25304b6165a518c3391da5286e7ad8aba8c63166c31849ff96ea296c79f82dd18f62f7a4edcbcd016e3baa013c7b11092009a4e9caa112b12736192849a934b2f543d888730395268e5478bd0931f173c66b497191c6269c4b849898b9e10fc2bd495f915209ac13c42ed95960bb21e4c08f07450f0e1e483c31a7d245615985cd09d5242e485891512b925060048e96926b10fc750492b9d66326c693490594de24066d982d091ff348c5df48dd8ba62e9a307cb6d0c1d23665e88bd50a42033a463cb3316222c32461c48d05b20a1c1d448b9827a35aa32dcbd310ba196a45bca730a422c12458c8f71b3d21ee304887585a21d7401b8d188c4729dc1928a790c4521b619e83af1ba5219e19e83b3074d21465428d48908321346f145e9962e226c2f445598b5615645af482b97aa10fc06743118c820c4428946c9902e1b244c74669947630f229bc9a90cd1047608e8bd08013002451d8bce819f2f443798d43019e14da286c2250b7e14346c7481b90ce21ec61c8f188e6735cc0a88d3d190a1cca385ce2d1509099613287ca88e73184385446b88d611cc0ae43c5810a0f14201837a8fa30a1c2ff47cb8046007476947c991462b3c54e47af925625b43158f9a8ea737ec67041b997aa39140dc87528ee72f3c6a08e6d05a907366768370837707340dd8e450ea73964675473397a638b41dd81a31c151c5e2b6903c8dbb0be460046c990ea205a314c0830ea5187616c848d050e0df406885fe8c1b3c9c57c817c862b008c00e83148b6f068c5fa457997c6131426a4569979a184c2bc449991c6178a249c46f0a2d09ee317827a802314bc00843e99a7e060213bce511ccd082656b8add17c901ce78687011bb1018e0318073074907f620a83ad1ba5009e4368846801301645ea8027001229445e941ef871623ac6fb400980122dd45e9400980b22f540138051179a1f2c5cb8a5b00122da44d484fd117223e430e8bd3109a05cc61282dc83b728644ff85f713523e3a0a2c3351e9101060c380410c51048645489e282171f445e6405997a2016405e8bcd0012009c45f8c8114b60a440ed820907d20f8c6e9810b11a22fa2085cbcf1bea3a1c47b8795107e21043cb89a91c0a178c1cf80950ad222ca055c769118101660138bcf0012320452d843b122500ae33c86fe804f08241068009052200ac01380510d9202ac47b89f904ee2f345e7883d17a5009e5e88bd50e8a2f445ea86db00b2009a055c6c900120a445e8802b1a261d145ea8051179a2f3c43980c101861484108820d04120cd4055800905222f4401586c91a261d145ea8051179a2f3c4398b4b0f5e1f2c1f6820d0412240c1598ce90f3e2b6c482810b17a63cac2db8aff16ea3272055cb4514c22cbc27d88e501560b440008ccd1152314c49a8937122633dc38940ab828a2f42015c051179a2f3c0558009005609dc1048d6f02422f3c43987cb14c22f4434581ef186619044a0894b0e4a1c9c1958b0b0e661bf2090c38b146a2f4a055c6c9041a0824090402b8d920834104812114c2303c0158051179a2f3c53988e5160a02ac3e580090d9222c47958e8481570e2c2b38bd280571b240288bcd01562f3c439820900120a4424c8bd10bfe0cd43e487cb0182030c53081fd0cfa12a4094812305a200042498017003a061c6a385dd0ed219040158dbf0e26056c3458b2f0c1a3e52249c1db07c603ea055c6c9041a01445e68a61041202ac3648051179a12645308bd100120a445e988f70bf627e413b838b1a12350c5e7883d17a902ae24980ab001209dc0288bcd179e20f45e940ab81562f4a249ca6117a22f5423d86db11ee124a24cca7b00a22f34004820d04121b2463c80c3018223345e7812110e623946f58df70f2a1e5c24c82d504ee02ac5e94499979e1a2c4a5871282432f445ea86db024e0254472849880130824090800917aa2f4410686db00b2009c04a81270d9223dc24ccdeb1bee31b441f8712804f348c01384a28927025404885fb13f2269c1c589fd179e2f440938d09045e028438b80050e461b746b5881a80132f3c3e58bd103b601445e6812114f6082436488731056030c0608d13119a0cd41f18773001223fc41e8bd2801300244de88510c8217744688499092a124c1d44499916e29ec6be84991b5e3e8a45bc32b093a0ea2428c8730f96234c2f587271b5e14ec5b2482b8d9201445e6882b11fe2f4c41ec84d0d2a19ac3e7482b8bf627e44d3838b146a2f4a40dcbd30f7e39a23d7c135118d0a5e30982968e7b024468b46af91da28a2340c0911191026e58c809a8cab23b42914315891a09bc18a43dd96e630321cecb17131104865e881210d9231e40288bcc86b32124480412182420fb458b83dd06b2076c09083350d922f3c439820907390f765ea87570caa) (ReplayFast.packedGroup 6 0x2407b8c1b0342067c57f808d17a603740d1892b067e2f3c3ae804b17a214a40278d1914da022419588410c6a12340e481c7185a0cf47488b7102b635341ae886f028d056e3638bcd0aca2f343198a170a1903de07b86c7179d03de5e780f700fa002419d87a5010e2f4c5e6884d011a15946d140f7886e002407b875d05a22f442948235009e346411b821c828f208c47688c70d7d03de21c88cf17a102365e981470e362f3415f83f10ba60cd44a080f7131e2bfc53681c109ea21347ba81f707e60fdc1ff8bcd066a105c0498305011a2d2c1ad86331ba60e9404e815b050616540cc41f783ee263c15f841707e2002419a8aff0ba603dc5368f75028e012c5e88529046a013c46b8f91043907de71f8bd0828f0afc1f885d3066a250420b898f15fe29b45e98f75028e0c14046835b1ba60a0c5e888c91d75051e15f83f10ba607dc2928a7d004a051c2ae4a7d801234645e845259c7e2f421f8c5d307e214941c28bd08a4b174c15f80c3018238fc5e843f1833e06841f880c3067d0fc60d0819f0ba60afc2d8833f17a214a40278d19046f051c2f841c18ba6169c11b8525098103de5e9871b179a0cd421b85d3082e0afc42e8b37087221941f883ff07ee18bc5a5874300962f3c3598a7d198e021c3948bd10a5208d40278eb10bea03dc19580890e0e190c16c8c05038202ca59bc4f5166e2f425a5c305010e14545e74b37857e14a47554b158d66285c4fe4aff8b522b6c5e8498f8346263a56bccdd02523442017cbeb005e3542211caaf084503de141831301ee374a3f0c7e10b7237cc23940ef919203bc16c486d9c5a2f4c6dd886d0e62391462847078e0e2f420c8c7ed03223142568cbcf1ae6300c3774acf882e007414181448e0f0ecc1d7870694fb0fe41ff8b4094a728bc5048a04947f1b7c2bb8b64946f2a3c6284a2b830e060c62449db866a2eca4cecb2d14a523e62cd8f6c88f3046447c8478931721ac617467997a619e45c0864892b718bc50b8926922f148475b4909824e142a02ec05d1bf905460a885b91be638d2428c9a318f9192e325885091f7209c435883904ee2c52478c82710d620e46178b148d4b23c4352438d96020e322efcf310bbd1ce679887388b5f3cc42d748dd9e5e1ce240dcbf9103523665fc8f1a91732f6440d488997b23c6a1b8ce6506e121b67328bf086670ccc71d400b8666002a193c3271c7521ae1938e3c904f0c9c005469b8d3638e23f0cc610fc1099e630882682a305443f0422f845e2f42067c0cf17a9076e1fc81da8027004c13348678026276a3e6c42d13151d663e68758905730dc738473d91b22f5238fc99f10cd1c6e15f88dc8d9f264c51546c1933e21b229bc6c10a6d1b0e4cf873c884f0ce4213462396fa3302081ca59020500e61568038825b04c4096460f933e345a2f2cd0d179912ce2598bce862329cc18845ad8472025438d450d8c1e2f32203c4070a190c5614183148acf04ac62f43bb94e630621d0c135117106ee51b899d140906e64718bee831f296c785405994c20eec02c87911cde37cc1998c610d9e2b4471e83311a9238b4542405980b239bc6f98333159e0cc47168d491c762a1463086ce80b331843678df3066638f456885e50776016475f8bce80b3159c1dd8c610d9e063c58f88ed161a29cc2d68df306662b4447d8e6b179e2f4411a8b1f11da2c34539846f0d9e212c3df8cd90d8e0d74111886f10ee01640dc820f09ca2cd435f8745024e1bc414381dc837339145e8823514e608747168e371c9a06ec0dc8e631e4e39646e88917091a06f414383a10c45179613b85e51cd51afe36387bf08ca1afc4118ef88d7f2f9431bca090a81188e63b83a280b328ec02c45ad97a237cc19986cf1c7a2b442d6823503462f3c75f8637105516b613b85e51cd5063e63086cf1be60ccc71e8ad10d7e159c1dd8c610d9e37cc1998e3d15a22c7c7168a851cd61b0c5ba8c610d9e38b471b818f179e3ad44ad418f9c8a39347318a7317a208d43df81270b5a3c9c3118abd1362063a361c8ed16191afe13b85e51cd5188e48b80b1017e28fa1ddcdf306660ca456886231cd6318464283ba8c470ca46f9833315fe318464245f389fa3d922b3cdf3066631843678ad110d637cc1998c610d9e2b4456b8623163e1e442f9884b0f7e159c6af8df317a22f3c6b98e0d1b0e361467f804304461cd4078871f1a021b0c4448d410d7e04b44848e09066e3bca35fc79114fa1afc680471f9be60ccc63086cf15a22f5472288fb0e3e0e641b88e631c9a38b471b4ad795fe0e641dd837090d7321457f839907760dc2349c9991c35188e6f9833318c21b3c71e8ad11cde0cc46a48e2d1509159e2b38df306660ca45688d7302a2321457f839907760dc22b3c5670f22188c3c9878d09fa3d92311ce6f1be60ccc6ba8acf02a20cc43678d491c7a38b454245679be60ccc4358e6f169623b459b8b1f10d62c0c3118e6f1be60ccc2b38ad70662352434988fa969735d40a886cf15a238f41988d491c5a2a12349c6930d9d2cde58f8b031352188a435c8ed10d5214641c8850962b3524198485190a20cc2589cb1f11da2c0a47dce3d185d1eae47d87aa960b2cd45864b0182a2209a57fce3d1c721c22376ca610dd91eae31f87aa95bb10fc5a24adb824e310a13bcbd51c861cc413b4ad78016)) (q (ReplayFast.packedGroup 6 0x1e5477784fd04c21e0c0918777096205ec3b4818706d51e0e5e683f9162e0b441f782e1008a0e2c540889b126e24a21b5c0a3153509865e683f9051a0b141308f2906d6011a3b2c0871d911cbe16388da8e3328244f7853b19490d965e687bf179e21cc363822314c22c5c6fb8b0b0b5e055c27e8ca517262cd44a8894b0bc62a0450a838b17921a2c06f872f0e310d8e5e680431376112411184010ea1090e4ee892506ca090c1b147519c462332388c64114e60caa387cb17024e2eac19547059a7e177237fc127046a35446b7832a868310bc1a041e385f62882003c1e3000d1bde3938725147d1b5e320812902f518ce59188168c0f179c436449f909a127a2e6c775020604ac1c5429782760a5a24fc78b093d0df6722837c80bf017c3f6424b8496271416e45a18b521b0a2bac4fd16ea2e7a1b8c3710e623a3a1b8cc7d06e113563dd879506bd0afe15f85cd1e6d07ae0f584d488bb0afc36b4317909a117418b865d0ce61d94214456591ca37da1a0c3410b0a343a1fbc84d16e230fa1f9c6bd10450f6658b861916050dc67228e4d00be0dc21eacb7511cd0f4e78081a486fb31f43d243558b522b6a1a3c1270a5e0caa18bc84d1651069646c80f680bf38b462840339702265417d86190fc500ae01986bd14222f3c38288730e221c3c015875117aa0d540a589cd11ee284435e89b113f900ce47b8033067a0cd46318711179d00ce476803304720df45e78873034a2f545fb812718d900ce02f834707f2289c1fb83d907e60f541e98317179e23440c181870d7a2134320870510e61c446d585650dee2f544d3814b0c6605147a682d500660e9417280910126232413f82d0893f1d9c76f437d847219042518bd510e62f3a1a3c8f700be289c35e89fd0e222f3a18bc641047217720b4c765153501a652d8f3280bf213402f806914e6285c29088ed17ee2f6c3358a67068e2ca443b8bce81af2f54048881903aa02ca04dca5504560be202fc31700d229cc1be80d700d205a40c18187013605dc11c884d00be185c24f857510e62f3a2bac16904722f542d081a31ad1127e4648dad000a021c3c18d391852068c5ea437d9e82269c4d48e8680d308e4320832b024e2f544398bce80bf035c468823906f20df413788c900d2017c5ff8873179d108620f84ea862f190411c84a317aa21cc5e7424584ea16141be422f862e0cb206bc2390c82177204dc84d01361bfc06b88d10aea0dea06bc2390c82177204dc09b109a127c04380d702ae08bc45586170e3a091427e8b61179e0c9438788b2845f08e432085dc81af127c043809b0d7a213430388d11156185c1b5871d0ed2347c19688d70842035c1178b2f1e82298462284fc8fb318fc27e4607847219042ee449f8136181c5ba849f030e060c6d68819047229845b287eb17aa02445ff449f847219042ee441b9e662d8c4d488ac8137213404d86ff083623442ba837a8837190411c85dc813720fc04d422f8086127a04dc8e10136106c6fa823915ea08bc5ea8873179d106e597865e813723cc45586bd109a026c043841b0ece24543828bce813723cc45588d10316238430386bd047221341bd88a9118a026c5328c951f4224543358d2d045e2f544398bce813723142c286170d7a2134320809b122a1f6454c8df504722ba41178bd510e62f3a48ac41b08421da4021822302b123ce11c86410bb9238641f88e081af035c65548e1847219042518cc5179d235e3828bce918b1c145e748ab91a21af4426837910b6021c2108705179d1bfe50b86bd010e1bfc3828bce8c0f20fc32082391156213446286170c0d15d650b88a90ae9231675683788c0f08e4426832f0cba19ac3af8d2d045e2f544398bce827b09d42c28374813708e404d8767163229cc3d48607090504d609a8139027a27fa455cbd111a21772449ca17162e27a242fc03d17a2061c0b04841942e13f424c41c191c20702411c99f03711e96726886c8edb3d6c7b1474389ea352a383c5210e591bae59d88c48d7f28ec5e74635885e18022efc6c707f2286470a45af8f2a2c0a2b2c84d148d01b60c3804d00d9149613b8e2f150900ae426802a895f0ce430240df810e1bac06f44a789ea352c7ce448b915e19ba14bc297179906e650b81b88873020c457412b88722f54098812b09fa34ec5e94439917e23cc5e88235179e28ec59d89590c82128a205c7ff0df61d2215bc2b70f990ffe20f87cc87e316647fa889286b716147bd433f9e9e3d1c506433b8956311c2574305867636e2140cb2d16fa285442f423796721db20fbc5211b050726168840b0501070644d88aa83333ff456f8ffe82b713ec48a41479d0202342d740f79bb6177c046cc391e29022601c82d081032f3c040852917a1020607b808d0112083c10585c10b9200240a3808102b606644678bd0833331a45e688ed1941056e66c8a7b0e86024c19d8cc903261c1c6164081867a056c3a180810f49056e19e815b067e1e94040c08117a223240ef415b919e2f420a3cbd1011a051c0468009011217242e0820f01ee2f4c1418cd903fe0cf40fe815b08721d0c63480930f4a2f342458087109a144425386331b01056e046828301121b043318009041e03dc4768b15179a31a40848930828f1b1c51d874e81ef022421b80f7001e0034004887517a103de5e685468113) (ReplayFast.packedGroup 6 0xd941d083f9066a19043df87950f2e23941e883d9064a029404387ce818f2f3411183f9066a2a4474180ff14f623940638a8b17663d8471380050c2e021c2d589e113d618f416e40ff87f20cd45488e830c16197c5978d4b15162ecc7b082870a96020c76785ff006e11840ac40a59d060fe419a8c150ac2060c0868d4b189e04fc2ee80ff0a0e14b405243d99b820efa1e8c22317990efe7418a910d322ecc464810d077e313a1e6c287097612aa1e1ce07030604341dfcb2117550e865e786c71c510d663df835886df28bc31b436586ca269c4d4838b1f2d0d966358bce86c7135427e43479632298432f42bf94e633c2063cd4b165e031c2988ae4819b237c06642999cb60e8472c4245866a0ebc7a28702819b0dcc59f80cd1319070e548872c8233376c380405d80ba190408c8127038608d425141c39e82269c4d48e87046a31b208ccbcf03862f5402e87bf04c6190431f87bf179a1b1c11182990a42313c19a83f916ea106c2d5811918ae3d045308ebf134e26a427e824507161d7c64480bd02521b5c0c38d9710522324143842315350a667a088f7134e26a41c583d8848b10b45488e24838701745ea8bcf0c7e315c013cb750f7e106c5c98b890d8e21cc7a08a610876385447b84fd06ba009c3ef8d9705320ae46158b0482ef1efc7aa4119972e01a202fc05f1e05040e1e1885a80bb046402e8641046a0d1a05bcd3f1b26232404283cd06f1018e0e181c7065501765e780b70232018c122805d057e2c5c52c87c917aa21cc4d280dd0c7a38745a889d480bb01745ea8bcf016e2f3452c811914a22c5c4d288ed048a05dc31e8c55020635345a989d482ef2e040bb8e791382052c15f8dc8848b1dd405b4243942a188a120c09502ad01765e6811914462f34021811900c619041118241159a0aac03d844f081201746654241979e02dc52c8f250875073619c8409008614241228e831b9907162da87808233018c0d180b717aa04620ddcffd1ffe340c5f98adf0e5502de03180b703462f520abc339091a30b20a1c8151ce902de0a18063179e2f3447686410bbe090405b85211add02de3ca8bcf18ae18fc31e81570e022f340a185df1e8e099c41380630d8e1f046ef87e110d620e477b870b10c2073445c859f0e660f4c06e82231e0219040e28c4f016e081403140b7865617740948123031206140c3818b155a06ec121859b06722344808843f0876171c10685830afe364c2c08413051a3b8c3cd80b7178d090e0c38fe91eb6166c19c85a511a23e747b388831faa3df41cb843b1a5e3c3478a8c9f14360efc66183d10e2e15541064241916e081462785dd030e166c19c8f97087e08342aa41bb90e61b1c4768b17037619d450a8a090cca204c12086c915aa282a106cf230c39078e4768a6109fa178a0abc0630c8223dc5e7863d041a2f3403182230c82055c1b181e2841b2f34204804301ba22dc1118205065604a4093811f17aa21cc241820d030e019c16c8005077a19d42cb8095067223e206cc0d91799078e5e68043081201740d582af18de332a0abcbcf0875050e0a1806302ae068c5ea4143962e283447688a71cf224b40a581e3028629940a1893d0f2a244a0f1c8ed162e39e40a588a7141a24b449e893b048629945318cbb03c5090e4768b171cf2052c4538a0d11ea090a0abc157179e18fc2de861882af0dbc1b2815686df0dbc5e74157914e2c5c47b8e8b02ae16bc4a589510d9a078a2c8c47d1a9d0bb65998b0f05d9002600488bc8703014445e41818a4206021b2c521087e056a0abc15718890d264a38957161505de4538a0d02ed06a659d865482ef06a40bb8b1711da24ba0f7c5910af5018e4768b1700c62f54093864114c22eac11a832a80c7018c4718349162e29842d78b0b1296254447485fb03dd0d2603183650232018c53083490ebe2f3c3ec8c6a86932c5c5ba8427069218fc5e743498a4210fc2cd83490c7a2f3a1a4c23f11362a7c14287b104c2212442783490f2a1f1c6448ad705ba22ec36b41198b9a294408c8eee8693238c65d8b9b09fa1b943a783491472082416e436591c625544ab894f0bf623a4530838b0739075e6438d2482ab0b741c08976814f055c0aa884680c7018c05340db977625da053c64117aa298447682350e1d018e03187b107a9018e2138bcd014e298403188a7162e09e44c988e503ae29844728b17175610fc0ad859b069626245ba8bcd017a036a0ebcdf71616055c4a58ec30f7a2f3a053c9b117a9018e53088e5162e2eac1a5859b179a19041fc806314c2239458b8bab0b360d2c32080a7179a02f42a98a6111ca2c5c5d58b7503ae056c1b241d78aa6166c1a58b7501b5029e2bd89891bee16bc5e78c4f02ae23945eb8bcd13760fe41a584fd04462a4c04387cf0716252c540406397aa049c031812714c2239458b8bab0696166c3208989014e160c2bf85f106560624468823d123e160420982870d020e92031c32b189e17c411e81870eea1c640c3834b0aa6364c57c841300c6075a38ccf23119202c451845e3937a1c642f1436b814612c2130ca9b050a292206dcbcf179a0fe453088e5162e2eac320822306ca18fc31e8e070e5e098431e863f0d8e21cc53087bf162e2f3457d8b35127a211c013884f0e32249c4968499008a228c27e80db077a1d7c3b24261961a))))) (q (q (q (ReplayFast.packedGroup 6 0x1af450b85f7107a2f3a256c005179a173c7a089a7107a2f3a253c36508ee1e7a163c58f179d0b1616280050ba619ba162c077000a174c3378bd5000a0b1416385d308762f347a089a7107a2f3a232ca3b189a06ec63b8a90887b264c679422789e2162c206822688771a9c21342cf9b0e361467f82ce87b313cc7834341963e0d02079ca4f099203ca11ec23d0b8d0f464568e4a877f16a475781270a420bbc306894905ce244448789b887770a1c360423383aa20320a6cbe90312148433e81271e4e16a45a2860d041a13e40a68ee704650e8659d8d4d07390d5e21f806914762b0c55e851283ef10b42d48287097607da1a1c8e3147615ac1218a5b16ea1efc27f806908ca145c21e863f09fa1d7c54d8acb154a2aac1a141bb94320fe428e41999a0606641ab81ba86ff3bdc78687011c210d8e214874a81bf11cc3808f0d1dee31443f687490ffe201440390070d4616cc1c981011016037c0bc435392862ed45d94341941a19b219bcf0100e508ce757810504650bbe32084a2855b22a41a942a39d06129a14ec4f9150d0a664b787e6852f0cd420b8ee9023a190a12ac01117aa1d5c11a81a3088e2c9475e82d08457088c19c85850d322a2a114ca2f141227f209ccbcd0d6204e414b41cd9eb60732077c32101dd00ee0218363009e0ab401d41eb891a198c72941cd914202347b3417d9eb61694440408d91ba023439c415d99e2352a090ce591cb60a644178e608233088c0e641099d7e2f3a06fcffd1ffe33fc6498cae81373c34380836880633c3472b8118805702441d98c2c800b037c2d4802b179e1f9400280df046a28ac0938bfc8057001406f87bf0eae14bc14781270b5229ec2558b75027e08d414987e9144a0c3c07d4005800a1dd2010c5d10681001637688e5179e037c2d4812700561efc010854912ea08d419a800511ca2f3c0108549066a037c11a87bf109a25d4093802b01360b9c04883b31b4e1e6c148866308320eec4698959053a25840be8b3d12d210a428b86df05de00c412a409b81be00845e782350056159c2d48127077e29cc04d8bcf004200ac2b387951081026e3a08a79108100165ba8a61162e35bc39f817d1e4e19f459e88d1000a02446d3879b0522198c18b8960800b230c4648663000a0a1c7b684ab012a13344cd8da9153d00c679a8b4c804323946fb8bcd08760fe419a88e501be00ac3ca879700620b9c04883b31b4e02143cd82910cc6106420983bb12c225641ec842915d6026c04283b30042007c00b83f9066a16a409387bf1522266450988fd1c660ff4379874d13ce07ac235409b8a1e2dd4090837a80631e5c3ca8bcd08760fe419a88e5179e037c2d4812700561efc0188b7514c235bc39f89bd167a026c11a80de813705f479388c911a2062419b8005050e3db4058809b0742198c20c84130956025441982f106fe13344cd808707ba0cbc28c87cb06ae364c1518f32813716a400e8023050e3db446184ab0cc63e344c3889b1a8100c606f81270b5210ec4728bcf005600c411a80de80630efc539809b19e229ec08481270b520efc53988e5013633c453d80bb11921774283851b0a5a2f341fc833513ca012411482f900620f441488a3b07b1042630584ad052228ec1ec409b824e16a41df851b0a5a29cc5e68d4b0136007414384d51965026e5e68d4b07f2232416c8a8b0bba057401e8053009208ac114809b0212219c01884c705a113560a2896f1b79131e4c18a4a8063182c07684b900621f4a22dc469156d10ee4728bcf087637da227c98314e90f6657b8afd12b10f462d483a301263b3a1e1c72918fe07521bfc37f06f6364c50943a18b52049c0be8f270cfa0614464828709560e840a243bf879a3bd21d0c4c7083216021c8c413072212aa0f5c8c9030a34fc25c857d03d508ce69f823286cb10cc4da436380221ae2167c7351c4e16ac57282231d062f543058a8b0a1600140948e16827f0cf47ac40df94c2037c5e78bd5147623dc3df88731ae21e5c09f40df94c22f545e780de83c70ecc2f740df979a159421d8837108a1e5c4728b170b5e1cfc59e8b75135a088c028887300561efc51d824309fa078c24c82cf0bd61dcc39b83570a9a037c69c42bf9d060fe419a8f9d085e352c15f8ae4869f0d2c1a7888a868f21a470143378f7e2dd45308d6f1afa19f446142e191522aca0dbcf031e2a1882052c22300860cda015cbcf014a1efc0158d71109a1e540538840827f2dd43df86b106c620f444b81730c290296052877481ff010c77840c791be2632052c0a50f220d1a052ca61018e0f4405240c78cbe2c5a052cbcd06ca031c1fc833514c21efc5ba8d7d00ba19040528d6f0be2313c0c380ff0a9e158c10640a5979a0d9406383f9066a029453087bf16ea017409f856301fd04fe3208d6f189e2c5c5e78bd510e61e5c3ca8a610f7e2dd46be863d01fe153c106818710be1b5c3b481431736362446540ff8f2e1e5465f40c78f2e1e543df836500ba298434940a5979e031c31f85a9179a0e841b283f9066a2a4432080a514f60c9405d82e1119217741118e8315162634305813f006e292c0db8900814b031c1d08365179a088c2d48bcd07f20cd454886411d060294305808311ca0efc1e18a8b050e02ec767846108b6186a063c36507422f3c3df8bd510e6031c5e78bd5179a) (q (ReplayFast.packedGroup 6 0x20747b68bff1d6e01240f440898106088c0288eb50a42081411d82310f4626bc2d68bad01c603d41d888d1091a044c04f4081800a1394004404590e6088c0288eb50a4231fc67a81f91052265c04a8f6d05b20ba408f867d085208143a586290522348c25580371bd100be5e7858f000a00243df8445179e213419e8a7b16ea35f401684410a42174c38d83f9005e001400487bf088a21344d389a90d2a2f3a017cbd5046a049c06482ef17d60b7c1ab88d1108208bc3af832d0162197404380d7119100b65e78bcd0b1e001475a8bcf1e2204e4004843f0f7e11144d389a914f610b45ba8d7d16ca2f344268441088614842e989f313ea00b46cd883d13aa2c5c1c58b0d06be2f544bb80db06b20b2411c8127054212ac3718291165500b60028009087e1efc22289f3085a2f3c09c8eb51e222fcc6ef8c4b1aba1f844358bcd180635cc34d8709104e20e46e58a8f1be617641b8839914f6126c2d28f4716ea35f481e8fd50a423d6c77b88b90b3e2204016800500121efc5e78bcd088a269c41e402d97aa391411a82971aa200bc1b68e2d06fe19040f68f010d2e3d9c46980730e923df41a18abb0ffe0e5c7f4887e804f248c0b48428804b0a2404440098012001475a8027004a23dc5e780450446014404082350b523b843ab8745024e3abc1c08291050e29bc1778a3b0e960b7c01b896d037600b40048757000a08d41778a3b0e8a0a4428980270702068c3df8b751dc229bc16f841b05923ad412d81bb18ee1d2c2d482230486148403b823d062e0532016c58f0cd2042444c8067005a028a040c009008a01441118bcf000a148475a802717aa21cc51d8c77037603a42c7805d1f0e33d42f58095132e20a407e80051d6a2f544398a3b18ee1efc0048b75004a020405340fd81fa16ac2cd8e5481fb3db416c82e91aca10a47cc402d805a245a074c045000a3ad45e781bb147631dc5ea8873001201441118521004e1c6c074805d1f0e33d42f58095132e20a407e85ab0b36395207ecf6d05b20ba46b284291f3103a65e78bd5109a3d944d489a70d29029e004828f000a2c5c5ea88730f7e2dd475a802514c23d046be89a9134e2efc2ff838b02521f7c0a18cbf11de036a040c28f162e2f54290859b0c623e2404c8129028601a453080da80d3000c07d81570cc602540ce4045979e00143df800916ea00945e6897d109a011411a87570e8a0a441778a3b0e96144c2148aed14c22d1a022cbcd179e285c4268bd5093226a44d3869480132f3c00484ff1352269c74a4009808a068c0228eb5004e00940048b171e22042a022ceb5004a2dd45ea8b9f134e26a44d28a5107161a942ba4027800a174c03480270eae238c5ba820b004a3ad45e78a3b077e1472013c0050b9e2f5401385ab1ca9009e0028bcf17aa21cc02280690a42009c1748d651c0e0a447c38362804f00140ff821100d214845ea85d31d6a238c5e78a3b0a8e02040dd866918aa269c2e085c904160094074800503fe08440348bd50ba61efc75a88e3179e28ec2a38081037619a463b8c55134e21cc01281290286009c24880fd195e042408d863f19ea3c4c5d889970919009e0918bd510e600142e98a3b0422083c2e78a4b014e009a074ccdd01d2046c31f814b1e2503a628581090996309c074860c8297265c0af40e981d22032084cb7507a21a2207ec7991019029e16f863f135e0b42013cbd51476009a022c0050ba6238c04085cf0f7e3ad45ea852116ea08442e085c9041e082c0ff8bcf1476151c62a81bb134e01142d585931afa106c535863f1e26265c33e8eb510e633d404a88e318aa269c51d8c77051e06a424683a7082a0c3c69f8180808b01a45ea80050ba61efc75a808111c608445e785470cd228ec63b8c55134e08a4439828f0a4207fc0128bbf177a17fc09480a70286212441b87df0c8e13f407e80450296042444c80f11e2506a64398eb502461bf404a87a3184221d43ae8b1503b63c4c13e815f90520b62084c873051e123407d8bb103ae2d5437e40fd8ba608a412185cf16ea1efc6338f3309fa14ec31c8b2301b5029e5ea88730f7e082c08488ad014e1fa424680fc82132f5443985cf0f7e050c1218b7504163ccc5c987e9091a2eb45d8819d0b2e18cc06d40fd975a2ec43894081800a174c5e6858f179d01a600285cf09fe269c4d481a8804b0b140028109046a01f401285a900d20014084898f0f7e24ac52d82c5074101a67708eaf0a4211b423b84eb12620b4401484a2804b001408482c500fa08d41f681ff041e17242e085a9004a0014084898f09fe16a42e085c9041e07fc16280fd000a174c4c784ff1352269c3c587670102238c1218069171e2e143df8eb5137e2f3c51d886f04521e3c256896281fb0cf403e87431d0613d475a88cf091a132416c82731daa11c423e85891b16057c1688d3f04fe0edc07e82a4804b3b84757852101da129c163889905a2009425144ad95822932084c4ad000a14845728b7517aa1ec416284f51d6a29846be86010992042465144c988ca2f3a263cce31da512b6162800517aa296c72783a0858f00142e982c6858b0014263823509ea12b4162800511ee131c4c784ff167626a44d38522858b3b845a282c5099229bc01486fe895b00142638235041e12b4264c521024e07dc37881dc898f2f54162c2c5179a) (ReplayFast.packedGroup 6 0x1b4c6968337113a2c9c2178efa806b15b40cb80dd16ea05543c9878d09fa2e1c2aa833916321d9c0d18bd50b362f3c47b8a1f17562ed479181af179e05543c9878d09fa23dc5da8a1f0aaa0ce40d18bd501ba166c25f8a8d0486292c2ff86a7052200d409786d3171636d434587cf0216369433880e103e2014a0d7cea9192e22a411183731a62021c76488150fe232bc0d784b0832f2dd43b38b19154622a454f81550f261e3427e85550672068c5ea80dd179e23dc5d58bb504860dcc00180871d921f3c7af88970da505565308b1902aa10fc32f415581ba068c5ea8155170219dc5e785bd06ea2c643b3859b032e14bc14786f91aaa12fc5dd83370539065e06e81a317aa05545c08677179e16f458c859b11ee0a04028876706ea05540d18bd5179e16f45c08223147623dc06e86771632166c0cb859b097e2a3414b81f30bfd065e19b825d15c62b6456f8bbb0c7a0a741278129039e0a44254819703c109760d58c1f01ba166c52586090d4e37fc16f8b4305aa22d41278b0902520972140c341114e0b243b1812d0bfe0bec1488ec283c329cc58441cf96321d9c4e98961167a078432b81cf08961ea212eca730a1507ce4c8877a82ab29845ba855506720dd458c876701ba2f3c47b8a3b1a122c3414d8b3d04460a04164825d179e23dc028876716322dd42cd81ab03462f541ba83390ada155451d8223056e0b2468480dd03e612fc5728557149617fc2588609052204a44748497149a13f45c5868b02aa2804549425d9d52325c454889b18020ed41d9838915be32bc620872b04b90e262aa856d03462f540d580dd0b362f3c52584b10c1204a46988a4d0d1606ba12ec8570896145c12e42b78cbe15542b68339035a06ac60f82b7083e26047548b450c1237fc45484f709da272c11d86dc86eb0dd45c081a317aa2f3c2de8767133a186447b82c8856f0ffc32f4297885e307c06e859b14961a9c16f82b705aa2c2414b824e86eb2c643b38a6116ea3c7455181f38aaa0ce44548c010766166c31a8b7514c215b458c876703462f5406e8bcf11ee197c751800311460b2411183bd0f02021c1ba8bb503762d6427e86cb025a34c40f982dc835f068c06e8bcf0252047c0d7811b194e28c21c0cd731601094e5ea81c504a63cf21b6ca49077a21741eb878086cf29c45d341c5902a071214ecd2d05390d8e5ea86cb171634c43b8877c86bf17446f640d98dce0362044c089195d0d763598c7886b321c443c8be486af1b14452434385ca048c63687b4866f298c41643338eba2742196c78d17161d3a18bcfd515110b263628c5a858f1b4c31f87b4820304047b18db7079d0b1652186c50c7e34aa157cd570649033e53980ce854f29ec76d429d9716187a14bc12914e612c2144c521083e367213ec8dd0e01096e740870084b32c6447b8bab019d09563ff81fe83233d1c6838eff1ede3dc41e087ff079606443a44229910e08a2077c2d9009a03ba125c52f189d090e5728bb2843b0e5c10e421182d2084211eca8f0ea508be54780b084132244104422994820872113cf0d10fa1c0210ec88d1a3605a46ea82118736083e8048204841722346ea820982d240241c98205903e055a0ffcf79077107b6403900683d3166444741db8b323fda0ebccc3111d070e7b48f7e83533d9c4424181904e20ea005c00b107505e6413883882ef002c41c4169a07a20820afd03d1049055e81e869e82ab021c333410182f20ccc6258dfb08e616e471b87091a92371c6ed8f671efa346c6618ff51c9a36ec7808f15193e3d3c7b18f791a0a3f747f8900b0d460404005883910c222e42cf8881110e22442d983890aa241a20a6c62f1f3d00962528024822f045c562414b87862f3a0a1c5ab084500be2f8802e802b0abc5e64013802a004a09cc25517a104c63db83d48237050c5ea410b8d6e24e2011c023159d042608d8478820704c43ac40fd8b82089a07ac5bb053903ce3e2853681d30a9c14440e387f20cd40e140d798260722064c42d0a420f62003c0e7000d02de27a88af168902c61c68ce0814f278c5c1405180a200140bb89b1000a2f543d883d4813f02dc6c9810281130f1426240819dee0cda013c96d004d01761258a4c80a300145e78cd8808b03cc2618a4e805f05ec241812904721df2016c19f0866233a004c1ab0d0d00160028009179e00b4017842d087e29ec768889b11462dd43b38a9b0f7e11042218b65008a2abc150823910e621dc437898517aa2e9403e8d510ca61d54320836709261d2a017c00500122f3c016842d005e29ec5e68b750ece212c4608b2d1da22a6c3178511192e226c2b4866b04b2127a017c005001229ec2168bcf005a2f3459683f71da2226c5ba8767153618bc09c86b1199e3c4401781550e4e1c9443b8208808b212c3df835d1f261112017cbcd0f7e144433589be805b001400487bf088a0cf453d8b751afa00b411180511d6a2f3c290802f013e00bc0048005087e1efc222833d14f62dd46be802d1d6a2f3c785808100ba0114017802d000a002421f87bf14f60144220844310ea02045e78b751afa111419e8f0b10e6017414780891d6a1484041833d0446087402d8c2d147631fc071867d0919011651d81bb0089027e5ea8235024e01f469182df006e13f444c8a3b03760bbc3af81d51782021c1968781106a))) (q (q (ReplayFast.packedGroup 6 0x2e2c07d406999aa1ab425782390d96128408d806914c2036a044cf0d00a239bc01a82230b6e377c6b9815103d602ac7168e371c8e148407a8bd50f6e166c19c8f47179e1c0404f8ef701023d3c0448051006a07ac0558521044616dc5ea87b70b360ce45e781ab0aaa28ec04580bd0d96182451a81bb051a099479182a31aca0b64464803d16ea04bc0b0876902aa2a6a045c051006a07ac0558555035606b458b82011faa2dd45e785a51cde0e046ef8d7302a221ac11185b704ee35247a38e2d1c6e391c018809f01023d3c55a88fb1036167c4418bd50e62390c7f48a8f14c204c47ad8f631cba0f1c0748b171d7208ec4e580f50b360ce4111882b07f202dc5a28bb709de044c36e82f91152371476c84cb0af208340458c3081d33e142c78d071abe28cc4488fdd1fe2402c6f980de811333541af86ad043e12bc4c4823904763e142c780b9016a1b2c0cb8fd50c2e28ec6af8b17025e022411c8bd50f6e1cc4721859b1fd216947a38051006a35cc5478ddf179e39bc1468a751aca04a4250811b1be63d6c074810081130b44429876919a22a6c0e2808884030ce41118e8309ea0a8c3a18a31143222a423f8c1c813f014404f81eb8ada112422387b88157166c0558387025214bc37c8099051e014411185b717aa1edc19c8bcf03d6014401a80ab002200e477b852f0df202642cd8387051e39bc1c08ddf1ae6054443582230b6e09dc6a483391e8e2f3c0d687330aaa0d9c78083d304b20804365860919a6099408c42599e8e01447378381006a377c6b98151044616dc47d886b04ee352477b88b90b3e16944418f851c5a04a48088bd50f6e1cc47218fe9151e2f3c69884a1023637cc7ad8e351482314468d87ed078e32a47a78f631a0e28cc448880f100a1ffc0288e6f006a088c2db8bd50e6238b47218d731bbe1edc5e78a6116ea2c5c0748e2b0b1e357a0f5ccd50d5a109c2bd82390d96185c250811b00d2298458b80da82331fa407dc0fb03d60b62074c035179e361c6c282cf0e6a036a01cc02501d200e405a86a881573d1c0288e6f070200d46ef8d7302a221ac11185b704ee352447d82270b3e2f543db87310b360ce42d28bcf013e0dfc44180ab1476096404f85a500a239bc1c080351bbe35cc0a8886b044616dc13b8d491e8e0dfc39980811e9e2ad47168bcf17aa1cc447d82270b3e220c0558ef70e023c348088e431fd22a3c53081311eb637cc7b18e351cba31441e387ed0e921ffc0ff8a331122203c4028f85057e3f547ee8ff120161d848028ffd1ffe2a5457084cf1c12097408c425986be1ab4213857b187a1b2c50f8617146a0dbc5ac89a716b62c5c70f8df71e9627ac5d58787032e04a412380db095225b47cc41199abe0eaa055d011044616dc7218bd51fd235cc5478ddf1cde08e46988cd51cf637cc3998f851c5a38d404086cb18a23d3c66987ed156a3d6c3a48d1b1ec61ffc1e38d07100a28cc12c409f80a200d45e78119080e28ec5308b75050208ec118809f04d231bc2aa835f0d5a1ee4365885301561502140c339044633546ff855518de0b6c07f42698672088c20380ff05c6140c36e425d94761acc30a42599122203a04fc23b0812166c19c822305b60b5c12b8c8d02ca05b404f83c515f109060e58bd51c3a0b745d082e9048215c20f8c6d103e2397a127cbd5172e1a1407988150f0a0b520fdcdd52012207c4418d07110e3f740f48ff10b1907c65538bd4833714cc0f84035963200d452c80510336068c6c688b0833707ec5e7803517aa29b42f68b1f11da066c59d803483372c3458587930e3623b427e878917aa1edc5cb8a6d147619a46da819b06ee22fc2a6890f12ca18f43868e1c846f317470e41fb806a2cec5ea87b7172e29b45e78f17147604ac4a686d30d1603cc17f826883e721e451e8236835f2f544a282231a6100d60d78993006a014450f81fb03e6158c6ca41f3835e264c50f88f703e507ee47b81af16ee2f3c5ea85bd03f629ec217843f054e31cc44e86d283f707ec5ea41f380a200d46c681af16ee1d9c58c8a611db62eac7b98d43045a359c0f941fb835e2f3c2de88f714762ddc4c9859b0ece2c6453081fb0b9e17440f98edb10860d5c2ff878d11aa0cda0fdc051035e264c50f80350d5907ce14888f71086264459341af806a01440d78449088e18242b18223042906360c68cef091907c611d8de683c30c8421541cf88ea12dc36e4089915202220d7cbcf147601445ba8767067200d42cd8b1914c223dc5d581af0b9e18144c4873d19aa3aa478e85830f6e08e411d82311152088c10a86cb032e25ec04441af9632298402888f7179e28ec5ba8767067200d42cd865f18e226f43c9878d167a13f450f8bb51396073c2e885c50b7e153c0d786691b6a1e243db8897170e07841b9837917ce0eb474c8b9a83c32e243db8767179e021c33f82231d920ae469883bd0fe2370a0e7c78d0f2613f40288a1f006a088c10a41af97aa08d412c4197949612c4091860882ab2f542cd8bcf0d9618245258a7515b22b7c657812912f625cc1ac8b5914a5042e0858cae825f2d6c5358a69171627e2085cbd505ce20540fd811b0cb6178436b8129010e24cc57c40e1997a04a408d842905ba18f44d9405398262eda01aca6102aa1e343c98b190ece068c5ea859b179e00d42de8b8105f6) (ReplayFast.packedGroup 6 0x4a424b84fc821f29dc53c8db482130d941398083039104165ea87b70e62390c77b8e371c8e3c041e9888318a21fb46548f4f156a346c1e3888d02d20e6c0ab881f201228cc6838f550ed904067ee80fb8e92095207ac5a909723aba055cb99015503a63c68f7681a70a3c2978ae5063612ec18a40cd94e61832062c335152102de8048ae7024902ae4cf8b66814f22a413a876716ea3aa2051c99f14da2e5204fcb8b19f102664408228811339741cb820a806b047c267850a80673bdc7ad80811e0209f40a381cd03520872004cf4718960c9c13b8d4906fe390c0a88e351c6e391c0408f4f1ec6070c0c88d1b14660f1c104400191ee00240288223000208d424780b9016a2332000c033001229ec0008051006a088c5e78a0d01121fcc5c08b17114e277469487690ebe303476c80a71566056405182e702c213644648099013e32640a98dc8813f112422382870c123ae40b681650675026617388c917aa01441118bcf0ba202f473d835f1a6205b40b280dd03960a1c19d4089885e0022038c46908be0562019c00101122f3c51d807105ea1b14019408b8ebe2e2a044c00100a200d4021800914f6088c2e880bd1cf60d7c0d581ad011205ac3a8408997020d1c4534071885e002600485d10002264c5e78d588067280c4538b170065002647b800880d307140fc875f1a8900ee11d80430446095c646809d02b206240b68165021e2be42588111020a134c20284d10072019a004c051006a088c2db8bd500022f3c4c98b771ab239ec1af81ab035a157c3678a0d001201445e78001132635641af82230b6e2f5405e86cf0abe0ff450685bd1cf620c471486c5064a08ec00080350446229c58b8ab31756263444c8165007500264538b1714c22acc5d583dd1db2002470189df02ca0daa01dc0ed096100e651d86b31c91002658b8001114e00d402182231c1e1ecc0b6816b02ca1da453a815905b6332a000c8f70002014400485630ada1ab405c80b508a22cec70f400980020ce401a8223179e166c01d852f051e00e405e86cb001229645ba80710c1202242e785c50b7e081c5148b1715521fa433e818d153a2a6c5d688a90ed227f40348a1906f6021406280cb05b205846c98415063d022602880010b3600ec297828f006a00e40048b750d9602f40cd8b17026e022452c859b0672088c08f84b515a637a46c884c301a6032c59f837b0b06155410f82f88113014411185b717aa1edc0008b9706722f3c09880890006022c3f44089891a026402882230b6e2f540008b9703360ce45e7848d175a2ec41d4841500d215546c98cd5011200ba04ccbad176237fc11c819d048101c652c812310a601c425a408b84723872044c2391d3d01a62468e5304ca0b62004c59b04463a0c2c28009008a18241358a30807300ec147852f00a2166c0008339179e272c75c8239046a08ec5ea80390b9e16fc04480510072174475c823504462f2c034408994b22dd43578abd157e1df43428bb1147627540448ab08073014475c823517aa00ec0008223179e085406e81ab035a0d9c52c81f300d22dd401c82f101ea2e5c70f8d3b0ef22aa455f89a7153627b43af881717160dba01cc0510076088c10a80011d7208d406e81ab035a0d9c0348bcf0472072c5ba89d5000608ec4e5828f0a5e166c19c8039175a123417c811f098612d201cc0510076088c10a80011d7208d406e81ab035a0d9c0348bcf0472072c5ba89d500062c5c5ea81f30672166c52c80390476272c147852f011212345d881af034e06fc50e82ed1506249a044c003003e047c25a8ad31f1a130c54d889b05f21d7c5d88b8b033901a65ea803b051e14bc2cd8001067200d41118bcf1d0616145cb8045045612341a98bb1134e0d8c5d68e52808b047c25e84b48077000401d85cf16761aba01dc001179e014401d8a3b0da200d411185b717aa011436580b90b360ce42c2869906b606ec13580cc808b29645ba8b1713822e5c3db897112e6093c5638abf021100ee000803b0b9e2cec514403b80a23ae411a82390002088c5e7821501ba072c51d8bd5172e2cec0f8400191ee00042b180010ba2166c19c8bcf008a0044297828f01321be42a7803b040e1b2c3048cf904ca046201dc051000200d411180450a5e026437c854f0b360e1c60f821b02ca01a45308b75179e1d5c0948bd50f6e34c408d85d1067200ec58b80db000608345188a1911522762034ce8308d628c201dc03b14760d72022cbcf0002174451d85cf183e166c19c854f008a081c3658a1f06de06ec51a8b5916b62d7479189ad162e387c5d580cf167a183440b8129024e339a022c0010a9e2f3c02885d11476173c1ae8d5f0e023c347c290110b7e171460f8fe90b4a3d1c1c080351bbe35cc0a8886b04462a3c73789cb043609a411a8bd51c8623ec13b887d1a92167c1bf8883008a00d402882230002173c2e285bf0a9e272c60f821b1d060ce458b8e1f039e29cc2858ae5048605945188a1905c22632022cfd50262221c6f98f5b1c6a290463e8d1b1c8e375404088911e9e3d8c68381fb19be3ff47ff8805099a0114205400191ee166c02881eb01560224008828f070e3e245de812900a20a3c11185b717aa1edc2cd8339179e2dd458b806916ea1c6c19c803504462f3c0d6855510f62984098800104ca0d44454895f1db2)) (q (ReplayFast.packedGroup 6 0x15c00484e9120600045ea87b7039500267f4890300022f543db8051151e39bc5e78d73160200347c28669002a3d6c0568f470076169453d84e7202237cc3a9886b11f609dc6a482270b3e05944408ddf1c6a31f472380311482346c1e3807b1bbe00045ea87b70b4a3d1c0288e6f1ae62c04547875311f6089c2cf88811fd21cc42ad80571c5a002203dcfd51c5a04b201dc00117aa01445e7800d120619a400a8f5b14763e143988e431ae62c040c08fe91e1a2a3c7378f470b4a00ec77b870106ba1d1c43e8d5f0b3e220403d8ddf02a221ac13b8d4906fe290468d83c7015e3fa40008bd500a22f3c00689030cd200547ad85a500763d1c7378d73160201ec6ef815110d609dc6a4837f14821cc472181811dee1d1c786870110fa167c4408f851a360f1c2ad888d14760d746af87b7151e2dd45308b171afa2eac3008ae5149e37cc63286fb01021d247a787ff100607fc4028a331fbe02da057cfd51baa22446f98e3518fa391c0408f4f1ec6341c7ee8ff1201638b406f40ad8936264c087407b80022f540288bcf001a240c3348a3b0f6e2c7c01f8bab00f62f545e7800d120619a43db8b1f1206088c000876716ea29844908165027e35f45d589a709ba2b9436982c9149a04a4285845b08ea11c4263407b9de6325c78e876716ea248472a8165115209c409f8d7d0da60b2465f8a4d05ca04a43fc850b015a182452b8217047603840e2810a807f29dc53c82c7064900ee0008bd500a22f3c00689030cd200542d28f471eb628ec7c28d731fd21edc1118e6f00860164293803f044e167c440803b007e2f543db805680773f545ba8a61110e04fc6be807b09f63c7c27182b11aee010407f803b0d96182470a82e5024634dc57c863f01b231fa01dc04314aa2f3c52b86ad047201d401d407b9602377c0a8886b04ee35242d28f471eb640446f98e351c5a04b202bc50904462dd45308591027e03fa01fc001179e00340218bd5120619a43db822300ae00345ea8001179e240c29387b716ea29844908165027e2a4401f40578ece2dd45308b19124205945d589a709f628ec1ae88c11c2a3e3c36582e50802108200ac2af015500360008bd5001a1edc131400d80a2040c6f68001044600540068bd500a239ec0f08f5b0b4a39bc6b98b010206377c0a8886b04ee35247a3801506fe290447d82270b3e22045e78a3b07ca0fe411c80bd1fd2240c00087b70e62390c1118a8f09c638b471b8e4701023d3c7b18e5d078e015c741874301c63d84091843880af3f545ba8a6112422c5c6ea89a9134e27dc44880691be638d462887ed0e92035a006c057015e01ec0e4800d08a5015e5ea80511cf607847ad85a51cde35cc58081031bbe054443582771a923d1c00a837f148223ec113859f110208e45e78fe91c862a3c000901102022f540288e7b03c2040c1ef83e507f2240c3db82231d060314305817100ad04067ea83971be638d463e8e4701023d3c7b18e5d1baa224410481691ffa3ffc54a839b099e2b840ab8e0904ba207c6af900b0df604047f840d78ffe07fc7ee8ff12016057c1cd81570d4640140da81e31231015e5ba8a61162e35f45d58c4f118500565ea80511cf607845e78a3b07be0f941fc8ded0f6e088c02182b501ae29ec03d8319002a015c02d86b316ea34543cd8d7d0e52234461d8cdb093a12540bd40d780a2040c6f680d682072f3c0008bd50f6e040c2de89cd0d8a38a2081c90300022f543db810314f6139c0b2410380a22f3c51d8b1f1cf608e4481800117aa1edc0c88bd500a239ec5e78a3b039e08e448183f9018a2c7c5e780010f6e2dd453089211afa05944d489a713de27dc3008ea30da6316c0348003197e040c57941918ece2dd453089211caa0a1454f89a9134e27dc369819083c32f3c00087b717321a440558b7f058a34cc53b8a790fb62e344bf41cf8566240c0008bd50f6e072e530816483930fe4741807108ce117c23180371a960c6402b874c836b2a5448c8bf30852019c0e2862b1d89003622b8459059a06d4165800d0361027616d82d704ae02740e28dac81af0cd41fd82b50086088c16d82d704ae02740ac81c51b5a328c03a808301ad071604283b306f506fe32d83d71d9106be2728c06833b0f1c3a4888d0ffe05a40ff839b1466083a0cbce5704b5064662d816d949a1ff412941659db61e4c5ba8edb0f1a32fa096cbd50e62390c71b8e470062290468d8dd5112205a44d1839318a2055c3f6881f1e06103c5fd900a81c328ec47b87b7143210342018f8f098a04b407041618da625320aac8f70f1228ec59d894d121e1f7419640ed8da62c7c47b875717aa1edc297828f113e2f844a6843701fa255c49f895b179e1ed4172875b092e18246aa81290b46142c39680ed096e32441108415075a100c0f04153947618fc4a4412f81ba1edc36d412594f229dc6da8bce8223269c4d486d311ee2f844a68981023223dc4d389a917c2172407e86d31a1210243db811103ea2f3c2a482c909fa125c094850b0e5a03b43084119840e18241a18bce822300043db81110b5619ea01fc7cd0562269c4d486d311ee00fc3658609179e316c7ae403f800235f430089a713521b4c47b8d0915ca0b6401f8b65179e152416484fd05ca1d6c24b82890fde1004116865c8223269c4d486d311ee34245e7860d0592) (ReplayFast.packedGroup 6 0x29dc53c8ae501a600ec4d489ef13ee13f402a8b1f0da6189c128856f09ad01567418a8b0c16042460a403b882e0a3c297824500763a9416c4043801200e45d383f9018a0cd415d82c10a5e088c0218bd500121dac01c8ba705760b041fc87b716261e4c3c68dc109fa15645e78c431eca048c08f8f5313b5010e741860b06ca0b440418f611812352c33e83b1075a14041188ecc80730fe40628009051e14bc5ea805104460c2c17b82a907d639ec5e78239008629ec53b8a7915ca2e346598e83007a01b40788039007d010e3b582bb05820a3c47b852f0446092c6598e83030e2c7c638817b127e048c4ad8f5280731a2c259400997aa00240008b9714da19ea006c1d71e7500260008bd5032a2f543988e4300aa377c62581811fd23c340008a8f00a239bc7a3800d1faa04c47ad85a500723e140048ef70e021f843a3887d10d6167c6f98277110211cc6a4888718fa0dfc7238a410102346c7a78dd51ec622446838fdd1fe2402c0af839b02ae1a8c0f688050ffe1d243f68e2d18a10026204800100b2010c01c800d14c22f543db8921067a04c45ba8d7d1faa23dc7a380551bbe312c7f480091e1a1cc4721805104462a3c7378701162e1f8443e8bab10d6167c6f982771a9211cc63e8e470062015c8088f1f1956260427d88d10ed208fc45481c51bf20bcc4648083017e048c0b38cca80af3e142d28f5b1102221c5208d1b1baa22446f9847302d20e6c0ab881f20163fc47ee8d071ec63d3c02f807280733fa40008bd5001a04c42d28f5b1e8e1cc472180551bbe312c0c080511cde00e477b87471e1a1c0443e859f11023f545478a610f6e24844d488f7134e2c5c1948b751ae637cc71a8c7d1c8e3c0443582771a92395c04081cd072e3d3c7b18e5d1baa22445e789f313ee0fe405e833d044638b402b8c51160e1fb411c874900d2035a01cc04307f2014405e800d14c22f543db8b7500aa00241118b17179e02745838f1f195626046eb823902d61da403a81d1050a00e41f7409d97aa003409885a51eb63d1c02c8f0d0e0221f42cf88811faa014473780551bbe312c194886b04ee35245478df31ae638d463e8e47006229041cb8e2d00af000447b800d14c226f48088bd502623d6c2d28f4700a239bc02a8ddf18961edc490832910d609dc6a48a8f1be635cc71a8c7d1c8e00c45208bcf13e627dc05e8e5517262e247ea8fe90e62390c62887ed1e06103c7a78f631cba375444881690736055c40f900920163ff47ff8a951fe2133c57084cb1c123f740ff87ff0136357c4ba825d16ae08e41ac8c7f14ae0bac32085c30b961c12006c00d1e8e2f5402a80511cde015c2d2855b11ee00047f48a8f14c204c458b8f5b175602dc06f901080f7312c7168326801b23dc02a8bd507f2088c741800d00f5015e02a8bd50f6e015a02ac00117aa1edc02a809d015a2f3a04ec09d163200045ea8e5517122e4c00487b70ece2dd475488a908de298449089a713521b4c1ce8b351d262a7c06c80e1163200045308b750ece1edc49089a713521b4c1ce8b3508de39545c486e904c2197431688110fe23e842fe81a681c3215c3d3844b1412175a06cc00114c21edc47b81cb1242269c4d486d3073a0cf46668b1917562dd46be87671caa088c0218409038a03642268609179e0b240df87ef1499036627d8043067a33344d389a90ece2dd43db822309d600d408c836d0266000c65787d105b1027606c8f5b013a01540008b1f11ee2f543db8a6103962eac06fc42d0b4a3d1c7f4855b00a239bc0008267151e37cc3a9886b04ee35241bf8a410e023c345ea87311c86060477b874710fa167c4408f851a360f1c4468ae514c21edc5ba8d7d0c02293c7168e371c8e02047a78f631a0e28cc804815f0736055c3518ae71fbe20143ff87490fda31445e7858f1abe35cc37740d997aa000402a80ab015e2f3a04ecbd50012015404e40af91ee19a401f409988120cf404c409d8002102447b87b716ea298449081cb027e19bc21680999522044202ac00117aa1edc02a800917aa000400588e50f6e072a02acb7514c224843b38b191d523a4c54f827100022f543db87671caa29844908b7500a223dc0e589a913ee27cc58386d3179e08e4164816c8077091416c80551eca2f3a005c5d30cdd00260008bd5001229b45cb867a801300045ea800b0f6e00ec1f58008807702b45e7400d88c6117c6a589da80173d1c00484e920223fa44818f0d00022f543db87311c862a3c0288e6f001a3f547aa8f5b0b4a00ec77b87011be6002c3a3887d0b3e220404c83eb001102667c282670396221c3a98ddf10d609dc6a4837f1482346c6ea889102d20e6c0ab881f20163fc40578fdc807700045ea87b7001a2984490833d16ea0024274890303961024021822305b60b4c16b809d191a03fc0ac81c506c21da44648a9b099a39da006cf47001213a48088fe9151e00040288e6f0ab6003401d809901b202645ea80010156267c09240d99eb6169405bc7011e1a3bdc5ea87311c86377c62581810e8e21f42cf88811f0a37cc194886b04ee35241bf8a411a360f1c44681690736055c40f9009146602be6838f631e9e0204723847318f902661f5800880f700045308e55162e2eac2d580c515ca389a01dc00909d2240c0008bd50f6e072a00acf5b0b4a0262006cbd50f6e)))) (q (q (q (ReplayFast.packedGroup 6 0x2f84216877f022a03f407a4025808e02e401b85b1131a06240258bce803f002403e85a9005a088c00f8a7b01762324012801b015e2f3a012ce83131a182c01b8894803f002403e85a9024e23dc11a8223003e2c7c5d58f27079a009200fce830e0e007c4c1803700e1012e1d982230b1e00540338ee711320cf4206806f0f36045c08a8bb8808f0b441828dee807b113c16840398a0a267c67d80ab1432287c119402f94f229dc00d88f7013e2f3a012c67d05b1006e00d8025005e0fe406240258002373c00d8a6d09360092017c0011b9e29b424d402580363b2c59d8a6d00a2002411a822318162e742e585c31e72373c1fc88e51b4231c47418d4b19463d844ed80870c2e16240758d53135a2c6c0128a6f04fe00bc0a2846108263bb2017c27f08620f6c0a24025844600dc6c5898d0ed234fc38e878105d6097c2bb401d850e2b0c14c8cb2800f0614003401b803a00242d4812700a208d41118c0b03422e742e585c3066a0fe400d8091010a0ecc1d183a505220a34331841307b6241446d803706223454613806f01ce045a00dc0090b52049c02882350446302c79c802516ee006c01280011b9e126a00dca7b14ee02ec06688c9005e006c26f402f9d0600bc4c64025801201445ce8f39046a088c60581a1003a0094530402f8c1600dc5258a6e804b0fe419a85a9024e172c2e18235044600941fc833511ca16a40938b1f17562fac1e688de804b007c4c18037018e26341438699030a06242c48580803f03340ae8e26803b00046e78f5480371e843ce8d670da500260008bd5001229b45ba8f0a801300045ea81950011005e7f8839b2016081200ac017003e02147b08bb50f122a4450b8046801300bc01c800900022f54098828f1caa2e4c53087b712420cf45ba8d7d1faa3d1c2978fe90e62390c0288a8f1cde2c5c6f9801b19fe0ecc7728d7f0f320f245e78bb11f0a099c2c78663082a10741878d730ea6357c1a6886b11f61bbc13b8c7d1a92391c40d859f003a348c808834900be069400a8ffd1ffe1224265829302f634fc11c82f100a9007604282e7162e0a3c5308b7511ee14bc25485ff0246036c01282d112da0a2c1368a1903c6179200dc001005e29845ea87b7124226a447b89a7162e37cc01c800902620a3c19e8b751afa39547ea8f470a5e3fa40288a8f1cde006c02b8003003a061c01e804d0fd22f3c527817b01de35cc11c823102522c0408d875301b6246443588fb0bfe09dc6a4804b051e02f41fc84171a5e3a5c18983b106463b32025cf850b1e357c3778c7d1c8e206c2cf804b0da61d9c1648a4c80972f543988e43151e00040288e6f1946017c26c81a50095015e004802f000229845ea81311caa1edc5ba8d7d12420cf44d388f7162e006c01c828f171214bc24682d917222dec6168663061e0bf45e78095069a015c0218cbf1716016431f836f146a02d467a8d23135a0d6202ccbcf000239545c48a610f6e24844d38b7511ee014465f8b8b0c7e0dbc51a8cf504720d6452b84e51379015e4d389a916ea12a42ff84310246133406882d11536020c3af8df914323e3a02ac1990e29012e808801480872dd413c875f11522a6c01dcd6d0549006e1478b750a5e006c08f8d65049619f45e784ab028619041878239090a2a6c04a875f171633d201cc00117aa04c472a8009051e29843db8921067a0c1c5bd88d116ea35f461d809505ee0c2c4d3852f162e092c2ee817b179e123411c8129000600f4036852b023603c46c4808b096500be530803900120a3c5ea8001015600bc0f38043067a26a44d3803b07662a445e78a1914763e3c172804b009e0c3c5b582d080973d1c5ea87311c860004004803904ce06040288e6f00860cf401d8a9108123bdc3a3802f03ce2f3c0dd86cb11ee26a44d3840d080628ec50c8f8f00960b94004828f0a5e2f543db8be1092e19bc21685c910f604a444f807f0406309a025cddf00f609dc6a488b90b3e1f84172858f1abe0ecc67f80ab1f0a1694147855b0a5e3fa43db8223151e0d34168808f07921e6c2c985a30a960bf47168d3f180235cc4c688a908d60e545598105165e40442a28a070ab900ee02189a7135200ec0178039001223dc5ea87b70446012c7418be10cde10b404c80ec80970cf4147848d19660b6417e8ed516f6354a021c03b005e079c0008bd5015600e4004828f11ee1edc50f88fd136e310c09180550446007401e804d00962f3c66583050b1e010a02ac48d00aa02145e7858f0f122ed40238cb680ab0a3c65982d906021a640e88304808f2f041824043976a020c023403b97aa002447b852f0f6e088c00d801f014a060c086811f097a2b941258b2118861c1c1b2804f161626dc2a58983060a24fc4d489a701062f8453f8aa0805f00045ea80ab0072002414788f70a5e1edc111830706160bdc125802f00120c1c14788f7007626a44d386d317c2139c15582c301da1c7c5e7808f059235e201dc00900022f54055830b04960bdc1838039051e23dc29787b70446287c4db8c3b188602540948497007632cc00187e9179e08e46da8efd0a5500be741848d19662f3c23286cb00860cf438f8b7b07522a4404a85930b4610342018d3f005d010e4db8c3b00772f3c030858f176a203201cc0090a5e2f543db8223017a0fe4160876b082e031401c804314f6) (ReplayFast.packedGroup 6 0x86406180c1179e08b4466818b019e1bcc3db873b01b618ac01e408997aa1edc5cb8e1915e1020e3db8f2a80fb2f545e98bcd00fa020a042c00b01820e3a041cbd30ba201fe5e68b7517aa1edc44980498e7608b45d18049181501f63db8f2a80f738b42f340759eb6169455c407391ca1eb2038c6b3179d01be5e68a1701e61c842fc850d0ebe24344838cd080db2f543db8bcd142e27f44fd89c90cc62d645ad8b83187620546b040698afe07ba033c8e51b41018e2c78bcc80c30b74339851480bf2f343178b410bd219ac36940598b4a220a026c04d17a100a67a78f63038639741e387ff03fe00a2026c187009a05ea02bc11308b901565e68bcf180635cc6ae8e37045e2f42028c02f146d013e44480f6807f239450b8a3b0d662814021803f0071012e3598822809308e431d403d8e4600f2023c7231be1010e4d48f64807b18f432c40279e020204013403b97aa049c11a859d1ad100e658f80e9162500de5158bfc80670c9c0bc40279eb63d3c0e68026804b35745e68bcf1ae60092017cd5d15a22f32014c3ab07e1009e7b18088803f3f7c00f400da0120032012cc0303b1007e7f488911fe2402c0af839b195a055a00ec1e90421006e0eb88910c063fa200ac7211b4500260f48d62800f269c2b940018002264c00e40018002002411a8a61000e005404885a9025e1b0c4904015800e002409382350a5e1a3408e829305b2001c004801d061e0eea003c00714c22dd4004801505ce02441d9801f16760094013801d134e0cf400d88f714c22dd400480511a6a16ac0f28f0f082206bc0a98bce804b007c59d873e803f005400f801b076600240488001003a0cf42d48f051b4e0a34148879b00a208d409388f705ce001c5308b7504462c5c5d5832b0c8225844b6842901b6278c48488a9121e07144fe840d0d9616c410d84e5022a067c22985d508aa176a00fc0850002001c5308b7500a2002411a8223017a2e746e78c0b07f226ac4908b65067a16ac04883b3038a0e8c1d288a90152198c1ed8c7314de00dc46d8bc101ca0d1c32081670296075436c86d50fea0cba00ac001003a269c4d4801b0b4a3d6c7868f47000e29845ba8fd500a2002411a8a8f1cde2c5c38080151f0a099c6f98753003e2cec7858603116204d43e481611c8a23c44c58ddf10fa3524239859f06fa220401888871482346c01286cb179e35cc70a858f147609246af869d1e06103c19f8f631a0e3f740ed9009001a202440282ef0ffe242c3a440258002001c530801d1352269c00f8b3b02c22c5c4588051001201f45ba823504462f2c2d8821b16ca139426d84e109d2067c5128ca30d7e10c41688d8b069a1da43208c831535007e0038b1711ee000400e89a714c226a46f9801504ce2a3c3a9886b02ee3e1438080510012006c03e8f0d16ea3f5411a8e6f1fd2049c5d585a917d6183479388d11192348405f82870d7e007c5308b7518e63c74454803a803f010c2558bcf1bbe13f47c78f8d08e60b7c48d8c7d1a463bdc38490111c5a1d1c6a4860710fa371c019401d8002298411180251241006e0008a6116ea088c4cf8025135500560008a6116ea00240288b9d1b9e3ce42e185cb07ce26ac2d4823511ca2c5c39f8da114e628940938beb1e4e061446488c3050e0e42003c009000e00545368354802b006c00080150446126c5e58bec802b006c00388ed00a2002411a8223003a29b459d8bcf0cd2007c048808507661194365821b033e005419e89a70c1e2a440b085a70b2a06f4201840d1a7e02cc06a898c803f006c0038009000200740518bcf147623b43348ecb167629b4111801f0d96287c63b81bb134e05847418d4b151612345d9828304e61b046fc85890b1607f420e80cb1b01007e000801b000e23b4004801d01462f3c3348ecb167629b4028823504462f2c2d8821b003e0cf44d381611d06352c545848d05063b543608029185a07f42c4858b083a0c3418781c707d1007e0288009044608d410d8001179600740518a6d000e064c6ee801f006e013c68c830706060c240318c3a803f00240cf801b11da00745e786691d962cec5368223060a150c34c81611ce5007600383550011001e1118001003e29b40038993004a126a003c01d000e1b2c2328bce804b287c5e5400780a2002411182350436067c01285b10002006c00f80a3003a0ecc003809100fa23dc2d48047006e26340c4804b179d00a62ac854b1da900960288009044616c400f8b3b14da006c47b8f17129a13a43c6879309fa00941a68bcf02aa3662012c0510012088c11a821b0a8636d45e7401d8012007c03e8ecb167629b447b8223005a009405c86cb143e18245e78983060a06ec4d489a7051a05847418d4b15162ecc659801d12de354c0a98410804b007c7658b3b11ee002411a8223004a00dc0b180291e2e128c0fb804905b100a654581f7145100960288009044616c400f802d00fa2cec47b82d103ce13a4514401f8036088c000801f1326287c5e580ad179d007e004807d0b5200b400d88f7003e02441d98025005e011c16f83250cd22f3a012c3b300a2088c0048235000e024403e85a9005a049c00d88f7000200e401280010446002411a801b024e16a401c83b3000e024403e802d11ee2c7c5d58beb0656053c01e802917522f3c1ae8669002a3b9c19e89a70f36)) (q (ReplayFast.packedGroup 6 0x9e0078037179a002c0d681ab162e009c5e981a317aa1a3c47b8619179e2f3400581ad0356009c5e981a317aa1a3c06e86b31e221a4402c8ba110aa1f2402b405997aa1a4449a8b75025205cc03e8673102a1c844b989c70d55015e1de8784806f003c01b800b035a06ac60f843506662f4201bc00f00162f4c5ba81a317aa00dc5cb8d3b026e269c4d4800b03462f545e980dd179a2f3c3598f11046e018201bc00b0ada307c0d581ad17a23a6c27c8529162e2f4c5ba8bcd03462f5404188f70abe0ce449a828f02522f3c359806d006e2e42013c2df055a05d2007c00f179a2f3c2c740199eb61694520400f804e2f4c0058b7501ba298420b8335051e35f41cf805b1a5e0ebc772851f17a223245f58bd5012e3c2c00c81b30362003c03c88fe806f174c5e8819b07620eb45de805704620632013cbd3001603747aa400b979a002c5e983f3000a2f4200bcfd5002d00767a88f5b07a6290454b87ff10060f1c01340179fba076c00e801b0c0605a47f480168017002c5e9402783fe0086519801c8017002c5e68823179a1acc5e7400b979e009c0108bcd00ce163c03b8bd1001601ca010c02700ce008401b804f9ae6156c7f48bcd0d6638a42d28f470b1e01dc60187011e1a3d6c7378ef71aba099c5e88df3151e002c117802f015638b4808803f10d631f403d8f010102192c5428ddf06e2236402781cd1e9e21f43228e8100b23d8c03a819c81172dd42d08e90806f00dc03fcbcd0b1e2f3a01bc06717a208d401b406780ce2f445e68a17179e163c2a3807e80cf0084045809100ce2c445e78099967629b45ea8b97179a25d447187b7142e1acc78881f3063a198437b8c5d0f0a143431285f2812300845e88a8f011639bc1338df3047a009c7f4855b010b40443808ef71c86099c5ea873103021d1c43582771a9222e47868dc71d023d6c5e68bcf005e20c401f88511e8e377c72385a506fe2ebc040817d14821d247a787ff10062a5c0ff8084807b2f343598f11142e23b401e408b804e022c5e78bcd0ed6163a045cbcd179e00fc0108bcd1cde35741338bd11be608f443582771a922a3c0178c7d1c8e3bdc7218bd50e6206043a388b91e0223640a3817d179e300c6b98f5b004e377c37d8ca9039a20c47a38f4f1ec601d41e3809d0b4a3d1c6ef901117aa1cc47218f5b1cde3bdc7f4855b111a05a41cd8157103e402451981ff0ffe38b471540658b522dd4378806501220d3c33d879b0ff62004710408594660f1c00e407f97aa1edc5e68b75004e2c5c47280850f5e2e8c598804915e501be7888b75179a270403f806f162901fe5178a3d1e2204d45e68a1716ea1f244e08613002a03cc286885910c618942c38a9b01162a72013cbcd0042009c0e0899f03721aec35b84111ead00e65e68a170ce602643fb8410804f2f3403f80270072151c5e7403997a2049c11a8e1f14e62fac7938a25030a06240578bce804f01fc7ea802717a22f345e78235006e163a013cbd1046a2f346ca81270b4a00845478e2d004e2fa4056858f179d009e7ad87011e1a39bc77b826717a237cc11e886b02f21d1c43e8a851a92371c74088811c6e238c5e68a170f5e08d48088e1f14c201cc5398ce51fd23c9c4c98039155a3d1c6ef84730c0e009a057c8e30b52285c2c78ed707c2170c2e58d5b0122230a056c2350432365405680ae813b2dd40c7407f80422f347ea807f0162151c5e7407f979a02d45e6802114c216947ad8e6f1dee35741338bd11be608f443581790e8e09dc6a488b917aa06547a3859f11023f5404e837f14820e5c5ba888b151e39545c98b890f6e2f147f48b1711da390c50b89f7179e35cc0178c0310a2391c0408f4f00ea3d8c6ea80b7152a01fa05bc00d1fe23f740ff87ff0e921bec6ef885d0c5e14fc6d840b58b1e2f3a059c547179d02c65e88a8f0b4a3d6c7378ef704ce37cc11e886b02f21d1c13b8d4911722f540ca8f470b3e22045ba87b7178a3fa45308b1711da2eac721901102ca377c2398c7d1c8e0f4c5208397016216947ad8e6f1dee099c5e88df3047a21ac0bc874704ee352445c859f11022a3c2398c7d1c8e0f4c52083971e022f543db8e43179a2f3c5d786b31e221a847a780751baa006c0b4839b02ae207c8048aad17e601343f481290472046a058c0811e9e01d47b18dd5003605a41cd8157103e402c7f88fdd175e03ea04ecbcd17aa2f445e7858f179a1acc7888b750f6e2984147813f162e23b450b8417013a05cc03e40af8a4205240a084eb0f3e33a2023c047179d02b66898384815702c463e8e6f10da01ee547807a802b00545e640a9962e270c7448c9d05ba23ac3af8284814b08d423d409f8ce61c84507409d8f6e2f3433987210d0a20544e186ab045a0ed410c8b7b1a6500de5e881270b5200da04ccbcd026604ec6f0408b913628b200ac673002901f64bb82dd11460a52030cbd5179a1acc7888a1714b22c5c47687c9077a1e1416a86250a1a249c39087270c2627043b7824d16f22df414f83590ef900f65e6862f10ba09ec030402180422f342c78bce80432f340108bd317a20fcc00240218ba22f4c5e8807d00422fd404583848043008401e408f979a259c2148613182d022e5e882350ba22fa40a4814115ba1a0c674403d91ca2f4411a85d1179a2dd40398b1714c237ac29c8a7317d6) (ReplayFast.packedGroup 6 0x2f34317885d0ece3b4478e878d1182226c15086511b6100366ef801f18ca3c0c0db8e57011a073474081a9072e298458b8b75179a25d40058a1704c61acc7a38f111e9e01d46ea801b02d20e6c0ab881f20123ff47ff8a9503322fcc2668ae10a1a005448e822d0299001e00b8e6f1aba099c5e88df3047a21ac0bc800b1ae600bc5e68bcf180621443848d490662089c5308921056628ec0648fd50ba616945ba8d7d162e23945d587011e1a3d6c7f48a8f09f63c1c7968a1704c6001c35980431e8e167c440800d14c22c5c5e6862f10ba1d9c3d58c971e3a1b4c7c18568801b377c00f8c651e0606dc72b81cd1e9e0e5c03a8f631baa007414884871ffa00347f88fdd03fe1ffc0128235163a2cac5a3808e804b377c5e88a8f1cde37cc6ae8bd51c861cc47168368803b16947ad8e6f1aba099c5e88df3047a21ac0bc800b1ae600bc5e68bcf180621443848d490662089c7a3859f110203247ea8f0d151e377c6328e57003e3c0c0db81cd072e0acc27d8f2d0d663c442e982171e0e2dd4380801d024e08d42558b1d0072036a00ecf5b1e8e002c6ae8bd1151e2f345e78c031ae637cc7378ddf18ca007c0db8f4f1ec6099c11e886b005e21443848d491cae3c0c0e680750ba60acc27d8f2d1af6106419e83f5176e03242d28bd51c861cc400e83b300d60f241bd8d2311520b7c13c84fc803b2f4400580c91faa3fa46ea8ddf1e8e2a3c7378df31eb6357400e800d1fe23f740ff87ff1c5a0da200ecd210c9e0894020401797a2002c147852f002e037463a87c30f8a1edc4758bd506aa16a409382350eae35a40e984ab164a29ec0ee8093009a13346918f8d153637dc48d891d11361f543eb816f0de9005e00b8a6112420cf400582bd05562f3405984fb1786110c5e78d9b0b1d005e4728b751bd629846be895312ae248419e8bd10a5e0a3c0058bcd179e163c1548bdd1a5e105c7728095075e14f418d82390cf9002e5e6801700160fca00bc00b17a600145e8400f8ce6308a005c00b17a6005c0d1800f02622f52007c01d00e6007400788e3179a285c00b812b0016068c5ea8b9717a603745e780891eca1acc51d804316a6275c59d8979027619cc3268972803b00745e688e5087a2f3a00ecf471eb6169400e8fe9001e1c047868e6f1dee3574133800b002e38b4019874710fa2f4c0d1832704ee35246e38e8111020dfc8088bd50e62390c5e68bcf1ae601546018bd1007e391c6f98a8f1bbe02040128028803b2f3c0058017035a06ac5e6858f115e307c2b68bd1168a1484472855f03462f545e980dd142e3d943598b5916b6275c27a801d05ce25cc4f5812904723b7200bc017179e17d45e6401797a200ac093800b004e005c1018bcd0e7e29cc5f58a251e4e06140c480af179d00ae01b802b179d00de013800f17a63fa45e88a8f04ce37cc11e8e6f006e156c0424027979a005c2a38bce802f2f3400b8831179d005e5e680170b1e2f3a00bc017179a17d45e74017979a285c00b401f97a22a3c6f98bcd179e300c6b98ddf1cde35747168644802f3d6c7a3800f1aba2f345e78c03004e377c6b98bd1151e39bc6f98c6501023d3c7b185a5003e38b432287490ffe07fc13387e110d6372c42887091a920dfc52087011e1a3bdc0bc874710fa167c4408075078e2f4c00b800f179a3d6c7a38d5d179e300c0138ddf1ae62f445478e6f1be631940408f4f0b4a007c13387e110d6372c42887091a920dfc52080751eb62f445478df3001606840cf848b179a003c5e780430d6623943d78a6117a62dd46ae8c031ae639bc63280811e9e3d8c0058e2d0c8a1d243ff81ff033e306c13387e110d6372c42887091a920dfc52087011e1a3bdc0bc874710fa167c44083c71faa015c7ee8b1d03b621947708b3b0c060274090800d1c8a0eac4044017a02201cc0278016803f003c5e98bcd1eb63d1c6ae8bcf1806009c6ef8d7317a22a3c7378df318ca02047a78f630b4a2f547218baf0e921ffc0ff873104ce1f844358dcb10a21c246a4837f14821c047868ef702f21d1c43e859f110201d41e3809d1fd228cc00f8e2d075500ae5ea8b97001e2cec53688e517a6002c06e8bcd147602640f88f650086231c4b58973134e091c4ae4027979e2f3450b8bcd17a6217400580dd0cfe19ac5ba87670f56239413d805f139e1ebc02e400f979a003c4188bce801f003c5e68bd317a200141f9400f979e003c2fa8bcc801f003c5e78bd3179a1acc7888bd10016018c147852f11ee15b42af833903462f540d580dd13e234bc7728bdd076a0ebc04a8a61013e007401380450d4e2194753401d962e2dd4795807c801f2f4c00580dd1eaa01fc5e8802b17a6002c06e800f1836008c1aa400f8b4a3d6c7a38e6f1dee099c5e88df3047a21ac0bc87470a4a352445c859f11022f4c5ea87311c862f345ba802b0ab62a3c0079011001603745e78d73005e21447238f011c5a3cac02887ed19520072011c02314c22f4429a85a9011628ac0ef401d979a300c5e987310016037477b8d5d178a00f47f48ddf03b2007202bcb1717a6002c06e8b47015100ae5e98b75001e298400580dd179a285c4768f551c3e2d942d5813f006e297460d802b023a01c44618c491d1900de00580dd17a63d547ea80b0804f0d1468e400f801e002c0d581ad183e009c21a833317a1))) (q (q (ReplayFast.packedGroup 5 0x2dd458b800314da0014037822d14be008a003c073000500165e68a1700063c447a14003979a2f3c00380030ba2163a001cbd3179e000c5ea8bd1024e001c2ce800b002200140d18235007604e451d88f70672004c2038213043e030c1f18ac9148a3b8c3068069001e05fc28d86411cfe1602009cbcd179e163a008cbcd179e17d2001c003179a2f3c2c7400397a2001c0018521001610fc0ad40038016001c00185d117a226840088d9a801f2cec067400d8b9e0052004c19f1b65000e5e98131179a2f3c2c7800706962f345e985d10b362f4400287b7001629845ba83f50056002442e80a71632192432d800f1a3e021c1d9813d06e63a4c78e85550b06154c1de8caf00060e0c2468a45006a146c10f82f8801300ac5e98bd1000a2f345e787b71e562dd453080070ba2404400580090d6a030406188cd002610ec43286a710a61da40068a3b008d00362e8804905ba0a1458b400997a2001473787311aba35cc5e68bcf180638b40128dbb005200642d28f5b04ce005c4358df30dde21443848d4902f2009c00688811e8e002c786801f036e3d3c03a83c71ec6001c2038a8f1bbe0fd45ba834b0ba21edc7f482170a72006c3598a3b0ffe011c0ff8a33003a15b40d681ab1826014c6bd8c6f08320b443278b492012008418b8008803b28cc21380491faa2fcc8048fdd003900ae5e68831179d009600b8df30dde21440128bd080533c346ae82671ae62f345e78c03002e21ac6f986ef10a21c247378d491cae00c413e8f47036e19e400f40278732089a012ca8f0bcd00862c28275085e142424086e0802b10fc00a401d9fe2002200dce2d1aba2f5472187310135001e5e68bcf000e012a00bc22f17a100561558ec6800f001c5e8800517a5001e0038bd2801b3c340cb400797a22f3400380dd0f6e2f5405285a9024e08d45e78d690b1e297c1128bd1046a049c2d488e500160cd458b8a6117562fac05088d1050e02fc1378dd3020e104c20c8c26800f2f3400e80170e0239bc6ae826717a237cc11e886b02f22a3c5ba8a611afa2c5c4728bab005e31f43848d490662089c7868bcd179e300c6b980071fd240446fb89ad1bd62cf400680151bbe319472b8e811eb6002c00f81b71e0602340d481cd01f209d42ad83f50b4a248419e82631e8e3d3c03a8f63078e00840ff87ff1c5a006c0938235005a2fac51283cd1e4e1c4443281850312234446486e100ca02bc78485890982309c5778bb6803b163c5e7401b97aa390c3988368802b29840b2400d9cde35741338bd11be608f4435802f18fa1c246a48bcd179e300c6b98a6116ea2d947ad8fd5001a298458b8b750016) (ReplayFast.packedGroup 2 0x2c5f481f700120ffc09388c903421bc2002cbd117aa001411a801117a62f3c007400597a623dc0018b3b179e28ec5e686b316ea000c52d8007001613ec50b8135000a3c4458b897918b21c84212850d0ed2247466840118022002c00382b3179a2f3c2c7401197a2001c00584fb0b9e2b72007cbcd00e2)) (q (ReplayFast.packedGroup 1 0x245ea8005026100260038003000a1bac3208d50800b000c5368011000600145cb867b17a500160038005179a151c5e74005800a2f545e88235000e) (ReplayFast.packedGroup 0 0x5e9800300022f42001c003000e2f4c0518004800f002c003800d17a6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40808200800a00000004000000000000000008000a000000810240040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40808200800a00000004000000000000000008000a000000810240040000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40808200800a00000004000000000000000008000a000000810240040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 42, 45, 52, 59, 85, 87, 103, 174, 205, 207, 219, 229, 235, 243, 250] 0x40808200800a00000004000000000000000008000a000000810240040000000 hsat ?_ (by rfl)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 21 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) :=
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
    exact (j11.mp hpred)
