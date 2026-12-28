import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x14e8ec)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xfe17c2d81f) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1a22c448889) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1a233c6588f)) (.fork (leaf 0xee1d439853) (leaf 0x11f88e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1d22a452889) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d21a432849) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1da39452865)) (.fork (leaf 0x1ba2f45089d) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ba3646a895)) (.fork (leaf 0xfe1ec3983b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x184f022aa)) (leaf 0x18e31461883)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xda19426845))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1d6394718c3)) (.fork (leaf 0x1422644b889) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1a233c48851)) (.fork (leaf 0x1ea1d439835) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1e638c698b3)) (.fork (leaf 0x1822c4578ad) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ba334658c5)) (.fork (leaf 0x1da1b43284d) (leaf 0xb5563234))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1e23a4738c9)) (.fork (leaf 0x15a2a4528a3) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19623445883) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x2023fc60881)) (.fork (leaf 0x1822e45b8a9) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 53 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 60 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1776e72a2)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xe619431823) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xcd593242))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x2023c4748b1)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1d633c668cb)) (.fork (leaf 0xe21b435865) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1d239c53867)) (.fork (leaf 0x1822844e899) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1021fc3783f) (leaf 0x129822))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1fe3ec758db)) (.fork (leaf 0x17e2dc4b837) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x2bb)) (leaf 0x1aa334648c5)) (.fork (leaf 0x1ce19c31827) (leaf 0x1d239434865))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1da39471865)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b635469893)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1622b448831) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1da3446684d)) (.fork (leaf 0xfe1bc3382f) (leaf 0x11d80a))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1f63ac718cb)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1b23544c859)) (.fork (leaf 0x19a2744680d) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x610a212422843084)) (.fork (leaf 0x17e2f45d83b) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 56 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(start h 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x150870)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xd619c32863) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1c23746a89d)) (.fork (leaf 0x1a626c49883) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x19e32c6388f)) (.fork (leaf 0xee1cc29833) (leaf 0x120890))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1da394668ad)) (.fork (leaf 0x1da2b45282d) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1b232462889)) (.fork (leaf 0x1d61bc35863) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1f61ec3585b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x2023e4748b9)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1578fe)) (leaf 0x1c634c61883)) (.fork (leaf 0x1ce1bc34867) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1d639c71863)) (.fork (leaf 0x1b22e44c889) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x10e1d1)) (.fork (leaf 0xf21dc33837) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1822c457831) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ba344668c5)) (.fork (leaf 0xe21bc2782f) (leaf 0xb956b236))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1f23646b8c9)) (.fork (leaf 0x19a2744688b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x4e01c)) (.fork (leaf 0x1822e45a8a9) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(pinD h 62 1 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17def42a6)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xda19431825) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x116a2b)) (.fork (leaf 0x16e2644b893) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1a233c66851)) (.fork (leaf 0xf21d439855) (leaf 0xd159b244))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1f63dc79873)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b633c658c3)) (.fork (leaf 0xda1ac2682d) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x340380600a113c27048020) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1be35c63897)) (.fork (leaf 0x18628c41803) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x3f43f87e0fb1e43685d07a)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1151c5)) (.fork (leaf 0xd219c32849) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ea3a472865)) (.fork (leaf 0x13a26c4a81d) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e635c69893)) (.fork (leaf 0x1021e43a839) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x109151) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1762d459833) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x108a0f) (leaf 0x11e88c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1b634c6585b)) (.fork (leaf 0x14224447889) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x18620c21803)) (.fork (leaf 0x17e2ec5983b) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 58 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 80 [79, 78, 72, 96, 112, 16] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(low h 125 [126, 127, 121, 109, 93, 61] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x14f8ee)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1021842f851) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1a625449883) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1a233c6384f)) (.fork (leaf 0x1e61d439853) (leaf 0xc758730c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1da3ac6686d)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1a232463889)) (.fork (leaf 0x1d61b435863) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1ba2f44e895) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1b235462855)) (.fork (leaf 0xf61cc3583b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1722d452895) (leaf 0x14ce92522)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1568fc)) (leaf 0x19631c61883)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1e6394718a3)) (.fork (leaf 0x1722644a889) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1c234466891)) (.fork (leaf 0xfa1d42a835) (leaf 0x124818))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1822c4578a9) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ba3346588d)) (.fork (leaf 0xe21bc3584f) (leaf 0x11b806))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1b235c6a899)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x5)) (.fork (leaf 0x1722dc54839) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 54 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x17a6ed2a4)) (leaf 0x1822fc5d8af)) (.fork (leaf 0xe619c31843) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1a233c668c9)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xcf597242))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1ee3d479873)) (.fork (leaf 0x17e2bc5388f) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1d6334658c3)) (.fork (leaf 0xda1ac3284d) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1c22844e891) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ee3646b897)) (.fork (leaf 0x14622c41803) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1f63cc7587b)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1aa33462845)) (.fork (leaf 0x1ce1dc33847) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1da3a4728a5)) (.fork (leaf 0x11519b) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1021e43b875) (leaf 0x12681c))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x19a3144684d)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xb212422809) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x19e2bc4888f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 57 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x173ee02a0)) (leaf 0x1822f45a89d)) (.fork (leaf 0xe61ac32863) (leaf 0xea1941a825))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ba3546685d)) (.fork (leaf 0x16a2644a893) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x19e31c4784f)) (.fork (leaf 0x1e61ec39833) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x2023c4768e9)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1d236464889)) (.fork (leaf 0x1d61ac3184b) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1d239c718c7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1fa3ec758db)) (.fork (leaf 0x17e2dc59897) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x2b3)) (leaf 0x1ca324628c3)) (.fork (leaf 0x1ce1a433847) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1762744d88b) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ae35469893)) (.fork (leaf 0x1ee1dc39867) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1e22c4568a9) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1da374688cd)) (.fork (leaf 0xfe1bc3584f) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1da3ac7186b)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1b235c4c859)) (.fork (leaf 0x19a2744888d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x6a054)) (.fork (leaf 0x1f22e45a899) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 55 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(start h 1 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1816fb2a8)) (leaf 0x118a2f)) (.fork (leaf 0xea1a432825) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e639c728e3)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1c234467891)) (.fork (leaf 0xfa1d439835) (leaf 0x123816))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1f63cc71873)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d633c6588b)) (.fork (leaf 0xe21b42682d) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1c629451883) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x15226444809) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1d21c434865) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1ba2744d81d) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ea354698c5)) (.fork (leaf 0xfa1ec3985b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1762dc59893) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1021c437851) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1722a453889) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1f636c4d85b)) (.fork (leaf 0x16224446889) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x19222424809)) (.fork (leaf 0x1f62ec5989b) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(inc h 59 6 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x16c6d129c)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x10aa13) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x12e25449883) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1be344678c7)) (.fork (leaf 0xea1cc31853) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1d22c454889) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ce35c63847)) (.fork (leaf 0xde1b43584b) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ea39452865)) (.fork (leaf 0x17a2744a88d) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xfe1ec3583b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ea2f45a8b3) (leaf 0x14c691520)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x185703604)) (leaf 0x1a631461883)) (.fork (leaf 0x390360680ca18822024) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1d639471863)) (.fork (leaf 0x1b22644b889) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e2344668c9)) (.fork (leaf 0xfa1d432855) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x1e638c59873)) (.fork (leaf 0x1e22c4578ad) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x19a32c6288d)) (.fork (leaf 0x1da1b42682d) (leaf 0xb6565234))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1e23a473869)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19623c45883) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x2023c460881)) (.fork (leaf 0x1822e45b839) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 53 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 90 [89, 94, 122] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(prev h 60 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x152874)) (leaf 0x17a2b44e83d)) (.fork (leaf 0xd619c31843) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x16a2744c895) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xce595242))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x17e2c45788f) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x19e3346584b)) (.fork (leaf 0xe21b43582d) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ce38c63867)) (.fork (leaf 0x1422744c821) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1f63cc758db)) (.fork (leaf 0x16e29c4b837) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x2bf)) (leaf 0x1ca354648c5)) (.fork (leaf 0xee1bc33827) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x3343685d09e13826c4901a) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e635469893)) (.fork (leaf 0x106a0b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xc214426811) (leaf 0x3e83f07c0f51e43905a074)) (.fork (leaf 0x16e2d4598a3) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1da3346288d)) (.fork (leaf 0xfe1bc2782f) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1d638c6586b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ba36c6585b)) (.fork (leaf 0x15e2444788b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x640a813024043084)) (.fork (leaf 0x17a2ec5983b) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(start h 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(low h 77 [78, 79, 73, 93, 109, 13] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(low h 122 [121, 124, 126, 114, 90, 58] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x172ede2a0)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xce19431843) (leaf 0xda19416825))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1be33c6584f)) (.fork (leaf 0x1e61ec39863) (leaf 0xca58d240))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1da3945686d)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b234464889)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x17e2e45b897) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x18c7112ae)) (leaf 0x19a324628c3)) (.fork (leaf 0xee1a433827) (leaf 0x20238440861))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1e639c718a3)) (.fork (leaf 0x1762744d893) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ae354698c3)) (.fork (leaf 0xfe1dc39837) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1622bc48831) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1a23346288d)) (.fork (leaf 0xde1ac3384f) (leaf 0xba56d236))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1ca2b452825) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1f23646b899)) (.fork (leaf 0x19a2344580d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x5b036)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1616bb574)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 55 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 62 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x154878)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xea1b434865) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1e2344678c9)) (.fork (leaf 0xfa1d439865) (leaf 0xd259d338))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ee3cc71873)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d636c678cb)) (.fork (leaf 0xe21b43284d) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x14e29451883) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x15224444809) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x1161fb)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ce324638c3)) (.fork (leaf 0x1d21a433865) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1d239462865)) (.fork (leaf 0x1ba2744d88d) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e636c698c3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1e62d459893) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1021c43786d) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x15229c52889) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1f636c6585b)) (.fork (leaf 0x1a224447889) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x1322240c809)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x1686c9590)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x16fed829e)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1021842e821) (leaf 0xea1541a815))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1fa3746d89d)) (.fork (leaf 0x16625c49883) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1be3446784f)) (.fork (leaf 0xee1cc31853) (leaf 0xc8589310))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1da2c45682d) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1d232463889)) (.fork (leaf 0x1d61b43584b) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1ea3646a855)) (.fork (leaf 0x1f61ec3985b) (leaf 0x128820))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1722d452835) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x188f0a2ac)) (leaf 0x1a632c61883)) (.fork (leaf 0xee1bc34867) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1d639c718c3)) (.fork (leaf 0x1722844c889) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1a233448851)) (.fork (leaf 0xf21dc39867) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1622bc54831) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1da3346584d)) (.fork (leaf 0xe21bc3384f) (leaf 0xb8569236))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1d239c64869)) (.fork (leaf 0x16a2b4548a5) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1c23646b899)) (.fork (leaf 0x19a2444688b) (leaf 0x12c828))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x7)) (.fork (leaf 0x1722dc4c839) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 54 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 61 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x153876)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xe61ac31843) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1aa2744a815) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1e2344678cd)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x122894))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1ea3cc71873)) (.fork (leaf 0x15e29c4782f) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b63346588b)) (.fork (leaf 0xfa1b43584d) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1822844e821) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1be35c69897)) (.fork (leaf 0x14624c41803) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ca35462845)) (.fork (leaf 0xe21a433865) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1ba2844e89b) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b635c69853)) (.fork (leaf 0x1021e43b839) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1762d459893) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ba3344684d)) (.fork (leaf 0x10616f) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1f637c6d85b)) (.fork (leaf 0x19e2bc4780f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x12620c09803)) (.fork (leaf 0x17e2ec5989b) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x176ee62a2)) (leaf 0x17a2d45689d)) (.fork (leaf 0xd619431823) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ba3544e85d)) (.fork (leaf 0x16a2744a893) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1e61cc31833) (leaf 0x121812))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x2023c4768b1)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x19e334658c3)) (.fork (leaf 0x1d61ac2582b) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021fc3b83f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x17e2dc53897) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x2b7)) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ce1bc33863) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b6354698c3)) (.fork (leaf 0xfe1dc33837) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1822c456891) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ba3446684d)) (.fork (leaf 0xde1ac2782f) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f63b47586b)) (.fork (leaf 0x1171a5) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1c23646a899)) (.fork (leaf 0x19a2b44e88d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x72064)) (.fork (leaf 0x17e2f45d8b3) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 56 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(start h 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 93 [94, 95, 89] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x15587a)) (leaf 0x202304588a1)) (.fork (leaf 0xea19422825) (leaf 0x20230440841))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ce394718a3)) (.fork (leaf 0x10d197) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e234467891)) (.fork (leaf 0xea1cc32835) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1f63cc69873)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1d636c658c3)) (.fork (leaf 0xfa1b43282d) (leaf 0xb4561234))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1d239c728a9)) (.fork (leaf 0x1c62cc51883) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1922a444809) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ae33c638c3)) (.fork (leaf 0xf21a432829) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1da394628a5)) (.fork (leaf 0x1ba2844e88d) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xfa1ec3585b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1e62dc598a3) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1021c436869) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1622a452889) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1c23746d8d5)) (.fork (leaf 0x16228448889) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xba1340e80d)) (.fork (leaf 0x1f62ec5983b) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x16bed029c)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1be17c2d81f) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x340580a012223846010) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1a233c6584f)) (.fork (leaf 0x1e61ec3a873) (leaf 0xc658523e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1722c454889) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1d21a432829) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ea39462865)) (.fork (leaf 0x1ba2844e81d) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ba3646a855)) (.fork (leaf 0xfe1ec3585b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1e62ec59893) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1857032aa)) (leaf 0x19631461883)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1d6394718a3)) (.fork (leaf 0x1722644b889) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c2344668c9)) (.fork (leaf 0xf21d432835) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1e638c69873)) (.fork (leaf 0x1622bc56891) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1da334658c5)) (.fork (leaf 0xfa1b42682d) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1e23a4738a9)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1c23646b8d5)) (.fork (leaf 0x13623c45883) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x2023e460881)) (.fork (leaf 0x1822e45b899) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 53 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 60 7 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1776e75cc)) (leaf 0x1fa2f45689d)) (.fork (leaf 0xe61ac33863) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1aa25449815) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x2023c4688b1)) (.fork (leaf 0x1622bc5388f) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x19e3346588b)) (.fork (leaf 0xe21b43584d) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1c22844e899) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1021fc2f83f) (leaf 0x1298a2))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x2bd)) (leaf 0x1ca334648c5)) (.fork (leaf 0xee1bc33847) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ca38c52865)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e6354698c3)) (.fork (leaf 0x105177) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1ea3545a875)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1a23344684d)) (.fork (leaf 0xde19c2782f) (leaf 0x11d88a))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1be3746d85b)) (.fork (leaf 0x19a2b44680d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x2402803004003004)) (.fork (leaf 0x1f62f45d8b3) (leaf 0x1646c1298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(prev h 56 7 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(start h 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 93 [94, 89, 125] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1508f0)) (leaf 0x17a2ec5683d)) (.fork (leaf 0xe619c32863) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1c23746689d)) (.fork (leaf 0x1a62cc49883) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1be33c6588f)) (.fork (leaf 0x1e61dc39853) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1da3946686d)) (.fork (leaf 0x1da2b44682d) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1d232462889)) (.fork (leaf 0x1d61ec3786b) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1f61ec3583b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1722dc598a7) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x18bf102ae)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xee1a433847) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1e639c718c3)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfe1dc39867) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1e22c457891) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1da344668c5)) (.fork (leaf 0xfe1bc35867) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1b235c64859)) (.fork (leaf 0x19a2b44688b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x5602c)) (.fork (leaf 0x1822e45a899) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 62 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x17e6f52a6)) (leaf 0x17e2ec5783f)) (.fork (leaf 0xca18c22825) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x202384688a1)) (.fork (leaf 0x1ae2644b893) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1c2344678c9)) (.fork (leaf 0xf21d439835) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d633c658c3)) (.fork (leaf 0x1da1b43584d) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x10e1a1) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ee37c6b897)) (.fork (leaf 0x13224444809) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x10ea1b)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ae324638c3)) (.fork (leaf 0xd219c32829) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1d2394628a5)) (.fork (leaf 0x17a2744d88d) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1e635c69853)) (.fork (leaf 0x1021e434839) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1e62d4598a3) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x10a16f) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ce2bc53827) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1f636c6985b)) (.fork (leaf 0x16224447889) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x12222408809)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 58 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x16f6d729e)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1021842e851) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1ba36c6685d)) (.fork (leaf 0x13625c49883) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1be3446788f)) (.fork (leaf 0x1e61ec3b873) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1da2c4568a5) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1b232463889)) (.fork (leaf 0xda1ac2582b) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1ea3646a895)) (.fork (leaf 0xf61cc2d83b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1887092ac)) (leaf 0x1a631c61883)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1b22644a889) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e234466891)) (.fork (leaf 0xea1942a835) (leaf 0x124898))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ba3346584d)) (.fork (leaf 0xe21bc3582f) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f23a473869)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1b235c6a859)) (.fork (leaf 0x13a2444688b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x85)) (.fork (leaf 0x1f22e45b899) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 54 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 61 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x17aeee2a4)) (leaf 0x1822fc5b8af)) (.fork (leaf 0xe619c31823) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1aa2d44e895) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1c2344678cd)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x122814))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1f63d479873)) (.fork (leaf 0x17e2bc5382f) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1d636c668cb)) (.fork (leaf 0xda1ac3282d) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x14227448821) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x18622c41803) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ca33462845)) (.fork (leaf 0x1ce1dc33827) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1da3a472865)) (.fork (leaf 0x1422744d88d) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b635c69893)) (.fork (leaf 0x1021e43b869) (leaf 0x12689c))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1762d4598a3) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1da3746684d)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xd212422809) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16e2bc538a3) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1be36c6585b)) (.fork (leaf 0x19e2bc4788b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x11620c05803)) (.fork (leaf 0x1f62f45d83b) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 57 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1518f2)) (leaf 0x1822f45689d)) (.fork (leaf 0xd619431843) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1aa2644a893) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1be33c4784f)) (.fork (leaf 0x1e61cc31853) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xba14426845) (leaf 0x2023c4768d1)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d61ac3182b) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1d239c71867)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021fc3b86f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x16e2cc53897) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x2b5)) (leaf 0x1aa334628c3)) (.fork (leaf 0xde19c31827) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1b62744d88b) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ae35469853)) (.fork (leaf 0x1ee1dc39837) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1622b454831) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ba3446688d)) (.fork (leaf 0xfe1bc3582f) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1161a5) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19a2b44888d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x6b056)) (.fork (leaf 0x1722d44c839) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(start h 2 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x181efc2a8)) (leaf 0x2023045c8b1)) (.fork (leaf 0xd219422825) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ce394718c3)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1c234467851)) (.fork (leaf 0xea1cc32855) (leaf 0x123896))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1f63cc698b3)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1d633c6584b)) (.fork (leaf 0xfa1b43284d) (leaf 0x11a804))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1d239c728c9)) (.fork (leaf 0x16629c51883) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x19226444809) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1722dc5a899) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ce35c648c7)) (.fork (leaf 0xf21a432849) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ea3b472865)) (.fork (leaf 0x1422744a88d) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1aa34c62895)) (.fork (leaf 0xfa1ec3983b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1021c437831) (leaf 0xc4581300))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1d22a453889) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1a224446889) (leaf 0x12f82e))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1762cc4d83b) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 59 7 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x16ced229c)) (leaf 0x1822f45d89d)) (.fork (leaf 0x1021842f85d) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x16625449883) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1a233c6388f)) (.fork (leaf 0xea1cc29833) (leaf 0xc758723e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1d22e454889) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x19231c62889)) (.fork (leaf 0x1d61bc3686b) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ca31452865)) (.fork (leaf 0x13a2544681d) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1b235462895)) (.fork (leaf 0xf61cc3585b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x15687c)) (leaf 0x1c631461883)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1e6394718c3)) (.fork (leaf 0x1422644a889) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1a233464851)) (.fork (leaf 0xfa1d432835) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1622bc56831) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x19a32c6284d)) (.fork (leaf 0xe21bc35867) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f23a4738c9)) (.fork (leaf 0x16a2b4528a3) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19626c45883) (leaf 0xf15db256))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x20238460881)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 53 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1528f4)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xd619c31823) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1aa2744c895) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xced96242))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1622bc4782f) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b6334658c3)) (.fork (leaf 0xfa1b435865) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ce38c53867)) (.fork (leaf 0x1822844e891) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1be3646b897)) (.fork (leaf 0x12622c41803) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1ee2dc53837) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x63e)) (leaf 0x1ca354668c5)) (.fork (leaf 0x1ce1dc37867) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1da3a4728c5)) (.fork (leaf 0x10d19b) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b635c698c3)) (.fork (leaf 0x108177) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1181f5)) (.fork (leaf 0x16e2d459893) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1da3346284d)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f63746d85b)) (.fork (leaf 0x19e2444788b) (leaf 0x12e82c))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1f62f45d89b) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(finish h)⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(bitC h 57 1 5 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1736df2a0)) (leaf 0x1822f45a8ad)) (.fork (leaf 0xce19431823) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ba3546689d)) (.fork (leaf 0x13a2644a893) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x19e32c4784f)) (.fork (leaf 0x1e61ec39853) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1d234464889)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021f43a83d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1722dc53897) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x18ff1862e)) (leaf 0x1aa324628c3)) (.fork (leaf 0x1ce1dc34867) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1b62744d893) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xee1cc33837) (leaf 0x12581a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1822c4568a9) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1a23346284d)) (.fork (leaf 0xde1ac3382f) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1da3ac718cb)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1f23646b859)) (.fork (leaf 0x15a2744888d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x6604c)) (.fork (leaf 0x1722d454839) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 55 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(prev h 63 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1548f8)) (leaf 0x17e2dc5783f)) (.fork (leaf 0xda1a432825) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1d639c728e3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1a233c64851)) (.fork (leaf 0xfa1d439855) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b633c6588b)) (.fork (leaf 0xe21b43282d) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1e23a4738e5)) (.fork (leaf 0x16629451883) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x19224444809) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1822e45b8b5) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ae33c648c7)) (.fork (leaf 0xe21a433849) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1d239452865)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e636c69893)) (.fork (leaf 0xfa1ec3986b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1762dc598a3) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1021c437869) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1622a453889) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1b632c4d85b)) (.fork (leaf 0x14224446889) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x10c15d) (leaf 0x15222414809)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 5 (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1706d929e)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1021842c851) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1c23746a8cd)) (.fork (leaf 0x16626c49883) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1a233c4784f)) (.fork (leaf 0x1e61dc39863) (leaf 0x120810))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1da2b45288d) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1a232462889)) (.fork (leaf 0x1d61b43582b) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ba2744681d) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1b23544a855)) (.fork (leaf 0xf61ac2d83b) (leaf 0x1288a0))) (.fork (.fork (leaf 0xba15422815) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ea2d452835) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x15787e)) (leaf 0x1c632c61883)) (.fork (leaf 0xde1a433827) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1d639c718a3)) (.fork (leaf 0x1b22844c889) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0xf21dc39837) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1822c457891) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x19a32c4684d)) (.fork (leaf 0xe21bc3382f) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1d239c54869)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1c23646b859)) (.fork (leaf 0x15a2744688b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x87)) (.fork (leaf 0x1f22e45b839) (leaf 0x14b866)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 54 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1538f6)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xe61ac31823) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1be35c6785f)) (.fork (leaf 0x1aa2d44a815) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1a233c66891)) (.fork (leaf 0xf21d439865) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1ea3cc59873)) (.fork (leaf 0x17e2bc4782f) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d63346588b)) (.fork (leaf 0xfa1b43582d) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1c22844e821) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ae34c63897)) (.fork (leaf 0x18624c41803) (leaf 0x12a824))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xf21a433865) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1422744d81d) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021e43a869) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1da3344684d)) (.fork (leaf 0x10716f) (leaf 0x11e80c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1be36c4d85b)) (.fork (leaf 0x12223c46889) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x14620c11803)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x176ee65ca)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xe619431843) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1fa3746689d)) (.fork (leaf 0x1aa2744a893) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1e61cc29833) (leaf 0x121892))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x2023c4748d1)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1b633c668cb)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ee3a473867)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1021fc3785f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x2b9)) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ce1dc33863) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1da394718c5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ee1dc33837) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1e22c456891) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1da3446688d)) (.fork (leaf 0xfe1bc3384f) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1da3ac6586b)) (.fork (leaf 0x15e2a4538a3) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1b235464859)) (.fork (leaf 0x15a2744680d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x2102202402803004)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(prev h 56 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(start h 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1558fa)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xba15426845))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e63ac728e3)) (.fork (leaf 0x13225c4a889) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1e234467851)) (.fork (leaf 0xea1cc2a835) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1f63cc59873)) (.fork (leaf 0x1622bc568a9) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1d636c6588b)) (.fork (leaf 0xda1942682d) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1d239c72869)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x11e23445883) (leaf 0x12b826))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1722dc5a839) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1d21e434865) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1da39462865)) (.fork (leaf 0x1422744681d) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xfe1ec3985b) (leaf 0x12789e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1e62dc59893) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1be344678cb)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11f80e))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1722a452889) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1c23746d89d)) (.fork (leaf 0x1a228448889) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xda1341680d)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 60 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x32544dd445997b62de44ab89b488972f6c4e38b6f136d10f65e8809904ea036a21cca5314aa095221bc8bb123910d65ed89bd192a26ea213c69917a110962ab8520881f288c5148be8880f2714203440d87c60f24205c37f07020942204c20f132e101e4e4826687fb1a745e843f78aae02a411a43f58dda295435f43f18202040c12b43eb986e1e421f3cb6316aa14a21eecb7917b50f664aa895904a90f5611f8c1d04750f0e2018bdb138a26fa107cbd91326083c4cb43c186ee0dcc12843bf86020bba1bdc37d06f609421dec35106ae095a1dad05720cd0b8e1718ec087530b8c75f43a785c63af21cfc2e31d750e761718eb885670acc6ec43958566375a1c9c2b31ba90e461598dd2871f0acc6e842bd857a372a1c3c2bd1b910d7615e8dc686b70af46e2434d857a370a161c2c31b590d2e1618daa868f0b0c6d443418586369a19ec2c31b490cee0058d9c85b70b6c6a9433985b63542195c2db1a9d0ca616d8d4c85830b0469942cf859e348a193c2cf1a410b4e1698d1485770b4c68942b79a0a0adc15d8cf6864b0adc6794323979621ba18ccbcf0c7502865e480a0862f2d543158790861f2de417fc88315510bc64ab8bda85df0f6c1e442ed8dce1ce2175c73f0d9a1c72174c08b04a10b9e7698ed505cb22145ed42e39d6a000475b402d81ea00b407d42e194ae296412a42dd974a2ba20c7c18f0e3d01065eb832f00820cda16bcbd30e3a31ac38d42c59a5634b404fc62d013e2f62161cda10516368a15ecdbf0de6370215ccdaf182e36c2159cdcd052e373a158cd8f1b1a35a46088d6a8017002c6bf8d8a80170b7417082db1aaa0b646a382d71a6e0b3c69482c505660ae415e82c30562002c83290631971002e0058cc685630ac466a42c38586337a15ec2bd19d90ae615c8cfc85670acc68642c5858a346a170cd571acd0b7616d82d9058235ec6be8d691ad6355c6b18d531a8a34cc6958c0b1a590ade15b8ce104fa338a15bc2b719c90b6e6a4828f1a950b6616082d71a690b0616c82db05820aec15b8d071a12340467a8cf719e233940928ce285b70b4c68b42d9859e349216bc2d705a60b1468c42d7859e349a169cd0f00063442167cd1d0502347a162c2b30582342a159c2b9056633ea15cc2bd057233aa15ec2c3057a3372161c2c3058a418c8308cb6858b002c66242c38562334a160c2b3057633e2159c2b9056633a215cc2bd0572336a15ec2bd0582418482f8cb48583002c66142bd8562334215dc2b3056e339a159c2b90566336215cc2b90576417c82e8cb28577002c66042b98562333a15bc2b319ae0adc15c905b20b232ba15cc00b19790ade1588cca85670acc15b905d20b632c215bc00b197d0ace66682b1979a3322005cbc9197500260048c6900150abe0048c6700150ab60048c6500150aae0048c6300150a760048c550015001e0048c3d001500160028bf9000d0a5e0028bf7000d0a3e0028bf5000d000e0028bf3000d00060008bf100050a2e0008bef00050a060008bed000509f60008beb0005099e5e78bcb17c9095e5e68bc917c509565e58bcf17c109465e48bcd17bd093e5de800a849b2edc0054241971e002a11bcb21001508ce58f800a84632c74005422f9636002a116cb19001508a6519800a844f2264003421f912e001a109c895000d08464498006841f2244003420d911e001a100c88d000d07ee445800683df222400341ed910e001a0f5c84d000507a64238002838b211400141c19086000a0dfc705000d06de3818006836b1c0400341b38dfa001a0d8c6fb000d06be37b8006835b1bd400341a98d6a000a0d3c651000d068e32780068343191c003419f8c8a001a0cec643000d066e3208006831b184c00141878c22000a0b6c60b0005058e303800282c31804003415f8bfe001a0aec5fd000d056e2fd800682b317e400341578bee001a0aac5f5000d054e2f9800682a317c4003414f8bde001a0a0c5c7000504f62e280028273170c00141278b82000a092c5bf0005048600385bd0009047e00385bb0009047600385b90009046e00385b70009046600385b50009045e00385b30009045600185b10001041e00185af000103be00185ad000103ae00185ab000103a600185a90001039600185a70001038e2cd800881bb15ac00440d58ad20022069c4f90011034627b8008819b0bc400240cb85de0012064c2ed0009031e1758004818b0ba400240c385ce001205fc2e5000902f615e800081770acc00440b982c6001205bc161000902d60af80048167057400240b182b60012057c157000902b60aa8004813b054c002408b82420002043c11d0001020e08c80008103045c000407f817e001203ec0bd000901ee05d800480f302e40024077816e001203ac0b5000901ce059800480e302c4002406f815e0012036c0ad000901ae041800080d301fc000406780fa0002028c0790009013e03b8004809301d4002404180e6001201cc071000900d60378004806701b4002402f80d60012016c069000900ae0338004805300bc000402780560002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x36606c8bd0865f0cbc5eb471784fa00c2196c32d17ad0bce00282f282cb0a5c0b244ff855613fa0c8c19117a51c560cb8bd2833306645e946bf85161afa15ac00705691c3619b8bd6866b0cd45eb470786622f5a382c71b17a51c0e38e8bd28e031c5c5e946ff855e2ee237ec9bb17b51bee4da8bda8b4b00245df445b88b62f6a1a3c2810c290cae00485a48097012c5eb42d3868e0cac6cb82b11b3235fc6c18d6f1aae0b4a195cd7f06551be60e386f7853609aa0c9c19317a50c2e185831104a11bd65e8880b0c56109a22ccbdb11061162050cbd1013e028236ece0d0e8e383a36dc4a9098213e236cc41d04a10bb639f82ec8daf1cd4309874304cd1b5602782568cfb19f4681432b8656361a336c66d20551af63369028858b0b14697466b8cd634f235dcbd7008a014419845e3848e09145eb8257059a178c19b46b986020c14574466783a2199a35bc2191832087235ac1350172086a1accf2706b23ca2333c28106ee199a359ce5f0f7e3982358cf6d13963dba061cbd7065e030c198469d8eaa070c133800504ad1a6e74d82a31d311a467368e6f1cbe39847298c391c950cce1998bd68d1f2f5c19b8bfd06651a2e205852c8d130b445ec468796022bc2341c58b04d51a061e68c47078d19fe2ee8ae88b930b442a58440884b271c4e18be88757255c4ad842486770b34238844481bf2f4406f8bfd01b50b660f381e504a10b0e3788730858305d413042bd8756272c5ec42b9883212a422042b384fa1722005c2b90cfe0acc15e82cf1b7a0b0c0058d570582357c19d82b11ae5002e19d82b105b235dc6c4800b1b3d19fe6ed8de4857337e46fb867f1bce0ae46f4467f859e36e41c383950697376c6f142cf869619fc1958d89059e0b646bc467f9b360cac6bf8d8686570b3c6ba8d5705a70adc6ad42cf856e0b046b042b7865619fc34082cf05a619f415b4681858a34c233fc66b1a7d19f667f85ed1a0119ee75380071d5119de77080051dc519ce5eb8eef060a3bc2338cf9b08063e72337cfff09824002336d0270a82409219cd047055e412216dd04f0012414216cc2c11aca0b6c33582d91a850b0619c866d058a0b02336c66b1a810b1669582c517a2026c696466b9a7202ac69d46699b1a363c35586a504cd199e04880848ccb173c34a466384ce194e14782568ca3175c38f464f8dce1cda324c00105fa1922326c21f04cd192e57d8aee8c930b1c15f4647959a2aca2cfcbd107ca0f6c2cf84268c8b3f7c23c8fe08c8728fc320cb0115dd18fe305862e8c771bcc05587a504690dae1b58bd68c73177448e463188c20952317c8b511760f22316c7350c260584133462397b2186465189988c3326445ec46138e6206bc39a461186da0d8c12b460f9482290c12a460d8e322f4a305c3e317ad18261ff83ca8bc72f5c12182450492095c1af85e317cd181e0e481cb04a118065eb83370082112422080cb0c0118161f8804301b1180605982568bff163c1e545fd90260a245e940bf817e095a2fdc883137d17e634d8bd08bef303410d45f5848a04c410e45f387e2095c02180e08be3076c0c1858f0536097a2f7c14b0469178e5eb84a306c20cda2f0c1cb0109177645988b904a9176e238847304ad10b6217842d04a117665ec8997192226622eac3bd0661174e130826b187620022e8c99317b1173620c852c88fb2f6c4df847d1369171e122823c8b8b08d411d80ad0b87091c12b45c18132035a2dfc6a70d522fa22decabd15722adc55d82670d421a8c5f445bb9fbe2afc7f045b993be278413345b78e9e2fa22dac217180e086a260c4c117ad04ce2398133088d0c8e5eb8bd9041e264c16a83228b67099c00283f08b63147c28982348b5f1ab43578be88b5b187c34a45ab8ebe1d745f4446b92ee11aa2d4c54b0735169e5608ac717d1168e4dc8bda8b43293c52682548b3f189c5ec459d9c2638a22cdce5f049639822cbc99b17b1164620c847a8b0b26fc63b89bc8aef11fc5f34575853e03fa2b9c6c90d7d15c63768aa88adf4044155901288bb203c412845d186209822b6c29b01fd11f60cf847c8ad70a6425245699fbe3f845668acf04cd1236407848c8acf303c07c45658796313c1e345639e8a3d5a2b0cfa7053a3ea229bd0310a6d157e14f80f88ab3314429445498832148a0f4c87f03d22aba2a2c96912e60f1a26fc4df207514de26f90388a632ae455b8be88a231bb42324507882613c2281c52b185e1482131c263185a097a27ecbd3101e13ee5e9871903661c5a27ccba715e1138e5bc84e2806f00dc5eb44f78ed61afa27ac53f0a4d13c62ab847a89df20a4276c7410e7113ae5778cad15d9139e3a0874517d113967ef84751fc1138e44189b489bf40d4156903689a31bc455444cd98a60f3a25ec7830f02095224cc971093112e65ce8bbe896f1dfc3be8254830f061c12a44af94960c3a253cbdb144e26f2252c1df04bd06a60d48716893325bc12a448d904a074c130445d904a1172245c71717a512263858738890b2dac5ba8be888f7073423d447d844e099a204c40917b111ee29e852888ef25dc3bf86570c2911ae4ba825488d30ab42ba42fb853e09a217ac2fb05ea0942233c441089202cc238825688cb0a2c3b986c70d7d118e13a81d304c91186376873088bf0a2c36386be88bb071c134445b937a) (ReplayFast.packedGroup 6 0x218e30e834690c3097c610826490bb14fc291485b8992127a148cbd10c56207434a427184e20a441324855853e03ea429c80f1001214614d80f4909f24fc49d8be88a6327fc5068530909b2f5c2588047065d212e11c8c1b047521261178aec908f2024400484582e20942421cbd10b7a20cc420c5d70af920fe14c826a907b105c20a8250866b1c1c6208334907728ec51e825490732024400483784ea071c135483395762af4133481b813e2f4240ccb0115e9205618087f88db3106c36c45c197a20a142e0442b828e1c6a214c42b08520942409cbd3097e04dc0c88c1f0325204604c839a901b2f5c16884bf065d201e14c827b02d209aa401cbd3050a04ac0c947f9807a060438b431386260c5412847f390fa1d7216ac2d517ad19ae7f1866a8fdf3f0c7ea47e99f863f421cfcfb71f260e7a3f3cf711f011f967a68f628f373d347af478b9e563cfa3c4cf031e2d19ee7818f1c8ce719ec33947879cca39e23c2ce651cfd1dfe3318e4e8ee338e4727469b9c7239521c7c38f1c510cf619e8e048cef37b4702439d867a37fa1adcded1bfd0c9e173869b1e590b9e17386771e310b9e173832706b60e7476542e785ce3c12193c69d064e1e2c748469d8d321e2473d46998cde1e1c733466f8cc61e1472846638cc61dfc71d4663871e1dc4715438f869a1a6470a434d867a0e3c700433d869a0cf46f74605803a006c3028bd08063003c006827d00be0bd401840858502023c0ee808486db0db449b894106c6198a336c74d037a1a7227bca3d05161bb436584f68ae70a2c52487810ae510165188870876b2ecc4a84371880a0dc2051c40501450ade15b879a858b0adc6c182c50cde36521a6c2b7069a0ed46c2456f8ade19b23cac56f0f291e3e3c787948fc73f747f747df9fb63fba3eccfdd1fd91f567ed8fec8f9f3ef47e647cd9f7a3f2a3e5cf8b07511f267b48f7c8f8f3dac7bd47c59ed23dea3e1cf451eb11f067918f368f7f3c9479b47bd9e4a3ce23dbc3931e1d0b8e74282e28f673a1c17147b19cba39c23d7ce5b1ce11eb672e8e728f5738c4722400b801638823d4c00b1c3d1e6e6c1834c856f1e6c15b8d5c8f3735646b842dba07e0b6a1cad03d05b50e1e81f9042869740f482142cf859e3822192c2cf1c0d002e167800b1c150b4e1928df0859f1e6c1a58395070e0b4c1678dba8f370c946fa4797864a37ca16dd04105b5137e81984de8cdb408c3364795a04219b235ed01f0d791e4e80e86bc8adf3ff42b7478f9ff615ba33ecff90cf91e367fb867c8cd73fd433546719fe619aa1d4cf9907510e9e7cb83a68ac33e542b086711f4115862b08fac8d373c5433bc2e71e010e4e768839287233b3c1c8435d9d9a0d72339cec906b50b9e1ce86730cee3b1c1738ed68cef19dc77246738ce63bca171ce9705c50d0674a834086533a4c194467b9d1e0c9a1cec78b073a19ec746869b1d3919ee33d8eaa8f1739dc3c4ce630f0f39343c2ce370eff389c3b8ce110d3337f41c7c33d1bd50d366c982c4867b19bc34c838f069a36cc6c8833c8d33376c6ee466f9b020ed66ac8d6c857733c415d433999de0aea16dc3b505b60ce482642db85b641521dac3b50cde0ce4825466f85b6414a2b7c56f201e19bc803456f8ade406233ec67d201a19bc802467d8ade405a335c66b201619bc801466b8ade40521d4c3a90ce23e921d4c5611f610e9e1d386711f450e9e2b08fae873f0e7c3388f9e873f15847d5439387260e7c1738ede873f19dc77643938ce63bea1c8c39107260b9c76e43938cee3baa1c8c6731df10d761ae839105ce3b6a1c8c6771dd10d763398ef686b70d6c1ae82e71db10d7633b8ee686b719cc77a42e385c60d6c34d8ea486b719ec759434187520d0434d8ea2868319ec7584329874e0ca434d8ea0865319ec7574327873e0c9c34d8e9e864f19ec7564325864a0e4c1698db706b90c966ed8de0858b0b141c8835b068236d2162cddb1bbd0aee194866b058a0c9c15d83250cf9177e2ef804b17a10cde7c883e51f1d0afe5178bda817f00045eb8337008202fc15f4331806a2f5c081804f021e2f4419883e50d3116de4e389c30b6e101a3b0c55b0bf5178614080a90bc1048e145817b028e048a328c273026e086a323c8790c8d186e00088b110fe214a30ac2810c361852327c73f0c9d0abe1578b951771100e20189e3079917de1458417025a048a2cfc3e30b3d17d65e987430ca1171e14080a9010904c612281310bee17d22dfc28b0ae5050e0a185c68b7b2adc55c85bf0b7912e65138a2f079d018602e80610e61052614581790292048a004c009097116b65e886550b5911de14084768d2f2bec57742eb85d62f4a1fac28b07e9166614583f48afb2f4434b8c7307f912b61308c2304c9065e1f082af095a15f42cc419597a6065460981968acf14a46298524835306a45e940fd8ace03f2288ca550a21030614780c08ebf001c41f471f8e3e2f4a1cdc39b17b11d7600088528eb7001444d4759855e166206dc0db17a11a5634a8bd08d271a4c5e847578d2e2f423a8c99917b11d1e4de8bda8e7726dc5ed4733937e2f6a392c99517b10c6605583188e43000415f471d932e2f62301c0030c050a7614e8a348e370a2c091439987322f621d1c3a317b10e861d08bd88e130a5c38447198502021206bc0d717a1))) (q (q (ReplayFast.packedGroup 6 0x283e3bc877704a9282e0df82669187008400f80190b86230a504cf6d075a3dba503cd8f021a3632500cb5b0dfd0dae793836b1e5127fe307885f0eb90d9e7948f2706ce2f5a3f3cf27189a3ca21cfc7e7073d25b64b68bda93fb198432f85a093d3293c57449e7940a27ea21bc883086d218e1ed8bd8821304243528bd08ecf1d9c31b886293ab0a6c07d461d8cae18743b389d493c705bc0b9825093c30f644354305860a2f5a03bc21500ee086a4efca2717b5230e1f888c28b8709142e1452d86ea14fc29649dd8dce1cda4edc73f0dca1ce24ebc557039a159a4b3c96712d609524eac96b0c6e0d1a4e7c185001a0c1c01e89ce93a300f419749cf8e2e09424e6c5eb137f173c15945779fbe3f8432285768faf397c3eb8e60933f2f5c1998c3f0e0d0efe21c83be88d3267c23445d597ae12a42ea49998902095c56689988d77030c35d8256937b160c7e349bb8c4e099a4dcc6610cbe09524dbc0ab0df526d62038bda936302ac2d149af944e1bea4d6c77b13572df45a349a58c3e217c12a49a3828e08d240dc80b0c561a5204dc09b103526863b78b55168d267e4e58bda8bab2f5c17c85d4933b0b5415c8bd6933704bc10a49998006099a4cbcbd705a218024cac8810eb908e611e8c0f0471264e15f8732932304bc220498f944e17ea15ac1050569263643d85a2931328e41dfcb79168d01be07c806f01e907ae2c383be830f05040f58186930f3c4c7988eff0f11216e1ef83791109128606b807501b1070e250885a837b383470781bd0386095a4c0cbd705a212a419740b1842a02c410c497b97ae0b2c386497997a61b4c58087008a9314ec2a44977895217224bac2cd087d24a65e9813711c300fc0b9819283f307f40fc844091b314f447148978782225a444c29704cd1f2e5ec8b5511f10e765ec88f70e490e3e80488e086730ce46fd8bd111b235ac1ce859d120e0e3a3dbd00911110cde19b87ca873f24a419b839e8cd740243354671a01219c22b0c3370ac11e5e19c87968ce72284339435d91420d721c8c8a107210cf645087b6864b0ce419242d386720b4a15dc2bb06720cf2167c339059d0b9e19c88a105760b9a3bfc33905761dfa337c339057619ba193c2bb067222841938f3e92e30aec19c839c8d3b0ce415d869c8d330aec19c86991cf1259619c82bb071d0d3619c82bb06990ac619c82bb0561198e19c82bb0cc639523d5c00b0f551e3e804878e8adf40242b74795a0121e5233ed0090cf91e36804878c8f9f24a43e747cd92521f321d3c337074d0ea619b8f8d0751258e4948fb88b0724a47dd455d8caa196412a42a78aba134c20082a70b060caa4b0c6550cb20b824aec14b0e3500e60c98039033125460bc817d04a1253612b85db059a110a4a5c183030a09424a4c59b1cd9250e57b8afd17d11f6e5e985f50bae1d0c4a147d78fb61f5c133494792c6259412a494597a61c7c4a1cc7d0c19204e5e98047050a204a49dcf2706da3ca249acbd107c600f406b40df97a209d406f493385fa0c0c12849318c6a168a497cba715d124b614d826486ab0aec19c834d0dba16721a9c35306aa2f9a1cbca2713f5027e16a8397013e17422e0cbd1008e0fb42e042b78a960ada486cefd1e0d1ea613a858b0959002e19c87a9125a37ec495890d001524b6192800a925723546f349299f6629447da43399b5e04ec6d842bb92520aec2ef833892532f4c5eb8339009a0aea19bc33717ad24861f78bd0921b0b4c167490989aa127a483c6dd1bd100ee5e9803b095604dc0c9405780ae00dc38b490596f6292c5a348ff9b1e04246c6420184022ac247ec2550b421bbc22f48fb80be00ec38b48f997b20b5431585d091ef31cc2cb48f5842608343924055806e015438b48f389ae127a478c883156923be0bf88ed853e098a164c2c905be1c821f7c8ed07de2f5a476ca1d17b123ae01f871691d303341d6825691cf057c0ad86928403080455440b7816e095a472c73f0dca1ce2471c5570a5902160548084913f0a6444f400996ea002244dc73f04cd067e37d889b0e66067c13348e19fb21f8c44488df9fd23fac2728fcf1fa50b1642b875c856f026446442b1856e0ac416248dd84662fa246dc30305fa074246cc33900960aea46bcf071e350c5e40e831691ab38340dc8e0e91a7224c30648d18dce2ac40df873891233f147e9470591221c12467c34b072922ae16186f11155233670687551c1d232e71a8e3c919304dc10a48c78a7a14b2462c5eb04a916e67b685b91edd0a8609b844683bb0a4c150888683b7076c0ee825083a3073c0e882509187029c06048c19242324c49148bb9c1a1d34707489991322f6a443c46f110d22be399819f0df51b0636086be915b1bc416188ab82a61ce2454c6bf04a9229e14f80f4914b3d947bb48a38236045c0aa862c91433b0c16a8ec4913f05fc12f489d86060bf416c489b97b621dc39982131249226644c84070df9129614d84a491332f6c63b863510cd225e1ef83c8912b1c040ac870291272bec5828be8912331ec306488f9fae3fa2446c3ff078d222e4418924857b0af412b48898f1e1e3426f8793069614dc1ca488788da2f9a3ddc7bb04cd22161e68c49079121c671e8e5290db21b4649886f8bd2248a436c5e9124121ae310834690d3067c3b0486797b6101c13388770e65) (ReplayFast.packedGroup 6 0xe3e7e783a71fae0e3c3f18fc50f6e3f042dd8fe897032f5c1ba83db0c5d2dde02e871696e72f6c2ad82fe935725a44d54b6d84e620fa032c065114d2da609b827303a2024410a4b67948610f25b2c13508e6111a465ce6d0d221acc4654b6394861a1a06ac0dd01aa111a530c4c114c229442204a938bd22a4a5aec55b0aae2aaa5a9cbdb170a18dc55b4b4f8dce1d2439c4b4b97b621dc4e2838a96833c9c4a08f289677166c7344a0b912a282c38145398a721d6259cc89b05ad2cde45b8b358bd62472259c4b317ad2cce5548ca915552cc62f48b299282247a593cfe51fce16ec7e087e8964b3f7c7f08acf15a12c8e5a88988964302ac2d84b1f8bd21d0c39a49bb93762f6258ec89b0da60b5a58dc09301c102b614d823b015a08d258ccbdb080e2a0431a845a962f0ae42548b12962b091410d4b13816611224ddc9bb0811230e04988c295172f644e28a8a962320cc43d8ab2961b029c14d856d00f608ea584ca490b7d284e0538a12960f09241218be69607005c008840a902f04ec40b8741031d01c6053807095ff1dcc5a34af98de608f230ac6330c291dd6122814504711dce3b9877504a91c2636687b90e7e1c22579c2a3105a118a575c8a310d9241637786be8ed31da44824ae38d421a9c2b447cf9d160a2474442cf8f9e0b3c5698e02859f0b3c70d4ad39c1a383c6148dfa95a33f7c47b8fe0959309cc0ba86f8958f13545584ac197a620244bc493d927a247a47dc17711f52afe51f84bd168d2ae630f8346956f2f6c37d8c9f0e752ab64fa83050791285e15f83c68183095c2e1809700db285450b806d01812a962c7817f04d52a865eb83db05a2010254fc2d9148e1c6a46acde908ee2f4c70b8e1911aa37ec1ad4a9d8e3a2a6e1f28bd687a30bdc1e8483f838e20fa53fcbd30bae29fa54bcbd30e7e1b3c3814a8d8de22aa24b9c97317b52a2e432839c95032f6c203826710f61cca53fc153128929f62ee89cc8347068c34949ff87c22f9a1e8c3db07a11ec64a389fe843b086c606821c87432f641d08c0d07451eb63d887ad1cbe398472b8e4b187106863ab81a10d29258e13a88a183a609aa3e6c1df1259160e2a08b5113ad0526097814887530ea42c1435d87521f32194c32906b90c961928e1a8f9f0b3c70e45838b061f3a1d3c5831f910e4e1d38f711f090e461c888a107263c42412c3911e1915861c88f0a874f15844b1428d9f120e9a0c7c5df031d0a261448bd3051a20945e845fd8bfa200206dc60f01b527fe08389fe94f722fc57449e181de2782536c11514ae177416a875c8613163c13a817f107d0b2618483730591094e083825290232f642a58810933b217c4ce49998952130457847f9860e1fe247ec11511f9222649b86111282222247bc48313310026516800891eb08345ec821311ee23d233bc76b0d8e1afa19ac33517ad11de3cb86768713187c31b8476870b029c07d40738b1601ca03fc4c100fd01ce0398bdb07120e145314a678de61bc411f829a94cb22fc45e825494c70afc51383cc94b712ec25a8be68bf72f6c11d8b870bf5132626484d904f129162c485228b0b197421ac82d0ef6214a1c5c58517b501ce1c4838b00e60c141c28434875b3e1c1d3438d94a2292c291438b916a01ca031c0630e2d09e613b826d17cd036e12a86eb0eca10f203fc46d089101f65ed895716fa1bf2039c28f070a01f4039807f00f20eb41c683890716036c13c8434945f177c197472197a6173c4bc443d8d961afa21ac58b079109e65ed8a310ada17b421b425381d6255444089fe8433162c29341e794960c3a06fca110539036e06f821901be162c5368a6517b6254c06d8a6d17b6254c0f3865b0879079e0f3816d0dfa2df453341e7974a2f6c4a982e114c6299a06dca6717b6254c53e873305ca09e413e865b0272036c53f81e705b2094c523872101f603fc601843684f32f6c4a98a7b03a6296c5e9804717ad08665e886570cba196c0e98bdb12a6299c2c5843518ee1ccc1728a81148a086413c8ba5151909e65ed843518ee1ccc2918a5b14a2104c5e9886110f60a8c545421997b60b945408a4518ee162c10c8217145e09e409d8bd30bea2a5c5ed895305c221f44338255096e2a2254bc52314a221ec44086f104ce095435f879913b52a4e3a1873695230a6c1ea46ff96be1bfa547c87b115a099a546c2e114c52a2e45588d104cd2a2636f86c095031c644a9858b14fe291c5d282e114c6085c09782510c922f5a53fc5230e32291a53ecb8517b529ee0b6845a94e7077c4714a6d83a629b2531cb5514c529b613a821894cf077c14d87610475299613a80e094c71da44d54a5b97b6149c2ad8733110228ce47e825481bf28cc50280df17ad28ce5ed895313f62e942ca81d31465291e20f842104a1172e2e582b2948b01742ba4a3587fe0f4a519cbdb0a4e156c441873294630a6c1ff80fa945f09cc10c48fd81de03a43b288fc866f0cdc3e64a2b884a1ce43a9874b080d0dae77f8f0686cf0d9c1b58be694470d344b2859d11aa37ea504ca0917b61ac45ec4a21940a2f62038c0fb180603fa036c06d00e2086250fca37103128767b98a1992c63e0c2b0484b804200642e180a71095157e032855e942f01e403f8218942b01d403d82189427008400c829b0b8917e65e8842718d617e244dc7431135)) (q (ReplayFast.packedGroup 6 0x21ec64345df90f62b345ea81ef0eb50dc64e6825486df168c1b6cb6f17d10cfe3738acf1771032e5eb80d117a61c0416b8a2f0bbe1cfc1eb83330e2e032c19f8b9f09d20db4279837106dd20565e98b010fb6325a0b0cbdb17de2f4c2488487092a125c24988f309ba058464c83ef145e0cbc3868bd7162e2f5c26e8bdb090e124424a8497092623cc441885d17a62c0451b8c910e0204ec364842b1936205453f8b28902b101c6438ca308b61d842ee819b0a060d0c40a83fc962f164429e8441162e04ec0c7870119362b7c56c888b16e606bc1b64815902a102a651cbdb080e321c650c63308b5326e15f8c7282c313742438491092a125c24988f3110621745f78bd30c3e189c64d85910a7a156c291844108920e041bf813b025e094413e85a116e62acc32381b104ce282c2eb8adf0e3e05840a988c09937220c5e98b01146e32446438a7f0bae225430686c902c22f82643c26710662a2c6438ab29933121c2488495092e124c26d84cb17de2f4c1848695145e2f5c1eb852f04f220fa64bca370bb2101c648cbd3157a1b3c5dc81af05ad323e5d6882d1001323651b881899132f4c3a185d70c19321e2ad85410a51241e6fd890682af055c2134c8596a228fc5d38b4716fa2f6a641c3fb07ae0f2a63fc3ef140a0f225b3c6eb16cd31f650286949847220c6114c7b8c6e2ae263bc5eb07b129be14f868292e328dc3768bb914de1afa483c971120d31d620386270bb130de32e8c36856717ac1594c7387de28141e547f390be1fca467c56f0d7a233a591c9571645241e2ce89071445305e4a98c1698e3090c11f4c6f90be21fc3ae474d8e9a2772636cc2d18d72a2c4dd47b18f021e0c2ee84bd10fe1ec23aac74d0eaa099a634c5e70b97172c12a4c6782561c6a632cb8505fd318e0a8815d0e6921761ba885c82cb0a3c1334145828a0592029c03700a52b2e0a88692958b2b145658be8987f30fc12a4c618d56099a50bca27142d317e226844898b72b341334c57926e099a62acb350b41237611488dc98a30a4c5f348cf89be14dc4674c1382be21ba593cfcf1fa62c9a3c9c7930a6d14be297854f0a5130462a08b61088130262a08b5108810e3e609838e944730246ab8a228673355c604833886ab30246ab83548f6f304c3db478b98221e2a3e1cc110f85158e60885628577355c15d477f9aae30243bf466f9aae302433749719aae25c234ecd5718121a7234ccd5718121a624b2cd57181225921a6cd5706990ac66ab82b08b3b30242ce46639812355c33147ab98121eaa005cc09001638c472344df9826137a29bcc130a6d313e6088f40989b30247174c4b981238b2624cc111e85178e1218bd713fe01042f14c45848e090c621cbd709a6176c4ff8040982f22d460b4c2b97ae202c37a8c2b0af930fe2d086ef155130f61f3871c841b239c2038267041a1d4261dcb85146e30ce4418ab280a7014c38b452b8a5630cc2914c39970e2ada61bc3ff078d30d6473886e98630ffc1e34c2f93522ae2616c6e7157a2ee23ddc7b90f7500fe01f8030985701341f7832e985304b438d4c23970a2a32610c03f0061307e01f8b76983704dc29e8440827f04fc38d4c17940a2eb432e8396909b102c291432797ae0f8c42642e7981230446ab82e70f16305419347858f0a0ca20c9cbd3008e2f4c09684bf032530563f38f1298272f6c8168b87205d304679d8c111e762f6c4ad8f3c98232f641bc8f3c8d2339643484c0f8bb601bc1fd8401110d30361ff8564981704b42154c099c46075471249499c96395c4a4418d8a760dd42914163831a058c3924c0787c60f222a4c58706ea1522602c0e90bd62f825e3cbc70a41300e2248c1908892e3e7f28f611fa63dcc5c74be587c62f924cfc04506ae267a600c9bd1fad22de45888b704a92ffe026832e93a30fb44e8484585a20ae20bbc17710892ff63c386728bab2f5c12b80430ba92fee1688bfa809b177c0268bd297f714ec2244bf98cb622dc4e641ef83de087c559489f8b1e227a5fbc29b10c12fd629e821a97e70a6c0ba827b0b1209aa5f8c4190a7a0a820fdc1fb044e2aca5f7c58f15910f361e78c4b07992fb60bc817d08152fae1ff83ca97cb0ffc1e74be384aa259c3ae4be18bba23025efc383078d218e4b9896912ae218c1e74123825e048a4a3c94717b12f762e1823e9787355c5e14b3b9c7e394c59d4bd583da08445594bcf8ac23c7a5e6c83117d12f2e29d84190a9230cc29542a189560a825e4c3df07992f1e62c8526978b1dac3b68254978735fc1584bc195e2327457749a597b20e744d285d8977f28dc5774bbd86da24925ddc2a30fe2098a5dccaaf192a2ac25dbc17b0302102a5d9c17702e2102a5d7c42313ad2ea613981d30581013e01a804f06652e7e019802b06650cee166833b183211224ffc3d713fd2e5e79386111e512e4e1948e691cf9012679388891e5100be024802f01ed2e460e9858b04c12e3e50c8fc4971b1bc455a4b8b838e09a21a1c5ed0686247205acbd304e604dc3288039033201dc05a85db12ea095a491c12d08811f3e2f6805f124501e61cd8079074517465ec862b0ba117de0a585f686531f3c19446738f9e19ca1a0c7cf06811ece3e787b285c71f3c17142e78f9e0b9a193c7cf064d2e2629d8413089117465ec8b550ba11f8e36c84a9093d) (ReplayFast.packedGroup 6 0x3c1c7b98f1b16133d8455fcf2f189e3d3a54ece0d1c1e06f41478754951f291c494cbd304e624a2470c8e117a529f65a88b4694df167471f8e528113022438c4a2f89822f02089c11317cd150e0e3854304921942143c2870a71223e29e8137097e291c220469d8d3a19ca3dbc7d5137a223c3db499184e6074c53749718902120c12b48f384e62e42469c82d11c920665d38a3f10311fe602e87f8906f220c5b9855b106d231e36186e30d7d21d60f08c0a8cef2d543b4464784ea1be22efc6ed0ced166629e89908a8f2d7c5ac8be8892f292c5d38b79134112562a784938a6614a2248c7890f1507b610881ed155d121e5c28a8f1519117623e8ab2889f219454a444d8796159454e41dd86ea2f2a0cbc6ed08bd0376640873481a721ec53e40cb81a6124424980dd0706140c2ab80d30926032c0ee8bdb092203741c185030ab619641ec86550b421bb417f40e39062169206ec4930196034c0ee865d17b619545f78bd30cb212443fd81d30ffe217406e8b010c1e2bd4226858312e2177206ec1d30926125c2488487092a300c29e80d10a52038c06e8bd7190609e40cb8c510d0511365f78bd30196196432a860f16022bd42498497091a1f6c44f8bdb18d619d424586c90bb9077624b8493094906ae0ae869281a7032c2488487092a125c24980d3098e134c0d5865d17ae0bc4641844d0ef63214601846f04f2065c0ee81d304d511365f78bd30356034c06589610926125432e8bd71906195426984c70922121c24b8ba70ff6071c37c827704f22c1c2a882390de6113c6018819161217720cbc547032e2f5a0d5c4970926098c14d40d38926125c243849117de032c1788bd3149611745ed8b79089a0a6c1318ba70cb219543fd83bf181204ec2fa8599080e15744408aa90b4602ac0e6868303e2299a065c0cb092e124c131829a8197032c52580cb035628141f784950926034c4b983c881a7191c0658ba717de2f4c26b8435038e203c0d58487092a0fbc38680d3140a2f5c5178a1b142223cc5ed81c709ae134c5e98495092e124c2ff8c830df20afc13b8279160e0ab42a88a91047202ac3798a9309de101c2ef8b750df920de0d88ab28c8f2fbc5e9880f0c8e06ac502849507de124c304464783562814243849507de1c345f78bd3145e032c2488497092617fc14d8bdb05e20afc41b844d16f2220c22c8b3110ce066c2be45e3814e095a2efcbd309ce234a2e9c12f0e3514b614d825e872f21d416241ab83a62fbc5e98497092606ac144880f04c106ae243849117de2f6c1cb80cb149611345bc81ab0a5a255c24a85d31806177c2a08c09027617d44418647118d177e2498497090e2fbc06585d30922292c2268b7912ae14241ba84410bbe04ec31385f504ce101c5ea85968ba7292c4ab87db16a20dd4636444d867e227c601439783562fbc29680cb17b6255c2488487092a125c24984c709a60e5c4798abf180611bc22685d317ad11365ed852d17de032c0d588f3157e1244243844d0bea04ec2848440889b06ac2968bdb162e2fbc06588f3157e310c0978c190926125c24384911652101c601844d12ae0e5c24a83750d16177c4dd859704fa187c43b83c310ae0b841e5825518be178a2e9cb2f1656174c641827898bf1df4622c6eb0d7d310e5f784870922032c4798abf0a121102594c13b0a12110258bcbdb0a5a131c5f780cb035623cc55f84870922300c227846f089a12545be82390486091c6214abf81962fbc4ab87db16a20dd463548f397a612442438495092e124c44f8c0311e6276c151882d04c523ce226844f08de131c6228238913f2f4c5808a9683572fbc5e980cb17b6255c2488487092a125c2498a4b11e6132c26d81ab16f20e5c4418ab3154a227c55f8c0308fe09e46418bd6918f2f5c5ed840704ce168c147819b0b3e18022f1c4d3098e12442438495183211245eb846f089e0f842f182388a5b2fbc5e98497092614b4144880f04c114b65f780cb17b6255c2488487092a124c1cb8b17118e2f6c5e9895716022a5c3ed8b5118d614b42ab48c78a7a317c4634b17895e292c5bc88830dce2acc1e48b1717b6220c5bc89570fb6285c23e4b178a7a1104224813b0c8e17d4133840717ae168c0cd859e957f2e9c6468b51116622e455f4397974a22d41cb40cb97de2f4c065880f092e0a245c84ad9857e31ca53ecacd155524c643c8937123d20560728a7c8bbf2f4c38e84091386271c2eb8c890d3e2bec58286a718c62fa4151883104bd0dc65e9873f0d9a1c7a1b7c15f10d9032e0e980ca84a72f6c4e4893082c31de463d40cb8196124c24883830a5614f2065c0cb0926124427840cb97de2f6c249849110ba121c0658bef17a62f6c249849110ba121c24a83ef145e0cbc0b08bd307de28bc5ed8b01152e1f6c51b89450e021d043a286c904a62f6c4418c87080e286c5088ca30c6628b41b742538bba094c1b841618b2214f42ad84410892180409d818f051e17d4245873f04ce2b6420385de8197032c30f8627162e164429e855b0a461104224813b025e17d4205827d0b420cfc20385df04cd032e5f7816117b6124c248885d090e125424b88150b2214f4071855b0a461104224813b025e04d42fa840b17ae032c56c833f080e1d445ea8267051e18042cf819b1106168a58bcbd316022a5c3ed8a3704ce)))) (q (q (ReplayFast.packedGroup 6 0x111a038c10100e11b8e1228d4c8d831b8c3604d4f87fe0f1a0bdc17b04a1353609a85b4935b28fc4d646cb9a1e29b221ecb610d9610f4315880b0de60fac11e4d4b82020e121a0ce69068135265288ae88da304643688d2e96871ffc5744a6196862cf457446b39e661f0a299cbfd0d6614ca041c08314c1351e1ff86809a8b0f8c1e44d43822e16e26a0c2a310c1346e1e08d1a9a7f101c3a98424906b28a45c188350b492e2623a8b88919f237c467438784e6074413042db870e0b6a649c6fd1926168a69ec54116aa14aa69dc0ab01fd32d665a8d8e851b3dcc1464b8b85322e2a69cc8251e3d156e001840689eb2de42ad84f49997189c6654d379b1e16bc6c64d359a6a09524a0c5e91282230269ac5eb105a0b0a699c6610cbe26e441d8d3190be2652193cbd706020c9a697c7630f761e42696c2730ded344e2a08b510a4508063788200872b2de4619434b86960e52626c6f11a2530866108c4c9a571b9c5554d2990f62cca54eceff17ae317c6278f271e522a743c44d279926094a62ec85d18ba13d2692cc5d0a45290617b8a348fe729043f94d2384f605a465b4d2185620d6a68fcf33181934761ba8d1b87b60f2268cc37f070232c268bc0a90e3113d61ba84f49a2b20cc4784a4385b21a0a249c54d09251b8652187770d8a1b8435f4cc582de33124c8c1691321344e5c288831665326e71a8e3d0d36326a688cf671eed14de7f2853699e3104c29e89d68a6738d43378bfd0b350fde09d844483c7078c1fb43658a9a14cc2b3435f960e0d941af4c6f8042029c2e243f7854a0fda634c11d022e26ea0b0c65502c119b63368e0c825705bc09547559c1a1d547074c4d87fe3126205868096d319640728c6887cb28141f24a9f802e004c54f49cf802a00345b448c7949e1dac4634149882e073c0a447b38022003c4e743918f660e42171c2e307210cf63d9833c89bf0b8c19e438789be0e1a1a5c4df06951f0e62487c2989731247aa4c0d98923d4a192c32518990b3e1678c4c86833a0c1a04c059c32312a106c20d17b104ae0e4812a97e728ec63747f392aa1fca40ac0e91029267e4cf8bd696e7197460649d193a22f5a5b3c1df17e52b260728c0494db155c5b949e18b1e2b2243ac0e513c120860838a6c8613071c1844765904233c2261c42110e90a1e2618286882b1d945b3418f8276063a164c415059128f63bb8a3d0dde16fa687c0ef01d216823c3c1bf08f900fe0b9803e8ce71e1c3394d0d8bd620b41614bc986ea2f22685c1df197934264148b4e9a0f02a41284d05811a171a243cb85090d340e1ba83df1109340613989e30df12b165628fe0821f016c08780f88f171e243c58f5099ff14f42914cfd9e9e0e3a67dc8c1111617b415f80f48b9715740a885ca99f333ac60fc303183d33de04885e090d71bbc63240df944a037a052c63710d5022605280889403286c5004cf5880e1d825b6cbb915662e1c31d438fa0360e3a0b5c16916d9059e0b5816704a11a6634c8672847f08ec11f86f316e52f9617b83e317ca314c5f54c1f82d6307a605cc0b1fbd33ce212845a99e3286c37f4cef8da20faa676cbad116a2ba23d8cba70f622c8a675c38119d5133641687631001038e5bf80e287cb0f942668c7299d7102c5238874997739a43c24cb386ea32ea59dccb316752e7e5cf804f01f933a60ad857c871f3d9c1c7435f86be170a1c7cf77075a0ea41c78a191ee63d6c7b04cbf880e20cc65f826690db12f45914837982621b40ad83fc88bb20dc22e4ce7800a170a672c37505dd338e5088be899c3077c14d868299bf01a410a481b90362f4266eca250b4d336e29e8cd9948e148a5c5c2731715335e513888a99ab04c429f80c099a7195c32d825491a318d44e0448791a2121a668c1c717ed26365c287bb080e263254ccfe10ad22a641294ccf8a760dec1c64bf5837e2aaa464c53d1191088613981df0b162fd44308261044205bc0b9840b195d3336523852a999727243a84cc98b3a1a6a663c2f70c1133160b9840a99870a6c0ef88608f0f1dfc2cd878687a30dd41e84cc18b163302467cfe50ce31e3433888ce9983077c5fb4a8d970a22045268a8c997f21ec432875a91ab23546254c4f9e62313a65ec9e30ded064e5e9827b02de064a659ccb31cd132ee1ed83ce997324cc47546bd9b1e043c6c645378ade19c426f86bd070e14dc16d4cb7853e09aa65acd8d022704440894ab995720952659c6b31c952d065a086728ca73f7c7f08569090612043294cb193c6098243ccabb10f22aca43ac16710e932be0ef858b178d32ae5d68ca9916a321a653c3a71fad3296026869484df09bc1354c57948e063254ec93706c619cc54e8b4197221e1a222c44518b210fa49dc8bb1275261e7938f291682315a0abc1570d2923de56788f68fcf313c3f3898699470a4c0e8826a9937166c7344c998a82159a64bc29704ad23865e984bf11c115e67408340850f15e41f0828697eb04dc5fa4c8d9c2e312a643caed19562ba2642c61f0bb131ee1a8897a98db0744633412b82562572336c66d1c1d317e7978c4e865339a4194435f86be2c1a628c35b0b39310e0eb81d904a130667a78f6085e70d4417943299e3639f41948f06981725c47f04bef8b3a38fa5e5c1c70ca12e462ce877096eb1af429b4b298f1201243c54b179432) (q (ReplayFast.packedGroup 6 0x24924d6cba713591eee13387bb1b9318d43da441d8aae10726e3c3db18f602da6cccd9917a535ce3968bb898b3058461f4785916a35ca25ac77f0b361e12218cc59086212d410d4dc58bba359258ac13516292a3e45a8d64939f2f4c25f8c59139e2a3a6e1cd2b0dce2ccc2244dc185c22ba2484c4a9121136fe44984f8901b13042548af08eaf2f5c1f6804710190fbe38683ef17ae0ccc026868f0ead36f62d08904819712a4065849e8c33150430c4dbb970e2df4294495d92ae256c67f41978ed6293c0cb413f825204fa0dbc12f12b906ce0d981b70f2136e64b98d969b6f04bc00b8c430a7a01da6dac589175136ce5c38b79178d36c62098887088d36be6448bd10c15216e4ab885b17b134ae5678d2a9b5b0a8c14f88ac9b572e1c29481de938318d44e489c09b532e144418aaa991f20244fe8c8e97832eb45764947928e22fc57649478b422f023d4c4a91b4d16062aa858103be14a21a3c1d30f51026604d8099128e0d1a3acca4b15e11b562ee8aee8943128436a833484ff09fc3ac4da789822bba6d2c25510fa2f8a649cc9317b51c165e9889b0e0930a65ed840710ee254c50c41e583ca30a218ac31500a5368e1808c709b430c046034d9f8816285a6cec42f08151b6612886d9185135d606382a09ae72eb457445258a76104c29240d78e4a0e7404d80d68ad725442b54d6d89822bb42544d6594962ba26b1c2f7086d253e01a8706876b0ed44a74d2785460a7c161407d97b618d44e48b7d12ae349c03e4a7d96fa29f23f9c8b30fe53496692852694fb255c51f8a7c9aa32b8c5624d338bda23aa450c273114103365c38590818b0314066843e93032f5c18089809a5b0ff468cc04d17ad0ade14282b69447015412849079786241a1aac35514462f4a613cb65188235b25c3cb8717b52f361768d091799194629e81d30ca1069e0d3883297ff2f5c17c8bfe89c717b414d80f4826302ac2718bda816f04c405b4325864a383416782d31bd2379c6138e0e976316345d8443d8ed610f24c6c98d17b530ae6158bd085eb03a417a4d0585ee358a0aec15d17a5332e4a98d329947071c696423f87aa08fa4b2c26d194523660e688d8819303245eb466392ca198a634c0e91ac905ee0bd8d748da304843684b6998a6346254fc0eb16d10e8651383a0904707646b940a592b20292303cccb17b1156608f8c68892f255c24b4521801e2a7a20ec5590a41100e1518606824710740914249904609220e5c1cb1a0905864ac816085d30fa420142bd857a3db20decd5111a906662c383011a39007600e8019037902f6011801f037900e62238039033100a605e802905d1356609b8d9c92432f5c0228d588c2f185c4904d9d897e17226cdc4a9008136664078a969ab30d5c19a4b118d9e0b5a483c90718a1268e6ac8bd092f70a644d143dd87ba1cca36fc289101e0992362c6df0d8a22a21e6c83100110e8615f83cc857b3dbc50482bc8597047c08d8b10816f09cc4cf80c0807300e405b40c997b20b2c4bd80c9074120465ec82d1102125e65e9881d12f1365e2c7830d186136565ec83df011e0e6a6c9c29b03b6097a10dc1cd160e086a6c2ca4b1b0936465ed8b850c6a2ada6c5cb0117a6011c5eb45c18cba17026c4c93504a1361e5e9880f0fb536165d288b515d104c60e38273026121360e3853d148e162c426842b838e05e4097842a98a337ec5e98de70dba31426c1c1bf036a0b5a2b8ca4f0ae1360651b8bc08fd3144412a43f58f020fd2233c257059a119a335c7e90cd535f65e880430206036250ccbdb144e0e2a271ca2709c5263e4db80fe91f73dd450c40f7931e2f6a015c035005603da1b0c64f080d0d7e122824706be0d841b482568c3717b448e446b8cc2197c21c825508d6186a185c30b11f532965eb839b065e026c6524d7b80f218024c4c969131135e6414883108490a0e141821a85eb1bb4454406384a20bd44a88062919738f44a48e591195326e37986f104692cee51388b5110624720a2c5db04ae170c0a2406b80d60f1a331cbc30f2e380c6468e3f0cc62cec64d4d778a7a104c291406587fe019234cce4b0d312b165628fde9aeb09441898b76924318cc1a343e987d224826b9c00d06f6024438c41bd837a1b745e94607815603d20a5c2510c0e052c11e498197ae0f6c4c0403b97a60a1401d4c3997b6220c61c492d84ea071c4964d71916226e264dcbc30f2e380c646835b0b3a326c71a866f0b361e126b7c94b0c8d02be18680ae8a4b155c2924d6d826a11cc2214d679126177457a488d87de0f2226ec587111902be0bf841909ba162424f84a917ad0276057809d08892c4e58984409acb10e44824a43853e290a6a7c40b1a9d28062b187c484932c3c500423b839a153c124823a9ac70f8c2058a3485530aa419548fb91f60942698c8090da61c0a468cb85080e234465f4d2f8c5234ba51dca3b1a61358644f8c6a9abf2f6c5c2825280db170c03682568457088c115821a824707240914d5d81561d1a638c17f0b1e127a14ac29518e12c2650c8b091ee506062d0899482f706040bd4d5b8d7e16fc09d84468927108c249415d8bae15f40ae89449ab3210c2de86270bf1355e2eb85ab0c19354e5d68d52911b0c344464d55975a29944fd406d812601b26a9c8b5143d354623b86dd1919353609a85b50172) (ReplayFast.packedGroup 6 0x146c142805f1a9e0adc5ec812f17b60a2c12a888108722f5c36d882118110ade01c8bd11bbe2f6c1ff85450caa196421c8b75174e1fec5a3428580722f446ef8c3707022c0c680803917b62f446ef8b7317b231e432a8659087219741ff8545079e2f4c5d3828516ea0adc3fd8b46856f0ffc07e83e917b60adc6498bd1080e262c35585d70d250ade055885085430ef418f8b12850b2dd45ed828500722f4432a865908720a8437388f0854306d45d3843915d20fd42ee428580722f4432e86550cb210e463c8bdb16ea36e41868419186e14245818381050a1b9c55e8ac702ee2f4c5808a96850b0a1456781b507ea095415084ab026e111a150cacf1b0612cc22482d511662652142c4390dce23c20c3c945029e1cd20bbc4ab02ee127a0b6c2ed080d04e60e686e28073142c01c84a917ad02360b685a280732f5c150828517b6142c2c388830b82061c01c8419011a2dd41f18301056e0f7437d88af02da292c5d3853d15ea2c146bd8afb061602bc48e81390ff20954710840d10421662185c9c51af2146215bc2bf13de00ea150cbdb0a16161c44185c1030e2dd46b88bd700760afc37d816d0bb90a1628585870b8e206401c418792e625a442d8957030e12645ec813907be0e8448e403b87c60c041e540398a162f6c150850b17a612ac20c8587011a2f6c15b8285057e2f245ec803b174e145429e8497007235d460d42a192d2255c5ec819917ad0a162e08bdb11062dd437d816d0bba2f6c4418b750df605b42858bd3056e17040468a4b174e145429e8285174e2f4c25584190b0e340c5ec89a118360a8406383ff09ba00e2142c91d027209544108326807705c45d9831280732f4c14281370956106401d80391b6e102c18942b78a16170420c8bdb011a2dd45d5865f0cc2289c4dc8d7108d610e4000830b03aa1dbc15b853d026e26745ec430b877e12ac16a8bdb1106150454189231c4e0c2c344c6e7033f372c0cf45c196ea2f6c52a8781174e1a64285811501de106417a86ed02760c3c478847514ee111c2548bd68a332c7c17682668a2b142c2c385c714722f6c5ba8af50a322f5c2858b0117a6170428a8bd88b8f2f6c0a08b810f622f622e0cb0117a6362c2858adf0966161c5ed87b1199609f42e38171100514562e081988a17292c2858785174e2ba43058305079e0afc28a8141116612f43ac84c117b6220c5ba853d0eae292c5d3875909822ba41828bdb110638b43438b050d1235ec5a383dd115e2d244e18d79179a2c7c433475797a61d5c5ec886d156e05b409b8e231b89146637683f514d223c2285cbdb11062e9c525808d16ea204c6c2868715d213e45eb8305028222cc30584c10a7a0f3c25e8515057e1a245a386fb02da37141458d7b092e38cc1458bd70a32142c6a68e37058e0b3412883f100ba38c271bc6011812212c09d8c689c6718fc206851f00ba00f46a680c307e238c2409c81317ad38c614f898e9af72f5c5ec82d106ea35ea344cbd712e6255c3448d7a931f03e415f898e9c5f10842cc46998a8214ec6ee8bd88a6714cc34c4e238dda15c455a84131c450f3e1e785170795145628a851b079102fe16380be8b8f0c04206408d802a0034621808d0702171a716cafb15e138ae459892e9c5302e42da4e27956a2aa4712c4750891388e23a84469c4326e4235800105aa16641284e1f89b60caa36cc1770db12dd65bc8bda8cd719ac5ba4e1d833a20ca35bc021003209d42e18093038e1ada70dc29b00e138666bf8bf70562379c0de4e1783a6159a6e5cdcb12391f9e3f38c5e944322d44b68375144227ea70ac3f10ad935be52b8af085df004c00683c105dd313e2c48d6e8f13317c6278c150f1128d61f18a3490232f641f68810806f00dc12842df85be252a447c015111d07660ec8c43111f0b1c44749b7946e19022d4c9b70e3102465ec80910b51319e1808587093d17de2178c6683b7076c2fb825099032c7c6408a929c270a24404826487a70ffc1ba83d29c230d2c2c982da9c1f363c6c68a0702120122232c6eb08c9383618686089a2f076c68b4e0b97a62c0416b4e098706255c2914e07884610722f7c5570bdd38160e589329c0305a44764dff94a233fa5f5c3e305ee2faa17dc16905f537f651f8af091df163c4774b1b82022c6a6fccdfb0dba37b26fbc8cb0af131f65e8865d18f932c60df81b10e6d134e1398cb0894f02ac253426f852609ba263c4c709a62f9a060c01900420302483c9070ee137d648a8d6497c722045f143399afe2f4447f83389be72f4c2e78944966f220c59b49af97b6220c4d74df18a46294420c8ae88f7f14f420985288f7b1ef43df8c151e3d31265e1835a982330443a844dd97661372608c2d51821307e60f8c4886270c4c1e349e792a6279a64bca070d7a325c3344def975a2ba26f6ce03191937ae1ba82188d8b03a407781150f021b126f2cbad14ca16845744de394a2108c55945978b12353a250c82d1001035e2cb8a9b01ad036606c80c3094137862098a729bbf0bdc5eb4ddd96f2255c5a34c7d98fa2f426cdcd9b17ad0cee19d85c2921322d4576487385f2242242cc87310b22f8a6edce571cd91c2637287089bb3077c20e4dd78dce1d2c39e4dd59c6a166c34e469f8c561a7a6e9cb0115e1374658084f89b9f0c1417c8c869b9b1b745e94dcb82aa))) (q (q (ReplayFast.packedGroup 6 0x15124c5c17504e609aa1a9cbd706a60cca4c2cbd706a20b34199497f97a2099c44d85d711ce1aac30141fb83f62f543a84057830a015a4b9c5890832127a4b5c8bf1b7a2992422c13b0da614ec422433b848e176c19d49238822300a46cc5dd15d123565558d2b18b5225e528841310d511de23b8c8d180a2b4c62444b9857e12e462983ca911f0a7c12f483f92a209d441f41338266119a3c5c78b1ec1216e49983030816072a0d3cb871026069c39d48599c3a204a412c9330606102c0e54823944e067a40ccbd905a214ec6ca4813970e155c55948118b2a2e9c5e38bdb170e155c61945ef957a20cc20386290bdd113e1338833089d201e0218334900b33245c9859a8e4b05a45c545ef97b22d8439241e183c217ba332c55d101e1992401cd3117a51fe636289488f872a4c20347bd98922e423dccbdb12d626ba3d8c37f129612923d7c0ab0c6e0a6c0ef82348887111c62084428f57392c2cd8e5306811e5e45a891c85630ac46468c0515a634823bec37d1c0630146fc8de91a41064e3d581928ef300ec0cc82bf156e2f620dec69b0d8a1eb44a481bc85770df415d47779e6a30323b8cf3518951dbe79a87c28ed33ccc6254757904a1ef2371c8251e4115862b087bc864b0c9472046db864a390a005c32500150b3e1678e408d8b0b3c721469b859e002a1aac3550d351a661aa87708d230d5471f4477978611da331cbc30f2d0ac61588476896b216412a40e58cc612d204cc0e5013119be3b18c8e86371ee44c642a186360a820edc9e303b518560068d1687a7162c1e945ff8ef21ddc69a45f7860634ca2e6c8b71b490bd608a82f482bb05745e84585975616122e0c829100a2002193c32717b507ae52a81ea8967293425941c985ee28d20b8c1710bed030600f80c0836f07240db459d98f62f5a2ccca3f1ba1079621081e482430484614453396f236aa28fc96910b5145e2548da689e3104c46c44c58efa31a2250c0e9153d0d6e4ac8614860f0c1c0c2805280230044447433994921b12171c00f1b6d089e4aa8a3a83271eb40c941bd8af20b8a0c9cdf705c5029618085fe811b02346f482d3059e06f404680a517a605d42c58646814b023405284df067a162c73a8193174e2a3c1f18bd304f637a416982cf008e2f0c46a822702d637ec1ad859d0c8e2c6c336817302de0ce444b83bf12650ce603e8bd88327023405284df0b1639d419c88b5175a074c5e98aed094213144948193081512866ff8ae886732f4c323817302de12820dec533067a25246f482d3059e390c5e188d4814b02346f482d3059e147c46a8d7f0561023604682cf17861e5a046c00b037a0ce434c833d011a0c2405243398a660cf42e383391c8506f672087ad067a232c2c581d31afe0ac43cb81bd1bf2348c6f3403d807a05f4232c30316ed0df615887968673071c2c58bc30b99089e7218516814b170472186911c7e27845e18c50811b1a6426f8e75067a38d40468e3506fa19bc2328e430d220ce471f408d89e2071c04687ff17b602946118cf0811b20242668599038e33c45ed853d14a220b458f88d30ec62a343788883170a34346d487bb187e162c28a8e09044e02322ccccf118462f6a278c1c704ea162c670859902fa102c0e58cda814b16343b18a5110ba2f6405284f1151a343c69a45179c7e1a421bec2751c6a0df45d38b5508d61da21bec81117b2145c581837d12a220fa360cba7147e1a1a34cc51f038e162c5e185cc8cdf37e45e187968b9b1e5c0de8df9100e379a250c40d08163812232cba710121d8c25089610caa119433f45c18b8227846f345c79c96166c6ed45c1978606f22ccc179107d1516166868e8a67392c005859b0f5d147e0058e430f5914565ec83751021142e5ed888307b900be5258a7a805700ac017819088d7255c5ed44398cde14ca1f4c0ab170e324a1dfc37719ed0c9e4e4819b19250c4e23a88f0850b004c41141eb8dda0c3a01cc03917a2195432c8439174e2f5c0f5830506022ba20f5cb7500722f4432e86550cb2162c19381eb17b62f5c1f48bd317b2255c5d3888308720c4c5ba803917a2195432c8c79050a0c9c0f58bdb17ae0fa45e98bd912ae2e9c4418439057e0f741df803917a22dd432a865918f20a142c5832703d62f6c5eb83e917a60afc23583af0a3e144c28d888317b2255c45783c3174e10e44cc853d0ef61fb425e85191042212c30043bf9bba25fc1df431398e60f1c28d83130f021fb459784bd1b8a17742ac8821072e137428c431387022c0c28d8bd1174e10e44cc8bdb12ae14f44418313022a20846e2894b01950c4e189825489bb2edc06544b391662652235cbdb17b2255c29e8ba7110610e45e88c7f077e07543c085dd033e11ac2e68dc488d729b42ab81b107290efe5ed8bd912ae220c1ee84391bba262c4c283bf0d8209542ee899487d32e9c21c899917b62f644ab853d110604dc1f482b91042095425e831287d32e9c5ed8137133214f44418e231b890efe5ed8883115e2f64540820d123e0e860a78aca83d700e45e8865d0caa19642c58ba708720dd45c08ae903d62f5a193c03917a2197432c858b174e2f6c3d885c717ae2f640cc8c86863f176c4b8839486270bd409d8e22850b162c142430b9af20f7215bc2f719650a1601c8bd10cba0ffc32a865917b6377c5b98545186e) (ReplayFast.packedGroup 6 0x220c5e38db308b904066e583050c7e31fc1d0404d97ae01345ed86590b420db45ec81e90ffe06c41c0837f19f2254408081151506236416a8419147504065e987fb0cb21684080855c83632f5c1b68bd9009a19642d081b1122e02bc5a141b183be2f6c44181e90d0236cc0d881df17b6220c6d9857083630afc0d385dd07b2067a026c04d17b5069e4418ab303620bfa0b3c883156e24940a88ab305fe087c0d88267033e066c1ec812507f9051e20c80ca809b07a45eb829906da2f6424b880b03be18ac2f6804d0fe6051c67c843c828f130c0a88b61146e220c24b81df1b662f1c3408ab3057e20cc53b8ab7034e066c2cf87910c5e14f40ea404d83d22f5c1b68bd9092e077c2f6804d09860e041bf883e809b2f5c0ff838106fe25440268933028e04bc290404d83fe0dfc1c0895107062f5c1b68bd90e5e202c2f688eb02ce106406582d5096617ac026416783fe0dfc1c0895106da2f6424b8bd70bda059c15f83e51036346438b884c82cf059c2f585a082cf059c441880b17ae0db45ec862b03fe2f4c25a892507060a6424b81df0bda0e6c577864b15d213045828ba308960ebc56988830bda1cb408082ff155e29b412a8b6f161a265416a80410e1a0cbc4b8884f102e111221ec37f07021cbc4058721009a2f1421e44c387c62f1c6038a63104a30e40bc80ab0b7a033c2ba404d8b422f4c5e28255009a20e222fc533033d013656e8bd30516117c0bd804d035112d609e85dd0b421dac08041ff90160db45ec862b03d22f5c441849703be36cc34082bf156e02ac25a8303109a1c640f48bd70d020afc441836d17b2077c6d98ab701560a645ec849703fe294467f41ff83fe08fa25ac88d024a168439682fe82cf2f5c1b68bd903d20ffc5f280af10160bdc48d89170c5630c45ef83e507020dfc213881b02ce04945e980650abe16843258ae901561ab45d18b9b19e5112e1f280f901ea109c2d780ab0895059e261816718410db62c5836c87371ff457441d583aa1ff46f8436d97ae07a4672830305fa0dd444e41e98bd62eb4405872f0cba20043b5876d116e2f145ed8a2712ce0db44fd8a0d0736241441d84b50b9a1cb439385e9185a038c0f4853104cd0e6e5ec83750b1633b4307839a8b7b0a6413545318b7a1d7c2984b2f949a2f123e9cbef0f551d7e3e9875e86db289c45b89e6849f093c1b64b2186ea14ec5394a7f802e00544998d1a920314ec66642f586020bd215bc3ff056d227667b8a4708560942446cd4511191dfe3bf8cba887b2f6c4418a3716c218ac4058bd314fe2c0436989b705ae1e4448089130366069c65f843d06b61b52154c55308020aa203cc2d10a7601e21cdcbd917ae0f6c5d6853b19da0e3444e8bd714a2293c6bd85dd1ad9023e5ec83ed011e0e6a54fcf07153d1dde77f8bcf0eee21fc783488d911a1a520ecc1d919fd23ae4758cea95c7101c133876107ce23d2569c38104fa2132206c85b08192b2e1458062920b10645eb84a912092a0e4aa84b2920b0c0418c485997de24123cfcbef19911e763ce879f0df5069e42c81a682a305445414ac7808e34b2562cba708d619da54fc6e30eed1a7e57d8aec887b073421e414f82a2053c34f4a83829e0ff21d1cbd905a214ec1d1439b97b20b4429d839a94ab02ac45342f5860a2ba2080c6c705e902b60ef80ac81ff029c08080fe9443006463749df93be2882529ca5109362ba2524c4bf17ad19962ed892281d703a40758664948311ac5a349b586ea0f6c52044a7936a129a4f7ce4b0b362d020eec58703b925be57185690d522b12482ce5310ff166c5c9482386b6226a2a6c5530a9a2f9a34fc80b0d3d11365ef844c8ebb14ec29546899886317231ec90504a916965bf85a48a3b162c44744d191be19c21eeca170b510ed66248b9117fa3c4c2488e0f05cd0c665eb8bd90a760f6c6bd41c59e1219ea000cbd700022de45ed40018536077c26885570a3a07140e08a5310fe00040988c9b156a0f743ae84d10aae0a6c0ef851d038a000409881c119360ed443f8a53156a0844083831887bb2f6434443b5944e2f6a000c75d03be13442ab851d038a070416a842314a621fc2c38001020e06641808bdb17b2215c18c82bf142e27bc1c08bd11296032a18ccbdb123a24946e5819f08b20f7445785ed052e1b9c18c89c3161a184455a863d04660ed23aec51d09a2294c5bd875d17ad1de64118bda8ebb1bc443f8ab5038a070416a84230a7a1d745f98abd17b2066450c89af17b6269c0cf475d8f523892344c2d50f5229d45c4451d97b625bc25944d181d604543ae887f14a614745248bd1038a07045eb84d10536161c5ed868916f20c3c6d087790de62c823aec75d09322f6a3aec87f14a622cc3ae4a49838a070416a887f14a600045eb858717b61a245bc830f14761b9c180894b033e0e0450b4a3b83320c040658bd8946b12ac60d468997b62de41878a270d1113465bd84d093df00ec5eb451d8a1e1474529858700022f6c18789ef14a238ac20c49ef8536129464d80a9129519b634c8b91140e19b2134c269184a09922f1c5e317b927465cb8bd68edf1acc4c6876e877b2f5c12b83bd100d26e623b8df91bd1201e1f18806907b0b4418189d08b93094441e812f0b91267636e8d2117211df66fd877c8eef347c3bb898d982a3c6a2a2cbd706a2)) (q (ReplayFast.packedGroup 6 0x20962f58310903f1e043c18c8b0ff619fc40a82e089a31e6c19b8a1d073e1f7c7e28b2709a120265bc888312d2289c45a8a4b034e067a160c27305811f661d387ef0ebe233a0c6c58b17b22f5c3ec8b8103a620240c68bda9033273c6ac481797b22e042a58809175a0dd46f8418d83a62f642a58deb06ea063462e8b871be229444f981a711061de2404cbd905a233941ed8375060602443c8480786023392244c82d086a19544b0867f09f2311437584888fb3162c4828bd90fb22e9c5c08d6490070dd427847d9920a2f5c6c281c717b20b441ed80910a96292c67283051266145c0978441011614b23e4ca1d11f62824594879a81232f641bb8090836b2f4c373873f155606d438f45a78d5e169a3dcc58b09711ede33189b88f6b1b6c4a447ad907a2f5a32bc65713cd196e32d89e68ee3254c3d6453598023fc43b8427f8a6a09fa29bcc011fd21e343e38a1d066e3f141d38fd30a6d1bfe5cc86fe87333f040f488a50ca60eb400e801b02662e4462f83988f5b2e1431447a39602360215dcc5f1fd23d3c5c782ba8f2b3fc43c64793916a2ba23c8c53b19b113fe4b4896d0a490aee33e8695057506ee0dd84fe8f17056c38246ff9406207c37f472f899631c2314c883144e27021f6cfcf18010e665fe878b14390dae5ed89530ef10d1e1b58530833b1dbc1b5403d807a0d1a099cfc10e5d02563d087a30df5020e25f8132807b2f5c041803d17b62eb445a84970b1618a2041c083007a2f6c0ce896917b214ec5eb82d107da289c6c284190952112458983011b36265c04a839911d2142a3c7c533131d0f1626b82da8577135c1a542b19ec20c6c55f408f856224ac15d408397b2020c0e98548810700f45d68bd906ea0f7c0ce853b17ae0b4403c808f01062f5c45a8d6d1a92265a041c305078a0bd44998aed01060e32397cfc50e5d07a63e288a5066e07a23b8c6a31fd20d2c3c684d68e5f3f0439788df0f1a135c1a5856f0edb1f7c3ae84e51f9d1dae7e2872e8ed33bfc2b043939ee60e4a1d3c3a70fb11d7e1d38fd88ebb26f43ec472f937a3f6238bcf671ef11b467b287c88d573d947bc469b8d361eb2005c00b0f591a8e80d878e8d2b406c3ca44d7a0361e4a038c07109ad1a1e5f182548c7b168431e45ef8bde2f62007c00f18d919760068cb881df19744ef409981de0262325c76d0c9515fe458868680f301e45ec42a98afe0aa2348c80717ad105e1c0881886ab104443943118cb226fa075c0eb17a1015e188805683af14541aa417183ae05c20dbc417036d07960b781e48243046c09044c581de1312250c8b90941186e2ca8aac8a2b11dc34844d79a9603fc15f861a810b0ddc042444f89ae16f201ec58b17ae113c210803d0819113e2278bdb092e073467f838106fe1452344c3fb0aed16965168ba310621692314c53d053e00f40e989631be205e420544b5860612d228ac29f12a2258a25cc1d31aed113e28a8bd6833b26440ce42bb857632321f5c5630f8d0c262128746833b2f4c1848b0110121b4c44a8ac117b6137451b8bd70b2a26dc1f18305024e22cc5e28b8117b22d8434481cd0d2a231c35f844f0de618a43c883eb033a08e425c8c388d2b2d845e989b711662b040938bc5060a2f5c1f18a371602200c40486d3112a1b541ec86210366101c22784b919411a265b08a3717a62c0440486d3112a28cc34486210da2113a25cca2709711a2608f8d2e8d0f289c43e892683c705340f14009905e0022325c65510e9183e6bf836d0769179e6a886a312dd17361ba875c88bb317c22e87e68b7b12a46d1455f98be383c33945318ed226343b845219b1e1aac6c644dd946e1a1a261c53d087a119a22ecd7f08b912d653f86888203162c080445d9c1e1a72225cf091e361f9a222c53d184d10f629e8b6486db39841258e5e8047008c01089d08637045c08c89868037006400d89d0858b3bfc54f41ff974e37f20f4c3ad20361eda073c0e7079506c620381d4835f2e1431b87b882cf104c5db84d70952319a0aac40b09e1053e4198b8c8203104c59040e9835e2fd2026c36d17b20134074816117b503a6405804d0eda1cbc32a81df0532162c140836d17b22f5c2f68bdb12b221d424b835b0156229c03282bf110620040808a5115c22b5467d8dcb15c605ac27e8d190856213449980e88203202c1b68bd90c5601343b6865517b6256443a85ed0156229c15f80650532125c0ef858b050204041bf89510dee077c05581f7047d04065ed8883020206c2074c17d16ed01362c5804c819f392c42c404d83d20db40268bd90c562f5c4058bdb170a220c0678a4d1166255454181a7058a357c16a826701d211140cf82bf0d0207fc5a140e982aa2f6c5c2862b101605440a7829f17ca25f44d88cfa819f07a41b6804d17b22f6c4418b850ec618ac5eb872f101617b421e8c3f01d209f409e8659024a179c400829f08960e041bf838312a20c6c4c78a4314aa033c15f816711322b5467c84fc88972f6c4418b85158a18ac4058681111a0afc17e8ab705b22f6c3d28c6514a233fa222c2f717ca0ffc63983a086372f6c5c285a30636101c37487b4887b10f432c855d14660a2c1ff8c1f17a510f6315880b1a8e0e041bf843d024a34645658254887b0bdc5f283ff18e61a520ffc301083213720eacbdb08b61d8431d41b197b6) (ReplayFast.packedGroup 6 0x2f6c187839516f2220c6ee86e708fa2d245128dbe854f12a4208833b07a903c65eb8bd1009227845e982a7073e2f440c6804917b627845e982a701e21fec40a8001097903c6180858f182e320c17884a913c22f4c14d81c7174e214c29e865901e10e7e5d38a5715ca25844e6883e854f292c5e8818d00922f6c60b89e117a61fd440a83010b1e320c17884a90536071c29e80f181e20c040c2818302aa025a078c26b04da09dc1cf82a70822058c443849f0196309c22384c7058e07c42a88a91142602a40788466873f07ac187839511062de437986e708fa00042038a1704aa324c28987ae81e30c1c1284097861e0e544418b790dce367c23e4049809203c42ca8cd08093025c5e881c701e216540248bd30e86175c14d86df1289025e078859519a2025c5e8818d00922f4c1cf8a3f0c820c140e380f10b2a0a6c17886df113e2d445e88bdb080e31ac63982bf0a150e7e6da839e87671bc4549439f831a2f440248bd3012e03c42c981c705361b7c3ed8bdb17ae0c041788b51073e31cc15f889f080e142a1cfc89f18d50b0651f85dd16022bd2078c0f10b163342078c04917a603c451f80f2836f163c0c2826282c7060c0db40f181e2163c0e385f10a5a06140aa40f1809228e407889e10eb229ac1ca8bda81e301245e8818d038e025c5e98a3916022bd445c88b30b162d4414d86df0fb6227c5ed81eb072a101c6ee825514ea058a024c58b00910256209812b02a9012666882c11496025c7a48d691bf638d473a8f1317a63bfc3db8e3d0dba379c62488051e0e3c6c5eb8d7f01e23d3c1d983c109ca198c16788cb0af20b147bf8ff11f82064c3b48563031a2f440e3829b0dbe01245bd86f10a7a11ac2098c2717b63d6c03e86b1110623c43688f61012a344423a8337143a0a3479484430eba3f1409d875f11be19c47f287ef073e1e6c2488439140e1af412b8467000a130450540498b3637ec71a8f130f6e38f462488051e0e3c6c6bf80f11e9e139433182cf119615e41628fc103261da42b18e4b076a1f9438b83ad17b63d6c35880490da21e6c1ee448f89ca1f9438b83ad17b63d6c35886d10f3628741eec39f1f8a0cdc3ec43c18582292c5e98e751bce3bfc5eb83b31fe2025c7a48d69031a37ec71a87b71c7a1b7462488050cc60b3c465857903261da42b183c118462f6a1e0c59b1c6a3c4c7838f1b1afe03c47a78fcf058a3dfc7e08e4b076a1f9438b83ad18020dca1d9c2c1174a2a3a160c2c1076606345ed8b79110622d452581a706d50ece6da818d05822f5c2c783b3031a0b045e983a517a10ece0e3829b04ca09dc14d82a7038e0c04254841112be2f6c59d813116f2220c2f684e31522263c1d9833b06be253a1d2cc81116a2e945fc895f17b6048403e8b7d106a0e2413382e111ca2bd44158b0515f6109450c8c9310fa1e64544825486e73f3c7e08bdb1eb61ac436884d08583025c7a48dfb1ad2163c1d281c70582379c6248e751c6a2f4c36e89ef0b361edc71e8e4b1ca62e4c7848f131e361f9c7a78663059e232c2bc82c506e63f3c7bf8fc103261da42b1818d053617c42968265030a1274136827717ae3bfc6418bdb1eb61ac43688f61114a183c19b828d143a1e6c6008fc5073e1f7c46f8fcf0b1e3f04593867d0ade3844335840b0aee100434043a586e6292c6118bda86e710442c783a506e62f6a1d2c1c7054e0a6c2f8852d04ca061424e848f04da09dc5eb8c83110e248c163825101522a440fa81f1088d0dce5be818d12ae10445eb84a914961bc4478847512460b1c441830116fa14f4221812f0536074c2c7826304ca06144a5820308160f7204acc81043e099c28c8cb112160252078cf130749025e04b837301e22e9465440f18b160f0404b8373147e06345e8864117ae0c1407882f10aca2f6c15f81d305361b7c3ed889f080e142a1e0cbd301e22f5a1b9c58b06e50e962258c5f1c1e10e21b9c0971b0a2f5c52583bf05a2339418289330a2e38ba04bc09717ae06644048bda812f36d45e98bd703320ddc5eb8bd1031a01ce1ed83010b1e152c254841105a2032c4cb8185030601cc04b83c1074906362c5818d114e0dcc6558bd9077e1d545eb83751a3a0c0c48044b5896a3472453c37317b206345eb81990b12074c14d898b1aa62f4a3aac18d0eaa0dcc5ec8ba7190e0c146558bd7113b162c68e466d9ad22f443368b90907f12f442947558eaa06344f0837717a51d562c7883e80933c4c71a8a1d11f63db47b78a090f3627644e980490eaa20ba439cf131dfe3c1c78d859b1c9638d42258a9d1b9a27ba336c8bb0d3219b408f866890b3139c39c483f97b2201c5eb4373907e0dcc0c687a317a633021b9c83f06e62f640c681d30b162174528884d8b162e043208bd301e22f5a41fc37317b216240e9885d09361292417c9ef0921199e6fd8667017a0ed2333cf131bf6124449d83b486e7199c1b9882f031920f60e38bf6905f22d451f8ba51b6a2ba2333c373031a0ddc5e9465d82be0ff21bbca3f116a2e945808af486e72f5c1bb882e85df0f6c17783c906e6134a1bbcbd90b1603c2079cb0115e103c607988db05fa2184269866706ee03c434040f387b60f2c17783c906e6134c0e889e3039e19740798262905f2f4c417818d160228fc57885950c820c145eb8d1d17b120be5eb819917b1))))) (q (q (q (ReplayFast.packedGroup 6 0x305c1438165060212c403080a1189a108c2c381d3092605d4641826f098e319a0b2c18d00c22f6c0508bd102c2028a063c2731979028e3f9882d110628dc3788b851a6a22b416185ff0d7e23c45348833177e244c6c840a1801a33c42c5818d17b62f4460b80a10332028c030818d17b60284441800d0fe616940b28b9b018d05965ed85a500c206343f980a1110600345e88249018f28dc5e8880f039a164420c8b87102625742b88a7114ea15741ce89c91085028e5e989e101433d6c6b486631c6a0b3c3db88cb0d3638f43d583910ed2392c729800d0b3606345ed86b100c23c4c6fd8ff1195628dc77f8f7f0142028c36e8641060a34747a485630f8a031c0c68bdb17a2203c5cd8061146e16940e687ff04e633840b78173081631fc4d18810818f379c14e40a380c232ac00680a31e9207fa051cdfb1bd231240308cab001a2f4c143818d17b638d43db8e3d0cc60b3c46587ab1e263bfc7bf8ff11eb61a6c1c887691c96394c2cd86b10ac61f141398ce11afe05bc0b9866d081632ec3408f07058a100478d838f1e9e14f45e5854318be090c1b340a180c228dc26e8af117a601845ed8a37110600340e6827319c205bc0b9840b14d6204c5e3406197ae2f440c68bdb042601840b084190a7a0b0425486f1170a220c68685a1171a11d4491844305aa04ec54185ff11510186109800d0a7a2f445ed818d182e2ebc7e78fc11efe1ac47ad86631c6a0b3c3db88cb0d3638f43d583910ed207747a485630f8a0cdc7258e530b3601845e986dd1bf6379c6248b9119760b1445283ad18021f7c20c81cd0ace161c295838106fe155429783011e263bfc7838f1b12963384641826d04ee0d9c2bb82ba80c3003429e8bd117b6063460b8baf110610640e68567170e15c42c3852b07020dfc2aa895d0a5e07741808bf1026e05dc51a8bb31a56034427482d5018e13cc25980a30aba0a0c379822304560bfc069821705122b94050806102c90a0e14381370602161c0e6853d0db20c5464185c305062f9a109cbd7001a2f445ed818d0426058467882c1984634342d042138b163d6c5ed800d17a2063460b8e351ad21edc71e8663059e232c3d58e4b1fe21ac477f86631c6a0b3c3db88cb0d360e443b481ff1e92158c3e28e3d1ca633c42cd8f7f1e2637ec5e7821317a6379c36e829d98922e4465d8f07058a3c6c22e8cfc842707fc7a48cf11f9e07347bf853d1f8204dc008828704e6194458a8077197a090c4e883811a3e32bc34081e90aaa1a220ffcd1d06ea0efc18189008353220c0b789e308160a046d9838d0ae219fa0b1cfc10f8a0cdc7898eff1e0e3c6c6788fcf0b36392c71a8873068e0e3c1cc8f5106362334417412b8682166a078cbd31bce1b743de40df983214da024c44b1e9d00365258bd100920034250818d01e2037c25e87f317b5037e0c680f116a201245d38a41001a2f446c385e90232037c02480f117a200344148831031a2d445d38a411b0e2f6c5b589e103fe2bdc57e8943084a2844354812a81bf318c45187350ea61d3c4f081ff17b62bf41e68d3f01be1212095c939144a0a72078cbd10092003425085e9174e06345ed895701e21e0c3c084bd0bba2f8443e8bd715d625040af88210d7220343ee87ed07dd03c65ed800d000614f40b18bdb009203c43f0812a81e301243f08bd1001a01245d38af110522f6c1e6818d0fea03c40c68049174e00345ed83cd10521fd404b8bd7067503c65e985d715f62c142be86a9090a03c45f44163963e2f4c0e38273026e29245e5807717ae170c18f897482572f440068049031a27843fa8bd31912175c56f836f0af903c65a48a40812f2bc45e881eb072a37146ee822d0c3e2d245a68ce302ad01866098ce910dd0036024818d012e03c45e8809700920634030800c81e32e9c3bd8a7d17b501865d38961086a2f4c52481370ef620b44008a5914a22f6c03e81610a7a0b842ee84410bd60acc5648bd705aa1a34342862d04263564311400d97a2025c024818d01e21dec4168ba7038e0a6c5ed807d12ae2df4209853d0b1629cc2ab8b03001a2f4c4698489080e099c0b18c9310ee0f0c34580ab0f4a018407a40f198462f6a04bc049174e2f440c68097147e04ac02487f101e104ae09587830f0219fc16089e117a504ae5eb8ba7147e1ae45a88a4105362f6c4ab87f3182e162c44e812b13c22284643817302de22e42058c7f18d60ce433f855d185e2692095cba717a6203c5808853113e157463585730cea06a2078c18d012e01245d38b2317b5025e5eb8a4b012e0cec095804917a203c449788b3117212f45d38af1073e2f4a19dc011001904ae525809702560044006412b9c6a35a43db8e3d0cc60b3c46587ab1e2603c40248eff179e1e147bf8ba7101a063435c8d7f0546025c7f88fc10d360e443b48e4b1ca6166c6fd8bd31bce1b746248b91197606747838f1b08ba0d1c0e68557082628843ba84c313a21af4550869d1e9212447a7833a801b104c2c58273025605540068d0a8677162c247409781e201245d38bd1031a292c17a8d650eb222cc45c84bd076a01245d38a4b031a0bd419d846b04e6025a1dac39f17a609cc2358096873f214c2ae83f50dda1c2c39c40979496162c6708bdb02e605bc04b433b809220a441880f1174e359445c88b3097a292c0c68bd308d6) (q (ReplayFast.packedGroup 6 0x2f4c0228bd117a6305c1104061831a2f62022c011026e073429e82f704e632f466f8c30805f2f5c17b841303a614f45e9813704e6194425f8287005e110c47080b5008a2484236816f03220f5c34580bb0a9900be20981d30a7a04dc139806080432e9c01c8434803b0074010880317b1008600e8bd109e22c0c0178bd317b6019c010402f89e2071c1398ca3119201a44f1401d804200745ed8ba5149600bc54684b713562df43788ab1048202545e9875915d238b42608079160a2f445d288350de225a45be838912d61c2c39c882b0f42103c21286fc812b1bc4328824b19a220b46e48486805700942e4402197b6003400e8bd7004200ac52586f107fe1a0428d82b717b20bdc431853d16fa32044788475088604bc6a7805f10a202ac22c8c9312360d82015ca4b184500865e98651044a079413986f902e6025200ece350f6e38f47258e530b3600845c98e75001a32ec04182730df205bc0b980950ca20914123853d038e232409b8ba717b62f5c25f8011018e0a0400e8a4b005e1d645748de507ea1c4401540958816377c61840839bf603c200ece351ad21edc71e8e4b1ca6166c010800d197637ec5eb801d0dba2e446bf8c49120e379c50386bd026e09cc25f86f90312062c0a28985059a0d441db832c803b392c71a8dfb17a637a409b84bf18922e4400e80bd003e095c2ed82cd0a7a10fa010c02117ae020c5d28a4b05ba203403cc30517ae2f6416881cd0a7a0dd41ed8aa113ca27dc0648079194a170c12b8289026a0872041cbd117b602540338021801a2f5c17b81a9001a38d46b487b71c7a198c16788cb0f561a6c1c887571dfe3c1c371808317ae0d647bf81cd012a1b742cd8e4b17b63fc47e08dfb17a2255c04b855710063d2454f802117a200345ed8095103e2e9c4ab8a4b00721d644418df51c5a214c582830a804339d40ce802113de379c33d8c5f1e9e123c5bc8a13018a35fc17341a99a3a2f62062c53d0826309c6c786bd064e130c4a68257098204ec0028b38812f38d43db8e3d0cc60b3c46587ab1dfe3c1c371800d17ae0d6404a86dd1bf603140068095012e2f6a062ce75004227bc33d8c5f018a2f5c17b8f4f1a3a3d22062c5311f9e3f047bf800d1c6a1edc71e8663059e232c3d5869b07221d5c77f8f070dc6020c5ed86b10f8e0cdc68883ad18021f7c5258bd7012a3fc41ca80971eb63d8450e8fc511be3f4c3388fe51fbe2b3406282f71a3903167a4837316f2292c0d38bd10cd239d436e859b1c9638d46fd8d69107a379c6bf82e6812f2de452581a703d6255c5e88ba7101e00e41e6881f1bea19fc2e08617012e2a02033cba5116a289c5fc86571b8100866248cd11bcd007e14d81c7003e00845098c1d0bc500ae5bc8a4b17a60a6c65e83ff0502019c532802b0ae21bb412b82e517720314166848105e502565e9809519a1067613981c716d213c20c6cbd3103102560c68bd717a609cc09b88e1012906365d38bd317b62f5c0088273097e073429e892903521be2050c1c717ae152c6e340838d661dbc1ac890c80ef071c063406180ee020a006c58b001a01840ce8db517a632040508bdb031a2f5c1808883146e2e140ec8b8c835f31d4133400d80c200340ce818d01422f6c5eb829b03a606dc180852d0be209a4205849b0a56140c50b81f5187228dc055823e833b2f6c050818d033a084c0c68bdb001a0184050819d17a2074c13981af19522e845cc8121116a254c5028c4d18ba2da44308d250546150457589bb0dca1ce43a4874b084a220c50c421397a632045e98b01110628dc5c28bbf171a0c140ecc8331b22357c1c18a16835f01840e9827316d206bc03081d301422f6c0ce8861031a0afc44186f1146e2e146d68d911a2906be3408bd6833b2f6c05086631c6a0b3c3db88cb00c239d42bc8193001a063471e8dfb1c96166c7298b9319a22f4c6f386dd189227bc3d186b11eb63c4c69c844b068e1da40ce87c519e23dfc7f8838f146e3d3c4268f48814302845eb416383a6004413984d300d22322050c00d0a7a01840e980a1083229141bf8381129614b2050c0a117b601845e8800d02ca2f4c0b18bf902ee33c20b1cbdb014200340308f5b1efe3fc40c686b11f82198c71a82cf0f6e39d40c988cb0af21da40e98e3d1bf6088467881ff17a6379c7e78c231e921b741d98c49170a29442b1880512ba058a0bbcc23035e16820b2c1d3002223cc26981730702076425c8a511845058e16280a3953207a2050c00d00c214f40e980a1083229141bf8381129614b2050cfc11e2635a43318e35059e1edc46580611cea15e471e8e4b1ca6166c5c98d3903261da40ce818d17b61ac46fd800d0442379c6248bd30dba27bc22583470f8e074c7ad88a506ba33c47f880a31efe254c6bf8163116a220c42e84f514a202820b1cf491e9e3d84146813307261e6c3338efe81473fc47ad8f130cc638d416787b7119615e471e8e4b1ca6166c5c98d3903261da40ce8dfb1892058a050c1a70ef101865eb8061031a2f445ed80a102c205945e980a30b1a161c6438b630bb9028e0b28bd30142234c0308bd11b0e2f6c626818d105a003460b84b50146108c0bb40a380c22f6c0508bd1031a05840514177880e31340e683ab0b062a2c63582671422286c31a8c9316e22e0c3d3885882cb00345e88bdb031a) (ReplayFast.packedGroup 6 0x16f45528c830996136c13c847f088607c41568bdb095e1bcc01c80c917b612bc441895714961dec0b0800910d617f4413879d144a359a064c54f047900666b2858b117222cc01c8c590142300c58984810032178c193859f00810286215853d17b60a7c16382cd019205f412c840b0142285c2f1800308f9032614f8683015201742328055131e0c840738bdc8153094420580a90bc207cc11f40bd97ae028c05e40c5860a0c046b240bd817a24146c240bd817a0c141808d64817b22745ec40a3974e025e00e80970b16380204bc58b012e035400e829f1cea2f5c52588ef11da3614574817d02f20c1440680c505e2320c7a481d3095a09b413b8bdb017a028c06f82bf08262de4441817902fa032460182c712a2102c2d440df803a23bc476817d02f22f5c6c2840b0d0102f65ed8b7911061ac47ad8d690cc638d40308eff09be0b3c6f38477119615e42b0856317ae36145258ae9060a320c1788f7f1fe235fc7e08bd11f9e069c07882bf07fe10041e188af1e2615dc3348987179e02f468f8f0701bd03c6205868081bf229478d83ad18be037a051c45108ae221c200832a812f00742ca80a302f205f404b853d03a6104c20588e2812f035400e80a302f22f5c0be8bd1195a2e945ed8b79034e220c1ca8957172a2e742ca8bd3053e074c04b840b0dbe1a0415f850b033e11f44e389c315b6355a06ac0f117b22f5c00e88ef01aa292c57483051139042e09781cf0e3503c600e88ef1b0903565ec859501462e940be817914fe094403acbd905a201d2064c203040e110a035c06507fe01aa062c8ed02fa346a060c587083214aa05ece351bce075c05e4091812223b205ecb930b3502ee58183810ad502de13982fa816b0dec1428cda814f3f0460582bd03d1028e2ca88ec814304d435a8442812f2e9c5d281d305ee0256447809197da30c200ec58b003901e62ce81c7016d01ce0fd826680c30b3c34d402b97ae12a417c82cd06a21c3200fcd8f1b1a19a435685a6803b003400e801f00c22f445eb82d100e600ac03ac3db0121018600f801d00c2074c2a4406f87fe1592030c01d0832003400e801f00c101a6041810f04ad01860308bd3038e0c342a58bd713020b4425483db12ee300c4cb828f01820a245ed818f16f2226c43d8acd14962aca030c30d09560282015c2c917ae26041aa84a9005500be1fc83ca803f007c017801d0a7a10640e98a4507021ec2017c01d003e00bc0e98bd1083214f45228bad01dd00be00e801f083214f45ec81d30a5229140068bd107020dfc4a58bd708320c340e18e0d0952032c633832109b200c42cb8965025e03544ff402186920d1407a401f97a200bc030800d003a008400f83a517b1007e5eb801f06a90186006801d00422f5c186835500b7060c0c28596803f0c3426a83ff0536007c016805b06ae02a416f834e803f0a6c25481c7003e0a9c03c86648043292c5ed806100de00bc00e8bd917b62f445eb84a9001a01a4010406f801a00745ec802f17b62f440108585061a28145eb84a903a60a6c4c58bd117b2255c1ff8039101e106429e8b7900de01d404a860703420b5468c8bff05420cca04acbd1101e0cfc47b8bb915661bb443d888104ce175c64485ad0afa2b7c2e54083821a0e1203ac4a90536300c22182cd058e04bc09a8257060e341c016406f8536074c29e80a7142601bc1c28075021608ec289805f142a1c6412c84c90fc500860068d9716060e044a584a517a22f5c20c830d1b2e2c0c1c0894b0386144c70681d309520f841eb8c6700421364583829b047a1bcc187407981520b1c4a54069974a0a6c0e3895703d612bc1ca88b5144e2fe409883ff0a5a1bcc32b8687005a2f7424d82d50902300a030c6f1061d01165e885e71082194a017c01d17a609cc0ba86f88033292c25783950de6120c47b80190bc500765eb800d136a00740e9802f17b62f6429e8045082636ec3df8d7700c2254c5eb800d08ae110c09b812f17a60ffc205805f0c5226bc090806788061462017c02f008a2f6c0308bd7003a05945e98bd117f205da030c6631c6a0b3c3db802f1cea064c46585791dfe15847a4856317b62f640068bd7003a01147f88fc11c7a37ec7bf82f707fe30c45ef816317a6379c36e8c49100a2a7c6408cf11eb61ac47e78c23170a028a017c02f001a26d45eb402f97a200bc5ed8c1717b100be00683ff17ae0bdc5e88bdb008a2f640b0882d170a0b0c4568bdf058200bc4ed891b163101160068bd7008a26d45ec4045801a2f5c4da8d690cc638d416787b711961a6c71e87ab07223bfc2b08f490ac62f6c03086b1003a141c02286dd001a2f5c1ac8fcf1c96394c2cd8ff11f8237ec5e88f5b0f8a019c5e881cd05361b7c29e81370022088413980c7175a0854140809b128e1c4c63e40679bce020c65d8f07153e22941ae80671cea2ff433d8c5f1e9e3d84146813318020e4c3ef879b0d460d2c26b878d1fd23f7c7f08acf159a19a46bf82e680cf2f6c60b8bd080c32f6c358801d0a0e011436e8d690cc638d416787b711961a6c71e87ab07223bfc2b0800d17ae0d647e78e4b1ca6166c7f88fc11bf62f447bf81ff05ee3d247ad85630f8a30c41bf838100ee379c0418cbb1e0e2a7c0f4838f1fbe3f847a78acf159a317c334867b1afe3752022cbd700c22f6c006801d17ae))) (q (q (ReplayFast.packedGroup 6 0x1542158951081624cc5bb8d1903690156003801f0cc638d416780550b8e018400e8bd7008a33e46f384771c7a1eac1c88e4b17a201640278bdb182e07fc7a48d7f101e3f3c77f85610ac62f4400e8bd7000e2f6c60b88830a7a29442b38b8700fe3fc42aa849506fe0e041c181ff1e923dfc3588f5b1f8235a44a880bb0dee0fec1e1826d0cd2028a03fca5106fe0e041c18301176e2b94091817b0196022404b401f808a001c02a8bdb00b2013c29e808f17ae001c02a8bd1003a01640278bdb182e07fc7a48d690cc638d416785c700c2011467c8de708ee38f43d58391003e3bfc2b0856305ea392c729837f07020e0c1528d7f1efe3d6c2cd880f1f9e10642868a471fe238b4578814310962c1403f8b6f16fe34dc34c8cbb153e254402980a680ff2f6c4418aa9015218ec03f408f8ace023c5c381a6811f2f44003801d17ae2f6c60b88830a7a159c24a8b8714da155440986f3011d01fe5168ab6808b007c5eb800717a201640278bdb182e220c29e85230a4e0e340608db30842204c17a81a7078e0afc0228bdb101e0a0432a861f12b224cc03f888c808b15c446c401f800e2f6c4418059003a2f5c027853d17a2007c67c804514a22b8456a8567170e02840748d8305ae06b455540a197a200745eb838317b6220c4078089017501166b486631c6a0b3c02a85c700c200745eb8007003e33e46f384771c7a1eac1c88e4b1ca60e0c0278b9b17462f4402c8bdb182e07fc7a482a51afe3dfc3588f5b0b36203c7e78fc1014210642868ff10286212c0548b6f008a046408e85691dfe15842b181e9153e32ec34c87f71a6e2b0c6b98dd6808b007402a8007003e0284286884b054a050c1c08bd7084224cc1bf84191fe2291c3318e35059e171c0308cf91bce11dc71e87ab0722013c5e8805917b6305c0ff8f491afe1ac47ad859b1c963f3c7e08d6908ee38f47298b9b17463dfc5e8880f0ffe2544029804504ae0014334869919761d5c2b181e9153e3bfa05dca5106fe0e045e8842b12a2102c4998b7704fa0f9468c85ad0b4102a65ed88831552069c55986f30c762adc6498a251392271c20388f70006175c2d585e30c1a1c7c16684c107ed028602a801d17ae001c00f804f17a201645ed8c17110614f42b38495170e29b42aa8813034e1bcc047c37f07020e0c29e842b12a224cc37b80a1190609b413c8a5b08f2112200fc007003a2f5c0278b9b174601545e8805917b6305c0ff8f491afe3dfc35888831eb635a43318e35059e171c7258fcf0a7a3f040308527071a03046d98a6d0aaa153c40981a71fe21bcc00f8681011e0afc1fd8e3d18721eac05583910ed20a542b180a394b638d40478e3d1ca6166c0b58de70d3232ec16281e90c8a15dc13c89ff0a7101fe2eb847c80ab162c02c8007003a2f5c0278055009e001c00e8bd700fe016202acbd1101e14f402a838307020dfc5ed888302c2357c0548a51149a293c2d0855d0bba09f42e7831104a215f42f6829f12a204bc085878f08861bcc08680a2815301545ed8161170a220c1bf838101de0e0c17a8c6510d6069c37988d90bba10645db80890ba6032c04b817a814723dc6d4409786420f2a02ac53d0a460e3402a841919d9022615f83ff033d015629e8bdb02c2015203fcbad17a2203c29e87ff053e26445ed8883170a058402a838307020dfc6af895100fe294456a85a104fa12842e7825109f604bc2e9826708861bcc069407f97a205845c2888318ca21ac0d386f30bba01fc21085d280ff0e041c18b8517a2102c499827d16ee017462c8d19131e0e5c630857c80ab2f6c5c288830a460e3402a868080b3001c5eb804f0b16205a027c007003a2f5c03f8089003a001c5eb804f00b227b4003801d17ae22d4027858b0a7a14740be8179081608641c68b8717b630e444181a7015601941b54089809e01fc2c5853d0a3a01640be8179116a102c6f8407f8532162c29e851d02fa05e4256840b19b60e3400a80a880b3162c29e851d02fa05e45ed840b19b6220c5c28523071a1a0414080559566225c0d382bf07fe17746c8888b1b961932027c58b17b201d462b817d0a3900e629e858b0176378200cc14912a224cc5114009858e106c0654007800e264400e4007800e104c0518bd7018a007405e8007053e071c528858b0a36143c5ed8b7905fe285c31d8458800f2f4404b80bd014600745e98bd70032113c00383051ac9001e5258007003a2f445eb809717a6028c05e8019029a071c14f899900722f5c0518097133200745e88bd3017a006400382c7059a002201ccc0308e211cc2f18041173e0ec41d784f0801305340e38149053e162c21e81e302aa178c4a88054800f02f45e8801d17ae025c5e980a300322f6c4ab8c17089e0524407877b16fa0584004853d0072258452c82e11002177413e84a10b9e209c34f81d30b163474205804f142e0b5444c84fd09822c1403f8006809f255c2c58b2d08160e7463f89c71386109444982ae8073025c5e980a3003a2f5c5e880bd0032113c5ed877b16fa058429e89990071001e601846f0292102c34583c90aa6114c4ff8649000e0944212808907d2130c02c804f0ae900e646c86ef0626356a00cc29f101e292c17a899917b6305c4ab81d311062de41ca84af0a7a069c379801917b6292c29e839503a6305c17a829f0b1e) (ReplayFast.packedGroup 6 0x3dfc5ec86b10dba35fc7a480d314a214bc123835905ee331c61883e100fe37ec62480cf0eae280419b81f70a820f9c2c085571f9e082477f424781a60a045e88bdb0486207466081790b16129414d81df04ca00546f38e191eb63dfc5ec86b10dba35fc73a80491bf605ac0d142099f822a7c45283ad0456300450e876d1ec2076c55f834b038a135c33981e30c8a32d20fbcbd706b22f4440e81791bce2f6435886dd0c563d246b4820f02ee130477f8a9f114a0eb41158a1d1ec22afc0e28673192e19a44c28d1906e101267e08f491ad2198c362869b0ff215e40d68a01066e3bfc7898e4b00922f5a0d1c88314a22f440bc8bd90c5623e40bb84c115ae300c61a84090dce2b3c5ae847a81a7090c5eb86b915e22ba47168eff160a062c5e88bdb0486207466081791f823dfc7a48bd90d622f5c7ad8e751ad2198c2c581df1c3206f43fc85791dfe158450083370502129414d8265002a379c72586dd1afe3c4c069816b1bf60122069cbdb11060a045e88243103a33040bc858b094a0a6c0ef8265002a2f64315871d01a628b45bf86fb015607dc11f418b97a22f6c121881d198205e47e08f7f1e922f643588bd71eb639d46b486630b16077c70c81bd0ff215e42b08a01066e129414d8265002a379c72586dd1afe18ac1ac8c3100fe37ec62480cf153e22941d6822b143a3d8455f81c50ce6245c48a8d8f1b1a148432781090d5e1ab44338b7f0151012662480cf14de1ddc46b88a500920eb4339822b1c1e2c220b5c1df0b16031403f841f1a79034e5ed8bd9138e3c4c7e08f7f1e921ac45eb8f5b1cea35a4331858b03be38640de87f90af2090c77f856114020cdc5788b051c5a33046f38e4b0dba35fc5e88d37069a034c0678777009219cc6fd80c500fe107c67f40158536077c2c58bd9028205ac1c08209002905ae54d8a4b17ae07dc11f80ab08b20afc17483cf0a2624cc043823882832f645aa8bd1103a18ac2e8871d041e15640bb889b160a2bec0a08b9d167e10940c58bd117b218ac5aa820f0e3a10240d1816a82832d545258ddd15d207043b981410265062e2eb83a111ce062a11dc6d31c15055652681550b4108ce1f681e28037235c45283ad0456300450e876d1ec2076c55f834b0036135c32981e283472f4440e86cd0e1e068c13340499e9201247b086ab075a07ac11d811d046507ae3b5876d03b607ac16d40499e260122115cfc10455090e5e98cc084832f5c5e88a051536162c663423b9e922f6450e8d4304673c4c3e4422b8ed61db40ed834b03d7135c0f181eb09ca3f3c4484225882a28dc33f42039f9e046408e8c2d0ad23f0410142238ae20f62110c233084908765e98b011639085e5e98b0104272f4c44d8b1104cd04ae3cf812a8023283c008420797b2047408f83ff18e60522101c7d50a6907fe5e78d1f114a0d743ea81db0696135c0f18c01075a0a347bf8f61175a2afc73a832883eb347c0f841e9866e0eb40f441f3994e1f7c0ed82db09ae16ec0f141e998021d740f481e3078907c63ea88a503b60eb41a58c0103c6135a0f5cfeb0f2907a67f4869483c73fa43ca41db9fe21a8a0ecc6b30da1075e2b186d0818f071c06340bb8ec602ea047c1c7011d013e2d0804e839f283c31e402b805617520e1c82d1a8103365bc80cc8377162c4da41b7974220d20dacb050dfd06be27082a8802b005430a41ad87221da20d5c03f13c60e1a0d4c3ff07a1029e0f180a6834335a423b8c4917de394c5eb8d1f058a383c3bf419d92a62f7a099c13317a1064e5e9880f0fb62a5c635414d840a110a06ecbd117b62f645eb83ff05ee31cc635814916ae2d6c5a58a2d144a246c27380dc829306bc5ec41378d9e276c39f8d411c1503c645a814d0292259a008c0f104a9003e5e9827303a60044209853d0f7e35dc09b8381088623844f1825108aa003a0c8cbd1103a17d42f488e702ae1b1c2bf8cd2831f00fc2058c30831b05640d5418b8d4e180a0c4c3d90aba2ae20beca1d1ec23d3c2af878882f32f4c5ec8b0116c205de5ec862b05d63224204416b8fa20c5a017c2f707ae00ba0b2cbd31602255c5a88a8b0c56207436989790e06225433a85d11376217c3b981b282c700fc0ed415599a604ca0a6ca05144e22d466989fa8293289c32d414597a62074390414399021c2413340dd81ba1cda099c5cf052104c639c804d0e7904be5d384cc82471ba45c2810f957a28dc478410b87fe100a078c6eb0b7d03be02f840281cf1fdc271861281bf2f4431286a5084d03562c7888e81a7145472940c9864e099a054cbd9084a02a2062c29f12a2097a05eca4b034d02ee5c286f1105a1eea054c5470e39029e214841c8143028465740a38b1605aa050c54f06cd025e6188cc5011f09cc37b405d96de2dfc5f4405b970e378a02cc6cf0915007e36484c4803b0a24407826080330c3402d4007803a001c4c88bd2800f074c5ed858b17ae001c00f8059003a14f420985670aa60d945e88d7700fe203c60b837f0702104c29e8149053e00644a889330816320c5bb8cb700ba09b413b8279181e296c6d884cf0892063c18e81ba80ff0dfc1c089510a3901665ec83750f7101565d680ee803f162c00f404f84aa17741cb4045960a2e6c578401f97a2001c00e8bd7009e2f6c441880f0a7a01141c0837f19f2007c5288567170e)) (q (ReplayFast.packedGroup 6 0x2d42c5837503be220c6d98bd707b602f205ac14d0842186c4928dcb043e099c0d080ab0169068655b873b13b20e8a0c8cbd7002a0dd42c581df0a760e3457483051139062e0d388af10cd05f6209841c82d70de427f89671b6615c20aac1a7033d05362c585cc817b16541ba8101167a2e0453180bd033d050651b80f281fb07cc07e413386060f2207ecfc103d5034e35688dc819f3f3c0f8405d917a2bfa00ac58b002901260698bd8802b074c5e88bd9002a28145ed8243009223f430e815511fa2f4430e8a65170a1e8c4a98a05103a18ac5eb8ae90a2e27e44f6813302ae28cc3438a8d11020e5c16a8413171a27041338acf180501261218bdb002a330c14d8bd912a62f44502881d0c56289c44181910092033c07e8a51149e29340788ad502ee0bac02e40fd87fe2f5c17b88b517b22f44502862b0f26145c4fc85f9052201a468c8984819f220c51388b517a22f645028953053620740678a51149e29340788ad502ee0bac2a0845e819f22d45ec81b517a2281431587930d2e2e844fc85f91106289c45a8bd912a62f44502862b0f2e335c2f6822901521ab407e898f077636ca02eccf507cd01265138953052e129c2038761015900565ed824317b22f5c2c5801511fa01241c1895907b21a0415f83ff1106033a024c1d300ba29441218bdb002a01242c58bd705ee30c41bf838102d601fc5e8881d17b209040bc8141170a1bc44418c811abe14f470b853d0536155c0a6826480bb090c5ed80150092162c5eb82f718620dfc1c0816b17b209040a0805c82d7162c0d58bd681a710242038c1080932f6c00a8b85048623f42c58bd917a2220c6af804914a228dc5258a4d01a6074c0b5807f18fe0ba421b8b53118905ae3788bd70b16320414d816b04c9034e0e9824317b6005402480d3149629445ec88831abe162c5e8881d053609940be807f1a7a068a0beca37149629444418b850de22f5c640816b8a7a33c40a6c20511aa110a069c58b03a6034a024c01517b6308c0248cf082130afc0448b530bb9034e430829a80bb308c2c585068093090c5ed80150de22e144788c2317b2220c2c58cc102820174209847517ae077c14d82650a7a053200ac58b17ae3dfc5ed82431afe2f6473a81df0536330470c8265002a255c1c189590d020afc1ff88830092293c12340499e922f643588f5b1106379c36e80490c8217743768a6d0416149a024c17d1b662f1c6fd855714da15c43968638802b33046f3829b0b16077c1328e19094a3d6c7bf8bd917b61ac412186dd1afe3d2473a8015009209040698a51146e05f46fd807f19fd034e5ed8bd9009209044418a9b048633042c584a50536077c13280151bce38645eb8f5b1efe1ac436e8d7f1e9239d402e817d1bf601fc3408db3178e18bc04486e714d9033e2ee8b3480bb2f4450d8a11103a2f5c320889f0fb608ec18284070e821d141f282bf00ba1cca024c24317b633042c584a50536077c13280151cea198c70c87f90af206f46f38e4b17ae3d6c7bf8bd90d622f4440e86dd1afe3d240bc8fc100920d6417b8c3100fe37ec62480cf0eae280419b81091dfd01260248cc117b62f44121881d17b218ac441818b17b6220c0248cc10536162c5e88243103a2f6431580d314a22b8456a8c3502ee0bac2a084070a66168c0558633041a33ea069c28117a22f6c121881d198205e47e08f7f1e922f643588bd71eb635a4331858b03be3864362869b0ff239d42bc81ad14020cdc7898049094a0a6c13280151bce392c36e8d7f1dfe06840b58dfb01a50686083888317a220740bc8bd90c5605dc1918b0515b6101461a8bb508122ec43738b7f0a0e2aa20c5c18b0b422b8456a85cf159217ac0bb86930c1a08a448e8b5f16b228b4273418b97b6220c5e88243103a33040bc858b094a0a6c0ef8265002a379c70c8bd71eb63dfc5ec86b10dba35fc3158f491cea062c2a0817d1bf601fc0d286811b662f1c69282bf0786263c53681a7115e1cb44bf418b9e2639d4331858b03be38643fc857904863bfc5e78bd117b6207466081791f823dfc7a48bd90d623d6c362869b035a280419b88830092129414d8265002a379c72586dd1afe18ac107817715b630d420487d70dce29b45e3807f1bf6068445283ad0a0e080a084cd691f823dfc54f88a5075a08ac50e8f61157e07143398d8f1b1a281c0848b250eba076c1a584d719e208ca0beceff1f8235a433186c50d361fe42bc81ad14020cdc7898e4b17ae034e62480cf14de1ddc46b88a5075a05f4115404997a22f6c121881d198205e47e0858b094a0a6c0ef8265002a39d46b486631c321fe42bc81bd1bce392c5eb8f5b1efe2f6435886dd1afe3d24069804906b20bdc6638c3107c201fc6fd8c49019e1d5c500833703ee15040c58a510a5e0f9c2c085571f9e082477f418b97b239d46bf824317b63dfc2c58bd71eb6392c660866303be38643fc8579094a0a6c132801517a220740bc80d300920bdc618807f1bf61b746f38c49019e3f047a486b1037a1d5c500833703ee2d7c5748e2d1dfe062a024ccc11bce077c5eb8f5b0b163dfc5ec86b10dba39d444180491bf601fc3408db3178e0afc2ab857111b2091e2ee8c5481a72f445ed8243103a33040bc8fc10b16129414d81df04ca005473a8d690cc638643fc8579037a379c7258bd71eb6) (ReplayFast.packedGroup 6 0x18c039829b0b4a220c24b8bc510022e6c03d8a51149e1684297818906b602ac67d80e715360f9415f8401123a17b42b68159066a00d46968111021a296c38682cd04ae0a5c0568b870111039e0ef8bd117b218ac2c5880b041a14f437385670a661ce42ab80e880f700545e88bdb17b2018c441858b17ae2bbc3d48131153631fc1f282bf111624742f680e7178a0a6c0ef8bd10c56202c5eb818904aa02ac1ad823f0ada01ec19888890e1a0b342e140f9995e36cc48e85570bd6088a024c40b148e278c09687150e9a012206fc88b068632bc0ac8869187102a65cd8bd110162f643158073053616942c58bd70d02020c064838101be04743738d0911121ce44458231144a02a206fc88317a22f6431584070812099c2d18b5901be1a8429980f9109e1f3c523415983be2f5c444893f126e2c3413387611a121092098cbd110162f144008b9b0b4a2f6431586f502620afc445822f045202a45a786a1041904c65e2829b17a22f64315858b10162f5c34080c90c96062431880e78516177c2058bd302e617da064c0ab033633ec073820c80e7220c41b406b802a2f6c0ef829b1106018c5e88bd90c56162c5eb8a3709ee2d8464389b7044e0e6c3fb8bd315d601941598125123a184c15f8407089a1a0417e838100ed01965ec8b610c56202c1ec818904aa2a2c055835b04ce33bc11f406397b600545ec8bd1060a032403580650156192c03186590b4206b42ee406b81922f6c00a8bd9092e2f5c5e888b3117201ac32a855d0b421bb436585df02c632ba035cbdb002a2f6424b88b903d6220c064858b060a2f5c5e8862b101601ac0ac807318fe284450d83e519f20afc0988a5115ae0bac203876108f504c600a88290fee2f645ed8af10342068a039c72b0fee2f6424b88b911662f140f585a5060a2f445eb86f5103614f468c815f170e29b4365832714a22b5c0c4876501560712035cbd9092e22e44598bc503d61694441829b060a077c5e8858b10162f5c4008b9b15c22b6c0358bd113223222035c06b18fe28441f282bf19f22f4c175840703aa1ccc0d08b6f09ce04c2035cbd9092e07ac44181df0b1614f40358bc517b22f44405862b0a7a206c68c81df0b162f5c1c0837f19f225445e9817705d62ddc2ef8a4704aa0f9c299835b0aae01ca035ca171b6634940c5406397b20c142c5806b18620dfc5e880650156192c5eb824110363464031828b0bb9058e67c8bd282bf077c657856707020dfc523895108c905660af84c1034903261828bd117b218ac00a858b17b6202c5eb815907fe09046188bdf07020dfc06486590caa1fd42d0818d035a15740e08751080e1b9c176873917a606fc0b18bb881930c142c5801517b605641ff8bdf17b209040ef849717a2202c37a881b024e03245288a4d15c22b5c2d0852f178a1d9443a853d100202ac2c088311052044a064c30502b2162c1ff8bdf17b209045e8862b002a202c0ab829b03be2f6c48a891703621fdc41480c915e106c63988613036106b62c58bd70516177c0c78bd2831b06341d0873482b32f6c00a8bd9092e2f5c5e888b3117207ac0ac86550fea15742d084610516177c3768bd314da32bc1c0837f037a102a0acc015117222cc5e28bdb0b4a220c5ec858b060a2f5c24b8bd10c56202c0ac87f703da29445278ad70b4206243b2835b015606940e283e5057e11ec5c381ac83db00545ed81590fee20a4441830517a22f64315880b17ae2664578815f0192284450d83e5057e06840d141eb92b60f6452786ed14da32ba0e2c1df0b1614bc414888317b21bd429e85670a66160408982bf035b219c3b086e71af22b0c5ae411397a22f643158bd7079627541f086af02260aac05441a597ae2f4464484bf02bd068e441818b049e08b41178bb90e52247a064cbd117b218ac37a81a3170e155c0d381fb0191068e5ec86f5117222cc5e285a50536077c5e8862b0342068c46386e7034e06245dc89a9015608b4658871d0a8e17b4357856c83472f642038409035a1d445ac824d144a068c5f485dd045a1bb45dc415f97ae2f442f4815715360f9415f8b31123e1c1c0af8d2c82b322e44598bc511060c145e88bd90c56162c405880115c205640d28b870aae06440d3818b06b60afc1338c7303f506965e8880b17b218ac0ac88b911662f144008ae117361694441829b060a125c5eb8caf07020dfc0d081a5153628441f282bf03162dbc0f58407135207120f5c8830536077c5eb8bd10e8e07540558b6d0e621ce405685ed09ce08dc586856d17a616bc25f8ac713c61aec0ca41a597b2125c657837f07022f44405862b02b222e44598bc510022b6c57081df17ae1bd429e8567148e069415f81ad0c2606f417541a597a2202c5ec862b02b222e44598bc510022b840f588c7034a039a0f5c8b91166220c5ec84070ea2068c31889131aba138a0e2c8c7031106f64f185f6835b220c5ec84070ea21d1c0ea819b03da099a0d2c0ab0311068e1ad887504ce18ec0f641a197b2125c2c5850682b317a4631873502b20ff20c8c8830ae217720a6ca27166d02d651b8640802b2f5c05a81bb002902d62c5801517b602d40ef8d8502fa02f629d8883144e22d41ba8db3071a05544f98ae8816b2f5c00a81bb03222f5c00a837507b6162c09981df17b6220c531853b020236cc1c681a71566)))) (q (q (ReplayFast.packedGroup 6 0x2f5c1ed888519ca1a0415f8d630bd60c144418dcb0b4a01ec17e813305b22f4440580410de205842668d911736018c024404197b6005424b85eb005e17b42c58bd1006a01043fb8d490b99010614d8bdb002a1694441807b057e162c0208bd1002a01ec15f858b17b6202c4008b9b09ea263c04487330d5a1b9c51540418dea220c4c184f50e6500d6053804c805f2cbc1cd400f802a2f6c5e88bd9092e00bc00780350cb207aa01acbd70b162f644ad803517a2202c2668bd912aa327c4ad8161170a18ac5eb830515c231fc40d8157024e0f640e780db118e04ec05d887b04022e3420984750422186422140359a8e01aa007cbd1002a2f6401780350cb21ffc03d801517b62f440b08b85092e162c5eb88b303220894519800e806b2f4400a880b17b62f64315802f006a01042668b9b174605845c286f1105a2f5c44182530092018c2f5882505661cf45e98d19037212fc0b4819480c72f6c4418bd1002a05845c2858b17ae168457782ff11e21304419841308ea300c16a8a83039e28cc12a86c317a60a2c0448c1e8093220c5c286f1105a0b0c39c8d0d0b422bbc4788231037e16dc0448c930156138a020c157048201ca01acbd917a2202c266882d15b600d40208bd102c22e142c58bd7110622cc45c85dd14660a2c4638bd301760f0c60f404197a2202c41684cd15b600d45708b850de20b0c39c888311e2244c3c3403597a222ac4c88c88805f2f6c5ec858b17ae00d417b802f12b630c2017c041005e2f5c01a82f7002a2f445ec862b0b16090461880eb07020dfc0638bd2808300545ed803500c601ec5ec8a4d044e265457782d509822f5c17b8c2b03be162c14d83ff198e09046188083103614f468c8985066601a4150809d0a1a091411c402f802a2f142c58bdb17ae00d401782f700c601ec0ef8bd9092e2f44405829b07fe331c1208c3100820f8437a881b070202ac68c8a3101ea1abc356811100be14f4523852f0b02296c4ff82ab00922e8c5cd811280932004418854711f20d4a020cbc517ae0bdc5e8864b031216840d64035802a018c03d8bd917b601ac01a8bd1002a018c020882513222f4a020c03517a200544058bdb17b218ac03180730536125c2c58bd7008202a4526899510ae1ea416a80490606311c2838e2f009a102c5318d6280932f5c3d48bd110162f6431580731106125c2c58c2b00920684026891d057e31cc40d853d00c902a65ec849717ae02a418180c905161bb420586cb195d03265eb830304aa0a044998a47085502a65e88bd91106125c2c58bd701520f9415f891d0a0e0132054cbc517a2202c5ec862b0b4a220c24b858b17ae1bd440d853d1a32057c5c38557064e01342b8891d1182062415f820d0156269c22686e710aa2d645af80d316b901ee5e886590caa16845a1406b9106125c2c58bd712b61a0415f891d0bd607aa032cd1902bd01265c38557064e069c133404183be2f645ed801517a228dc27b82270736019201acbdb1106018c0ef801517b2125c2c58bd7006a311c020895b14c603e2020cbd7006a0bf46238bd1002a2f6c031858b00822094159812517a6358c5318381018d01065ec8bd117ae00d4623830300d600544058bdb0c56018c039888303be125c2c58041149a26543d482d50a0e38bc2058a631b66062a020cbd117b2012450d8a11006a00544058bdb0c56018c039829b0b4a220c5e2807b0fee20a457689e904aa06241ad80ab19f608bc6bc824f0a8e1ccc47a890b0082099a03dcbc503be0a6c2d28bd9092e162c5eb8bd10152294452785a103120a041ad80ab126633ec03d84e3077233fa03dcbd917a218b4398873511ea1bcc5ac81e500f502a644181df0b1602a415f83b9195e36cc2ab815481532f5c181858b17a21a04205828b04aa06241ad80ab19f6138c0f08d630c5a26cc0f7407b89ce2f4a024cbd7006a0bf4623830317a200544058bdb17b218ac03180730b16206c68c804917a22f6400a881b1a321bd45eb8035188e202c5ed862b00c601cc2d28883092e29344ca885715d22bbc3d482d517361fdc29e832d01520afc1dc80de809301ec412812517a6358c25f8a630702012203dcbd9002a1bd401a8bd110162f6c315806303be0a6c2d284970b162f1429e807b0fee20a44f48df104aa06241dc835b0156138c67d8229109208342a3804080f72f6400a86f517a2202c5ed862b00c62f1429e803503be0a6c2c5880100f6293c1c681890772032203dc06317b600540988aee808306cc4ee403597b6220c03181df002a2f6424b858b006a256c50b80f8806b2f4400a880b17b62f64315806300e6220c2c58bd7006a09f441282b3024a2f4c68c891d097e0afc50b8c7307020dfc024403597a200544058bdb17b218ac031807305361694441849717ae00d43fb87f110522bb44f48ae91ada352452685a103120d6c0558cfb045e01045088a1b07ca093c6bc89928083220c0ef8bd117b218ac2c5880b038a14f4106824d0a5214cc47c85571b8500d65e8801517b62f6403181df0536220c5eb8035022a041c526899510ae1b5433f87a905aa01ec54d83e512fa010438682bf0e8e1d8444580ab06c6171203dcbd918562e6c5e8880b0c5601cc2d28883092e206c29e8d19065e0ccc05482bf075e037a01ac58b002a2f6c0ef8bd719062f444058bd90c56) (q (ReplayFast.packedGroup 6 0x25741bf8381129625cc34180cb040a09e416a80d1088e2d8451b86d3160217bc54a400197b62f6424b803917b62f6424b800f0b1e2f440008ba9028a0592000cbd117b62f644ab8b551516125c007801917b62f446608bd3028a08740098617000100e629e8bdb17b2255c007858f17ae0c040e38bd1094a0a6c2f8818504d2102c1028c7f0f960ae200cc58f0032129201bcbd3001e077c20c8bdb0a7614cc5eb84a9007200dc5fd403997b6220c0a6853317ae0b4400784a9116a05ac3bc86e7159e370c55a8a4b1bb100de5ed800f17a228dc59d83771c16381c39182fe806b003c5eb8bd105a2051a00fcbdb11062f440ab8ad9008100260078bd117b62f4c40e8bd9048216245eb82f907fe067420c862b0032182400480cb06420b5401887510b2e0b645ed8bd717a2003c20c82f90b12032c16683ff04820a6c252813f00d2109c34987f50bae05b200bc03702f500260078bd700122f42000c00f00021fa2009c00f00021dca005c6db001500465eb800f0602128c397400f97ae004417b800f000e003418280b500690046007800700221e8c009899117a5004e007800d002606ec5eb40138022004c00787a3000d004e5e989910022004c5d68bd117b2281401c800f000e28dc6c08def105a29ec45e88ad17b605844a98a65039e1b8453c8c6a8027003c5e98007002200e45ec81d3002626442c588610de2070c6d682c317b6254c5c2890f1236246408788d080272f445ec8013182e2f6a009cbd3001e00340e980b680232f5c44e800f000e28dc00b8b010072007c0088013147a2f6c5e88bd902c21b52009c58b0121004600f8bd9002e00e40078007146e2f44320801317b62e140228a3d02c220b46c38010808b007c01c800f002e001c51b80f30b1a0ffc5e881d317be04dc01c800f000e320406e4013801e001c51b80f300250046161813d00220f644408d5f029d007e5ec800f000e005c580801f007228dc5e8800d17b6011451e81610da9011600780070fe6220c01c8b85146e01942c681d300fe02d450b88b916a630fc6bb401797ae22745e989910089004e2c68bd7031e004c00b8076808b01145ed8bd317a2003c0e980390de20ffc5ec8b85000e28dc09188f10b16090455d8bdf038622b40a44045801e2f4c4c8800c803f01ac5ed8039001e001c022801f16f6255c5a889ad001e074c003858b160200e45eb8bd1113a2a2c0378cc7186209041c0837f0ab206ac10b8dad009101be5eb8039001e001c00681231106042403f868080d72f6444e8bd680931b7c6d7404597b601145ec889d17ad01165e98039001e001c5eb8bd112ae2d444d6858b03a638041778861001a36b41ff8c73024631aa01cc039008a003c3d18006808b00e40228bad001e001c51b8792808b2f4c39280488073003c003804500722f5c035858d1a3a0c1405a406b801e001c0228a3700cb2c045784045809226445e9403997b200e40228bd1182e2f6a022c00f0072001c02287a317a5011639280488073162c0328bdb00722f640078007110607340248a3717a226445e989b7101e374c5808045060a2e8c3ff815d19e23244203853d00d6204c5388a7513460e744ad8c7e80d72f5c5e8815f178e34641c18701150e2a141ce406580722e9c0078049000e28dc07980a317a501867bf8bcf1a3e22941d683a9162e03f47e78cf080733d2477f8663001e38d416785c71cea15e42cd8e4b00921c946f3847710e22e4c54f8061067a15845e9858b053207345ec8007146e16ec5eb8641060a2f6c35883eb0072003c024872517b6001c51b8bd30c820c140798299039a2f445958b3d17a6162c5ec807f0dbe31fc3ed8d60807300e404a807f1e260f24132868111ae0f84136840101422afa01cc58b1efe34441d683a91eb63d8450e83a703b60d2c26b81e3194e3f3c01c4049801e01240038065175a01ac3d18bd3001a2f5c6e78a37145e01ba039ca2901c501be5eb899f039a0f6c2ce827319a90196007806b001a2f5c032858d035101960358bd7001e003429f8007146e05045788bd309820192035cbd9001e01240068007146e2f445ed806b17a6361c4078dd3136e2c0454b858d060a0ffc4818cbf033a081a035c00f0092001c0358bad195101ae2c58bd7001e003417b81cd012d019617b83db00f10126024800f000e28dc3208cc117a50126007800700921e8c2c58305001a01bc0078049000e1e8c2c5800d060a2f6c0e38bd117b201942c581c717ed019614d8c3104820e0c36f87db113e0524203887b15762194481875a80932f4c66040158bbe3792007c58b002a003c5d68bdb17a222d460b804917b1018e09480b90a02110a026c3ff01dd01060a8891f02b6197201ac99117a5003e2c5800f17ae3394182837507b604cc01a8a61008201d44804035801e0dd42c5801517b62f5c1ed8ce50d020afc6b185eb060a220c03d82fd02660b645e8880b006a04bc5c28767011216840d3817c806b2f5c2c5801517b6003c67283750d020afc6b1830507b60bf409982d917a201245d387f7006a00545eb858b17b6003c672830506ea0f6c34082bf1ac617ac017807b05fa04cc16c8bd1101620045d384f51106022437387390a4a03a2024cd491aca1732020c01517ae162c5ed800f19ca0dd434082bf1ac617ac24b81eb001e0dd42c5801517b6) (ReplayFast.packedGroup 6 0x235c0788074805715141de401f8c22222a00ac03d00162f4c17682a30c9e17b45ed851103be384c44f82eb06e21304092849917ae2f6c5bc80ff0dce220c0f3898f0826040c261400b80162f5c5f58bdb17a6002c00a8bd703762f6401e80691259006e7e087571402011200ac00b17ae2fac00a800b17ae0bdc00f81df007a2f6c5e98c9d13e222fc45e89e513ee27ac01587a30036002c5e9801513d627dc4f288bd117e27c464e81df17b62e1c6d9837507022f6414d8e13125a065c5e28d551002188443a804d1352291c61e401b805e386c14d81c91c260e044968197178a3554400835b10ea2a04055810b009a1d0c00d85ed0816291c39b83bd14ce018c31d402f97ae2f6420b83750a76315c1c6880d0f5900ae5eb800b03920e041bf8c4e802b2f5c0058beb17ae002c17b803d17a62f6c01b8bd9036a00ac4968015178237bc5d68e1b09822bec0398545077a00bc5ed8953170e2dbc64a8aa3015a13bc055840f061100be01c8407138a27246bc86d7108e1794017403997b62f644a980f68037046c08b8bd705ee0f8c2a283510982006c19a402b80162f5c1f181df0832386c02f8d050056060c09f403797ae0f8c17b83d2803f2f6c5bc800b0a3e292c5eb801f17b22d5401b8beb174a22fc02e403797ae292c01c8bdb003e2f6424b803717ad00e616e8bea806f017c2f88d04803f2f5c17b83e307a5006e02587048017077c5ed8883007a2f4c0488bd90016320447e8b850082101c00f801b057e00dc1c1868117ad00de01e8bd317b6220c0488bd9001623f45c28c81080e094c2d182670c6e013c68685eb1a4e118a00fcbdb117217741ec86370b45006e5ed891d18ee2262005cbd30122007c5ec8bdb11063d6c789803d1bce0b4c6fc8dfb0f6a002c18288b50c1618fc7bf8bd71dfe0f2c1c1808d057e00dc035801b001622d4182860b07960afc31f838317b602445ec8883007a2f4c01c811b163e2a4c2f4893d0546247c0ea8089160a35e4496403997b62e1c048800b116a0c1430583cb057e18fc1c18bd9080e116c055829b015a17ec01c8bd30c6617740cb892c8073099c0028e150bda24c434885c280372adc39988af080e271400d89870a322a4c2f4893d16022c1456d87c105463f046bc863b1afe39d413885550aae320c2bc80490aee3f3c01c4037801618fc1bf8381189d006e20389c5011d002e5eb8eff17b602445ec86b11eb63d2401e8bd31bce0b4c6fc8dfb0f6a002c36e8d7f1a421f4c1c88769140201945138f7f007626dc7e0833711060a6c038801f1e262f3c03e801b022e0c6c5498ad11a3e2a9c067401b80fa00f45e98de705a637e46fd87b50dba2f6c6bf8d210fa63c4c5e78091003e019401d8a27057e1a041c189b707c60f2c42d842100f62f643588f5b1e92002c1c8876914023dfc7e08337053623fc7258883080e168c05581e11f9e24b401b801b0c6603942d088251ad501f601e8bd31bce0b4c6fc8dfb0f6a1b745ed8d7f1a421f4c7898091003e019401d8a27057e1a041c189b707c60f2c42d842100f62f643588f5b1e92002c1c8876914023f040358e4b00122ba42cd807d163e1fdc496407d884214bc14d8bdb0d62220c7ad84070b4602ac4ea802d03c204143298fcf05fe07fc31d855506cd01ee5c3847a80cb2f5c0488bd917b6220c6e58407123a17ac5e9801f00ca2f6c441891d0bd617b46e58b871b660e0c3a380ab015a138c70a8bbd0772001416682670c6616843d4868e80cb067c1c183d9178e1bb4365401f97b22f6c441803d14962de4235806519021bc433b807d11322e3400f8b95173a3374133406597b211ac01e8bdb00ca0c1445a860b0c7e0f3c28982bf05361164285863b0f8501965ec8bdb092e2de45258883010601ec15f829b00e22f5c296829b08d62f6c1f180a50d020f3c32185090a36144c42d808100ca110c055831f0ab6324a048cbdb17a60f7c1ba8b8114c6020c042cbd717b602141ba83df03ba04043c880bd0265020e5ed8883123a17ac2888b790105023e2f48089123d00ee15f8a270075022608b878a810712640cf407b92d21de202fc05f0f6501e65e98de7133901de6be84c2802b198432f89fd002901d66b580e480df099c44d818680d70fcc25d857b04fd01a64a98bad105a1d8c41c865f0cc222b447e866f017628cc532839680cb097c04382348043242401084c10a890126725800910fd011619b801b9f820b1400d4041916a06d40db8121144e254c5c287710de2222c07b8143003e088201ccf49153e00e40eb81e880733d2454f88d71e922f6445286ab056216e201bcfc1130e15a40fa401f905613b2004c77d1bf62f4c6f386dd1a4229ba000c00100320004004401997ae003c2c4801917a62114007858900322f5c0dd80368033003c0ba808e802709cc0ba826a8013003c5ed858917b2254c5e88a0513c22f4c40e81790a7a00240078bdb0b1203345ec8953149600e45d289a0801303041bf83811296305c252400180320004004801280332f5c0cc800e8013003c4f0800880272f64007858f17ae0c040e38bdb17a2220c14d8c83002614f46788419019a03044ae857106fe0e044a58263019619542ae865905aa17740c0401397a2003c4f08bd3103a163c0e3829b17b218ac5eb830117b6007c29e84a90b22106406085550a9e))) (q (q (ReplayFast.packedGroup 6 0x110a00fcbdb0b1600241bf83810026278c5e989510a7a14cc1dd83e30706074c13a80410162009c0128b1b0be6001400ecbdb144e220c4d788af00cd002e13a858b0f9a0074005837f0702002413a853d0082015449a401d801600644eb853c80330dfc1c080131296162c1f189e317a62f6c1ba8bd90012074c13a8509042a02c409d8081081624cc6c4827d004a0f2c58d80e10be603b400280c308c61b7c26084f90e062d144b0882305c1002e2c581d300160064579800b00260dfc1c089e31296111400e837517b2002c14b8bdb00260dfc1c089e317a625440e980191902101c1f183830b160c1445a83cb057e0e2c48886f10e6100765e98b01177d00662ab8774801709d42c587cd06fe0e04009894b001624cc040830307720c14004809307c6278c5e98bdb06ea2f641c181d304ea162c12d80190a122e9c36084eb125e16d434f894d09822c145a28b2d03f2010c30282d5013e1b7c33c80d71af2200200cc01304b60dfc1c0895113c62f4c5ed837517b20e0c00c882d11ca3204203801d170a324a00ec0ab0c6a16cc07d401987020dfc2ab89d703fa052a005c53d06fe0e04009894b0b16278c5e9829b08c6002c2cc89d680170dfc1c0801312a2252c2c5800904ea074c4f18bd307c6024c14d846300320ffc1fd8401057e026c5ed837517b20e0c03585070a260f3400f800302061814348803306d201443088ac90062130430082d5003a0d7c10d800b047a10ec5f386f3055a11a427788931422188a018cba709f235bc52c8b451a76062200fc58b06fe0e04009829b08c6252c0498507098613045d38758803b20b4472803b113100665ed837517b20f2c5d6853d13ae16644848c17098201da009c58b0c8d00465e8800f17b60004003858703a601145ec801f0706016c008800d0032102c00e8031002605c457282a30de61ce45dc87311576054c120814880630044018800717a2361c5ed800f0b0e0074000800d003e0e0400c842d00b60e0c0228bd915ca090463581490a8214cc1654031803e003c2c3804900320dfc6c9401d80b62f6c0038a37185900660008011001a016c00f8383009201140078587000e2f5c5e8827d00ae00fc0188bd31a32123400e804f003100765e98adf00b100665ec8241000e2f6c5e884070292176408f887b0c3e32fc41d81ef170a0a6c00c4011801e161c0e98bd1009226445e9801d17b601145ec801f06fe0e040628883053e016c1c1800717ae0c1456f8ae50fe632440088d9d00a6119468c87010d9217742ae85ad02c205741f2840700320afc6504011801e161c0e9801f06fe0e040628ae717b6001c0228bd90fe622e4436830517ae2f4402a8c8300920a7c341826d04ee004402581d30929012e5f3804a80b7007c1c0837f009201145ec800f0b0e074c0038bdb17ae0c14211805b00222b9c45a88b90fe603140d7829f190621b4341849304f1016e0078587009200045eb800d06a9012e2c384010aaa387a00fc00f0b0e01145ec80490096074c06a800717b62b9c3f988b910da007a025c04f00962f4c0038045001e161c000800d1b2e27c44fa8bd1060a01240e98bdb003e365c5ec858718fe2d444c48c6b17760bb2027c00f0b0e01240e9800717a22784026cbd3003a1f6a025c00f13c10126022800f0002060c0c2817f081600346cb802f001e060c0c2840b000205fc0068d9713e201145ec8175000e2f6c5e88049001e161c5e981d3000e2f443ed86df053501260248b511516085a024c00f0b0e074c0c181850816007a017c117005d011e5ec858718d605242a08d1310f6016c10c4045801e161c5c0404183a2266c128403d9c6a0df4167877d119637ec5e98de70dba3484095403b96fa2f6a01cc0b31c51001e0008006806f2f5c0078166805f2f645ed895317a2281400080070057047408f8148803f003c20c8cfe802f0a9400081cd000e2f6c0078bd1003220cc133801710262a2c2178c98803300040e6800717b620cc1338ce7003d000600c800f11de000200cc00100562f645ed8019092e2f5c00784a90832161c18081d302fe33844b98011092a320c26d82788057003c5eb80190b0e201a00cc00f00562f6c00c8bd9182e2f42015c8ef0001007e5dc881315f100566fd80788013162c004400b85260ad2004c00900160dfc1c0827b1a15002e00581c917ad002e004800b06fe0e044f1827b19c1002e005800904f62f6c00a829719c22d9c0b78173003e10345eb401f82de18fc13d8bad1952294c57684c117ae0f8c023885b01b2305c18c4015801209ec670800902e605bc00a840d17ad0056004827b19c2005431f800b04ba2f6c5ec8a2717b6220c6e5891d06d6254c2538db30776138a00ac00b0c7e002413d8ce1175a05d40b7817304ba333c574400b998600265e9800b001200f447288d30546118a004c1df00160a5c01e8bd317ae0bb432782a30bda384c07f82eb0982002417b802a801300f40058bd3002a077c17682a31c260dc402582eb113e3f0477f8bd7011a379c1698df91bf61ed436e8d7f1a421f4c2b082970c9e17b407f89d11eb62f6c725800911fe047408c856906da3c4c0428bcf17b23d2468f86b103b222941ae85071f9e1f540178bd707c60c0401d8adf003e0cd2017c1ff03b60d2c26b81e318020eb41468f7f1ec21e4c55f8a4d149e) (ReplayFast.packedGroup 5 0xc0028009001e002c6cb8bd70d020004006817f1322074c06a829f17a62f4436f8bd317b6220c15f8001001a003c5eb830117a231fc0088007044e209448e87271602361c5e98d990e06101c36483d9190a0952005c00303a6003c5e8858b001636d45e980130dbe0a6a009c0150006003c0058db517b600144a98009005e2f5c1808bd10b1631fc0e9800719122a5c4198012802b000c005800f1b6a2f4c58080068027011c5a88c6a8017002c0018bdb000a254c004802f001e2f5c1808bd10b1631fc0038013002a2f4c6c3883300362c2c587801914be29741ce8c6b1af20bb200cc01517a6000c00380110031006e001800717a2361c004800f17ae0c04002858b18fe074c5ed81931b322d440234019975a2c0457a40158006003c4f040138006003c057400b8006003c5e8800517b6074c000800d02fe305c06a40098006003c5eb8301000a162c00081bb001a05fc01a40058006074c0078bd7000e00042c58bd9100e06ec006817f132203546a98bd28007002435b8bd7000a000c2c583e3039624b429e81d3071a18bc6f7892f0266336a002cbd707c6002429e81390006072c2c586470602313c0c2842d095202fa001cbd706fe0e04009894b0006022c20580250052141452883e30012074c13a858b00d60cd44968ced19060f2c200835f000a12ec21840058b6a10cc19740038a7a2f6c005858b1106004c1bf838113c62f4c4a8894b06ea2f64299857100062ccc5808141146e1b9c43c86d5125a1fdc3fe87ff0fd60d6c037400380162f6c2c58533000a00745f5888306fe0e04009895107c6278c5e9837517b20e0c00481d304ea009c1f8800307e22f6c441837517b20e0c15f83b907861ccc45789cb0a320a8c4c785ed118601b448f88890d21000e1e5893301020b8c22182571a56000c2038c9301562752002ceff000a2f6c005858b003a2fac441837f0702004c4a8894b0ae23c4c7bf8fcf07c637ec4f18de705a62f4c36e8ded06ea2f643588f5b1e920e0c0048e35011a006c1ba8f491eb62f6c5ec86b10046162c00e8beb1e2602343e08a010016002471a837f0702004c4a88dfb064a278c6f382d317a61b746f688cb1296074c1518af308c6392c3fb87f50fe2166c4388d7f0682005465d80610a26079c00c8dc50c76026200dc519163e166c4e488af04a6324c15f8e4b1afe02ac31983cb053621c401e80150bba24cc65d89b7010e16c400d401d86fe0e04009894b12a2278c5e98bdb06ea2f641c1800903a6162c1dd87a30a7a14cc00f8093004e289c44189af01ee22bc05589c50a32007415185ed08c600b459d8bad0042095a013c039026a)) (q (ReplayFast.packedGroup 3 0xc0400880070c4e27246af802b18e60afc3b0845b0156066c4bd8a1f02f61ffc6964019800600240008015001a00da00ac003001e00241bf83811296162c5e8801317a61234005838306ea00440038bdb000a074c5eb82410536097c015801b06aa162c00181d3000a0024007837f0702252c00580130536097c1208bd107060dd40038bdb002a106400c401b97a6089c37686e70aba101c2ec861f04aa26fc3918df280332f4c2998b010a82064a00acbd3000e2f6c5e88b011a52084a009c003001e2782005c003001e00241bf83811296001c0e98bd10b16002c0018007001e2f446c389e0801736d402640098b16) (ReplayFast.packedGroup 2 0x18bdb000e002c00c80051066000451f83948003000c0008015001a00241bf838106ea0e0c005801300320014003883317b6220c5e98bd1146e2c0461d8c91002d00160018001002a00340e9800900fe2f6c4418013001e0dfc1c0894b0b162f445e9848d00160e0c1ba800517ae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4880000090000000840040000000000800200840000008a0000084000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4880000090000000840040000000000800200840000008a0000084000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4880000090000000840040000000000800200840000008a0000084000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 31, 53, 55, 59, 86, 91, 101, 115, 158, 170, 175, 204, 207, 231, 235, 238] 0x4880000090000000840040000000000800200840000008a0000084000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 85 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 119 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 54) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 54 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
