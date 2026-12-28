import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x202304588a1)) (.fork (leaf 0x1c61ac32863) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x16e27c4b893) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xea1cc32835) (leaf 0x12b826))) (.fork (.fork (leaf 0xb212423809) (leaf 0x6a054)) (.fork (leaf 0x17a2b4558a5) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1a23344684d)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f23d4798d5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x13623c45883) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1a233c2884f)) (.fork (leaf 0x16a2cc52835) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ce19c31847) (leaf 0x120810))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e23bc738cf)) (.fork (leaf 0x13a26c4a81d) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfa1ec3983b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1a233c64851)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023e46c8b9)) (.fork (leaf 0x16a2b4528a3) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1d239462865)) (.fork (leaf 0x14224446889) (leaf 0x11462126a))) (.fork (.fork (leaf 0x109159) (leaf 0x1622bc568ab)) (leaf 0x1f22e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ca354648c5)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1f23a473869)) (.fork (leaf 0x1722844c889) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1f23646b899)) (.fork (leaf 0xfe1dc39867) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xba13425845) (leaf 0x15222414809)) (.fork (leaf 0x17e2c45782f) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x19e31c4784f)) (.fork (leaf 0xe21b43284d) (leaf 0x12681c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1822844e899) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e6394718c3)) (.fork (leaf 0x15a2744680d) (leaf 0x134838))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17e2dc4b837) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x19e3346588b)) (.fork (leaf 0x1d21a432849) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1f63d479873)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1c23746a89d)) (.fork (leaf 0x2022043f871) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1622b41882d)) (.fork (leaf 0x1822c456891) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b235462895)) (.fork (leaf 0x1e61cc31853) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1de3a473867)) (.fork (leaf 0x16a2744a893) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x10aa13) (leaf 0xb0d5a2b2)) (leaf 0x1822fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 0 2 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x19a324628c3)) (.fork (leaf 0xe61ac31843) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1d239c728c9)) (.fork (leaf 0x110197) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfa1d432835) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1a233c4784f)) (.fork (leaf 0xfa1b435865) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1822844f899) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x2023846e8d1)) (.fork (leaf 0x15a2744688b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x2023c440871)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1b232462889)) (.fork (leaf 0xd219c32849) (leaf 0x121892))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1ba2844e81d) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x104a07) (leaf 0x130830))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xea1941a825)) (.fork (leaf 0x1622bc54831) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1c234466891)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x110a1f)) (.fork (leaf 0x1ca2b452825) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x16625449883) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1de39c678c7)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x19e324638c3)) (.fork (leaf 0xde1a433847) (leaf 0x11f80e))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1b62744d893) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f63746d8cb)) (.fork (leaf 0x1021e43b839) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xda17426845) (leaf 0x7a0d40e815)) (.fork (leaf 0x1de2bc5582f) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfe1bc35867) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x14e29451883) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1ea39471865)) (.fork (leaf 0x19e27c4788b) (leaf 0x11161b434))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1da3346584d)) (.fork (leaf 0xf61b43582b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x15224444809) (leaf 0x106605262))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1722dc1c837)) (.fork (leaf 0x1e62d459893) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12a824))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x85)) (.fork (leaf 0x1d22a452889) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1ce38c63867)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xb4d62234)) (leaf 0x10d1bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 1 3 (by decide))⟩,(bitC h 30 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1c631461883)) (.fork (leaf 0xd619c31843) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xf21d432855) (leaf 0xf15db256))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2102202402803004)) (.fork (leaf 0x1da2c45688d) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1da3746684d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x14227c4e891) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1962ac45883) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xda1ac32863)) (.fork (leaf 0x1ea2e45a835) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1a232463889)) (.fork (leaf 0x1ce1bc33827) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1422744a81d) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfe1ec3583b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x14227c1081f)) (.fork (leaf 0x1822c4578ad) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1e234467851)) (.fork (leaf 0x1021c437831) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x106131) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1a228448889) (leaf 0x11562326a))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x1ba354668c5)) (leaf 0x1822e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 2 (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13e2744d893) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1dc33837) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x13a2340e80d)) (.fork (leaf 0x15e2ac5388f) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1da1b42682d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1c22844e891) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1e639c718a3)) (.fork (leaf 0x15e27c4888f) (leaf 0x110619430))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x17e2dc4f897)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1b633c6588b)) (.fork (leaf 0xde1b435863) (leaf 0xd259d338))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x17e2844f897) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ba3544e85d)) (.fork (leaf 0x14624c41803) (leaf 0x1318b2))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x7e0ec1b833)) (.fork (leaf 0x16e2d4598a3) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ba35462855)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023f460881)) (.fork (leaf 0x1622a453889) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d239c63867)) (.fork (leaf 0x1aa2744c895) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xb2d5e2ba)) (leaf 0x17e2dc5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(prev h 0 6 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ca1d436865) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1b22644b889) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1ea1d432835) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x14620c11803)) (.fork (leaf 0x17e2c4578a7) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1de33c6584f)) (.fork (leaf 0xfa1b43584d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1c22844f891) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1e639c728e3)) (.fork (leaf 0x15a2744888d) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17e2dc59897) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d236464889)) (.fork (leaf 0x1d21c434865) (leaf 0xced96242))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x2023c4748d1)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1021fc3b83f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xda1ac1682b)) (.fork (leaf 0x1e22c457831) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xee1cc31853) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1d239c718a7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11862926c))) (.fork (.fork (leaf 0x10315d) (leaf 0x1be36c678cb)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 1 (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1ce1a433827) (leaf 0xc758723e))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1b627c4d81b) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f637c6d89b)) (.fork (leaf 0x1021e434839) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1a233c66891)) (.fork (leaf 0xfe1bc3582f) (leaf 0x12789e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1662ac51883) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1da3a4728c5)) (.fork (leaf 0x12223c46889) (leaf 0x1358ba))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1ea3945a8a5)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1a23346284d)) (.fork (leaf 0xf61ac3184b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1922a444809) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xc214426811) (leaf 0xea1942a845)) (.fork (leaf 0x10f1b3) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1be3646b8c7)) (.fork (leaf 0xf21d439835) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xce12423843) (leaf 0x4f01e)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x1de39c53867)) (.fork (leaf 0x1ae2644b893) (leaf 0x139842))) (.fork (.fork (leaf 0xce19431823) (leaf 0xb6d66234)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 1 7 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x18e31461883)) (.fork (leaf 0xe619431823) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xea1cc2a835) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xb212422809) (leaf 0x7506a)) (.fork (leaf 0x17a2c4568a5) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1da3346284d)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1be35c6789f)) (.fork (leaf 0x19623c45883) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe615429813) (leaf 0x20238440861)) (.fork (leaf 0x1ea2d459835) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ae33c63847)) (.fork (leaf 0xee1bc33847) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e23bc678af)) (.fork (leaf 0x17a2744d81d) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xfe1ec3986b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x13e26c0f81b)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1c234467851)) (.fork (leaf 0x1021c437869) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x10613f) (leaf 0x1fa3ec798db)) (.fork (leaf 0x15a29451825) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ea3b472865)) (.fork (leaf 0x1a224446889) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1ea3cc5a8b3)) (leaf 0x1722dc4c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ca33462845)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1d239c54869)) (.fork (leaf 0x1b22e44c889) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1c23646a899)) (.fork (leaf 0xee1cc33837) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1622bc4782f) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xda1942682d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1422744c821) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e639471863)) (.fork (leaf 0x15e2444788b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x17a2d44e895)) (.fork (leaf 0x16e29c4b837) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1b63346588b)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x1f63dc798b3)) (.fork (leaf 0x14227c4d897) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ba3546689d)) (.fork (leaf 0x14622c41803) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x720dc1a833)) (.fork (leaf 0x1e22c456891) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ea3646a855)) (.fork (leaf 0x1e61cc29833) (leaf 0x1298a2))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ce2bc53827) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ee3a473867)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xb1d5c2b6)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(prev h 0 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ca324628c3)) (.fork (leaf 0x1c61cc35863) (leaf 0x11d88a))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1d239c72869)) (.fork (leaf 0x1422644b889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b235c6a899)) (.fork (leaf 0xea1942a835) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x11620c05803)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x19e32c6384f)) (.fork (leaf 0xda1ac3282d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x14227c4c821) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x2023846c8a1)) (.fork (leaf 0x13a2344580d) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x2023f44087d)) (.fork (leaf 0x17e2e45b837) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b234464889)) (.fork (leaf 0x1d21a433865) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x2023c4778d1)) (.fork (leaf 0x17a2744a81d) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xee19c1b827)) (.fork (leaf 0x1e22c457891) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0x1e61d439863) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xc611421803) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x16625c49883) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x1a233c668cb)) (leaf 0x1822f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ce324638c3)) (.fork (leaf 0x1ce1bc34867) (leaf 0xc658523e))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1da3946686d)) (.fork (leaf 0x1b627c4d893) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x1021e43a859) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x13a2540e815)) (.fork (leaf 0x17e2bc5382f) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1c2344678cd)) (.fork (leaf 0xde1ac3382f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1c629451883) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ca38c52865)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1822e45b8b5) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ba344668c5)) (.fork (leaf 0xde1ac3182b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1be2fc4f897) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x15226444809) (leaf 0x107607262))) (.fork (.fork (leaf 0xe214426849) (leaf 0xba15426845)) (.fork (leaf 0x1e62dc59893) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf21d439865) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x87)) (.fork (leaf 0x1d22c454889) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ee3bc73867)) (.fork (leaf 0x13e2644b893) (leaf 0x11f637270))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xb5d64234)) (leaf 0x1171bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 1 5 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1c632c61883)) (.fork (leaf 0xe619c31843) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1e23a4738e5)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf21d42a835) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2402803004003004)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1de344678cb)) (.fork (leaf 0xe21b43584d) (leaf 0x12589a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1c22844f89d) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x116a2b)) (.fork (leaf 0x15a2444688b) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xee1cc33863)) (.fork (leaf 0x1ea2d452835) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1d232463889)) (.fork (leaf 0xe21a433865) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1de39c6786f)) (.fork (leaf 0x1422744681d) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1f61ec3983b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xda19416825)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1c2344668c9)) (.fork (leaf 0x1021c434831) (leaf 0x128820))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x10ea1b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x340580a012223846010) (leaf 0x13683c))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1ea3946a8c5)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x10e1c5)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xc4581300))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1b627c4e89b) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1be3746d8cb)) (.fork (leaf 0x106a0b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1de2fc578ab) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe21bc3584f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1822844e821) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1da394718c5)) (.fork (leaf 0x19e2bc4888f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1a23346584d)) (.fork (leaf 0xf61b435863) (leaf 0x123816))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1f63cc71873)) (.fork (leaf 0x1be2fc5089f) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x18628c41803) (leaf 0x105e04262))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xf61cc1d833)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xeadce252))) (.fork (.fork (leaf 0xca15424845) (leaf 0x2023c460881)) (.fork (leaf 0x1d22a453889) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1de39c71867)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x11a804)) (leaf 0x1fe2fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1aa334648c5)) (.fork (leaf 0x1ca1d432845) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1722644a889) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f23646b8c9)) (.fork (leaf 0xf21dc39837) (leaf 0x12d82a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x12222408809)) (.fork (leaf 0x1622bc5382f) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1be33c6388f)) (.fork (leaf 0xda1ac2682d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1822844f821) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ce394718a3)) (.fork (leaf 0x19a2b44888d) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1da3345688d)) (.fork (leaf 0x1ee2dc59897) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x19e334658c3)) (.fork (leaf 0xf21a432829) (leaf 0x122814))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1fa3746d89d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xde1ac1782b)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ba3646a895)) (.fork (leaf 0x1e61dc39853) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x16a2644a893) (leaf 0x13783e))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x1ea3cc728e3)) (leaf 0x1fa2f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1ce1bc33863) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x10e1ed)) (.fork (leaf 0x13a26c4a88d) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x4207c0e81b)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1c2344678c9)) (.fork (leaf 0x1de1bc3584f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ee39c5b877)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ea3a472865)) (.fork (leaf 0x16224447889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1de39c578a7)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ba3446684d)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x124818))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x13623445883) (leaf 0x10960b414))) (.fork (.fork (leaf 0xe214426811) (leaf 0xda1ac2684b)) (.fork (leaf 0x1722d459835) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b235c63897)) (.fork (leaf 0xfa1d439835) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x5b036)) (.fork (leaf 0x15e2b45588b) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ce31c53867)) (.fork (leaf 0x1ae27c4c897) (leaf 0x12163b272))) (.fork (.fork (leaf 0xd619431843) (leaf 0xb7d68236)) (leaf 0x2023045e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 2 2 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe619431843) (leaf 0xb956b236))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ae27c4b893) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1ea1d439865) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xa212422809) (leaf 0x72064)) (.fork (leaf 0x1da2b45588d) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ba3346284d)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f23d4798b5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x15623c45883) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xe615429843) (leaf 0xea1cc2a853)) (.fork (leaf 0x16a2cc4a835) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1ce19c31827) (leaf 0x120890))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e23bc738af)) (.fork (leaf 0x13a26c4681d) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfa1ec3583b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1c234467891)) (.fork (leaf 0x10616f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d239452865)) (.fork (leaf 0x16224446889) (leaf 0x114621440))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x1722dc5a8b3)) (leaf 0x1722dc54839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ca354668c5)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11e88c))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1d239c64869)) (.fork (leaf 0x1b22844c889) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1b235c4c859)) (.fork (leaf 0xfe1dc39837) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x19222424809)) (.fork (leaf 0x1de2c45788f) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1be33c4784f)) (.fork (leaf 0xfa1b43284d) (leaf 0x12689c))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1c22844e899) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e6394718a3)) (.fork (leaf 0x13e2444788b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1de33c5788f)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1b6334658c3)) (.fork (leaf 0x1d21a432829) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ea3cc59873)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1c23746689d)) (.fork (leaf 0x12622c41803) (leaf 0x103e00260))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822c456831) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1b235462855)) (.fork (leaf 0x1e61cc31833) (leaf 0x129822))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1aa2744a893) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x10c15f) (leaf 0xb155b2b4)) (leaf 0x1822fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(prev h 0 3 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1aa324628c3)) (.fork (leaf 0xe61ac31823) (leaf 0x11d80a))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1d239c728a9)) (.fork (leaf 0x13225c4a889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfa1d42a835) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x19e32c6388f)) (.fork (leaf 0xda1ac3284d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1c22844f899) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x2023846e8a1)) (.fork (leaf 0x19a2744688b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x2023e440879)) (.fork (leaf 0x1722dc59837) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1d232462889)) (.fork (leaf 0xd219c32829) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1de33c5786f)) (.fork (leaf 0x13a2544681d) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1021f43683d) (leaf 0x1308b0))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822c457831) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1e234466891)) (.fork (leaf 0x1e61dc3a873) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1181fb)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x13625c49883) (leaf 0x11762726c))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1ee39c6b8c7)) (leaf 0x1822f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 91 [92, 89, 27] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(bitC h 60 1 5 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ae324638c3)) (.fork (leaf 0xde1a433827) (leaf 0x11f88e))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1da394668ad)) (.fork (leaf 0x1b62744d88b) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1f63746d89b)) (.fork (leaf 0x1021e43a869) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xba1540e815)) (.fork (leaf 0x17e2bc5388f) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1a233c668c9)) (.fork (leaf 0xde1ac3384f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16629451883) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ca38c62865)) (.fork (leaf 0x19e2bc4788b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1be36c4f89b)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x19a32c4684d)) (.fork (leaf 0xf61bc35863) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x17e27c4d897) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x19224444809) (leaf 0x106e06262))) (.fork (.fork (leaf 0xc214426849) (leaf 0x20230440841)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x7)) (.fork (leaf 0x1722c454889) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1ce38c53867)) (.fork (leaf 0x10f195) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xb5563234)) (leaf 0x1101bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 1 4 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x19631c61883)) (.fork (leaf 0xd619c31823) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xf21d432835) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xd214424809) (leaf 0x610a212422843084)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xe21b435865) (leaf 0x12581a))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1822844f89d) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1be33c4f85f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x133836))) (.fork (.fork (leaf 0xba15429815) (leaf 0xde1ac33863)) (.fork (leaf 0x1ea2f45a835) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b232463889)) (.fork (leaf 0x1ce1dc33847) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1de39c678af)) (.fork (leaf 0x1ba2844e88d) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf61cc3583b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xde14427847) (leaf 0x7a0d416825)) (.fork (leaf 0x1622bc56891) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1a233c48851)) (.fork (leaf 0x1021c434851) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x3f43f87e0fb1e43a85d07a)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1a22c448889) (leaf 0x115623444))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1da394668c5)) (leaf 0x1f22e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(low h 125 [126, 127, 121, 117, 93, 61] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x388390660c818a30842044)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1f23a4728c9)) (.fork (leaf 0x13e2744d88b) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1b23544c859)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x12e82c))) (.fork (.fork (leaf 0xda14426845) (leaf 0xda1341680d)) (.fork (leaf 0x15e2ac5382f) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xe21bc35867) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x14227448821) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x19e27c4888f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1be35c4f897)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1b633c6584b)) (.fork (leaf 0xf61bc3686b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1f63cc718b3)) (.fork (leaf 0x14227c4781f) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x18624c41803) (leaf 0x105603262))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xee1cc1b833)) (.fork (leaf 0x16e2d459893) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ea3746a855)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023e460881)) (.fork (leaf 0x1722a453889) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239c53867)) (.fork (leaf 0x1aa2d44c895) (leaf 0x138840))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xb355f2bc)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 0 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ca1b432825) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e23a473869)) (.fork (leaf 0x1422644a889) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1c23646b899)) (.fork (leaf 0xf21dc39867) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x18620c21803)) (.fork (leaf 0x1622bc5388f) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x19e32c4784f)) (.fork (leaf 0xfa1b43582d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14227c48821) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ce394718c3)) (.fork (leaf 0x19a2744888d) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1ba3344e88d)) (.fork (leaf 0x16e2cc53837) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xf21a432849) (leaf 0xcf597242))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023c4688b1)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1021fc3783f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1822c4568a9) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1e61dc39863) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1d239c71867)) (.fork (leaf 0x13a2644a893) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x1d239c728e3)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ce35c648c7)) (.fork (leaf 0xee1bc33863) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3d83f0780ed1d43906606c)) (.fork (leaf 0x1422744d895) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1f636c6589b)) (.fork (leaf 0x1021e42c839) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x13e25c0f817)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1a233c66851)) (.fork (leaf 0xde1ac2782f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1c62cc51883) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1da3a472865)) (.fork (leaf 0x14224447889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x17e2dc578a7)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1da374688cd)) (.fork (leaf 0xd618c2582b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1be36c6b85f)) (.fork (leaf 0x11e23445883) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xa213c2684b)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1be3646b897)) (.fork (leaf 0xfa1d439855) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x5602c)) (.fork (leaf 0x15e2b4558a3) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ee39c53867)) (.fork (leaf 0x16e27c4c897) (leaf 0x1398c2))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x11b806)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 118 [117, 120, 114, 126, 102, 54] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x19631461883)) (.fork (leaf 0xe61ac33863) (leaf 0xba56d236))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1ea1d439835) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xd212422809) (leaf 0x79072)) (.fork (leaf 0x1622b45288d) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x19a3144684d)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x14227c4e899) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1be35c6785f)) (.fork (leaf 0x15626c45883) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xb215429845) (leaf 0xd219c32863)) (.fork (leaf 0x1ea2e45a895) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x19231c62889)) (.fork (leaf 0x1ce1dc37867) (leaf 0xca58d240))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ba2844e895) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfe1ec3983b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1422741081d)) (.fork (leaf 0x1622bc568a9) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1e234467891)) (.fork (leaf 0x1021c437851) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x10a13f) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1da39462865)) (.fork (leaf 0x16228448889) (leaf 0x114e22442))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x1ee3cc5b8b3)) (leaf 0x1822e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ca35462845)) (.fork (leaf 0x390360680ca18822024) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1e23a4728c9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b235464859)) (.fork (leaf 0x1ee1dc39837) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xba1340e80d)) (.fork (leaf 0x17e2bc558a7) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfa1b42682d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1822844e891) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1e639c718c3)) (.fork (leaf 0x19e2444788b) (leaf 0x110619268))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ba3544e895)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1b633c658c3)) (.fork (leaf 0x105169) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1f63dc79873)) (.fork (leaf 0x14227c4b88f) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1fa3746a89d)) (.fork (leaf 0x18622c41803) (leaf 0x131832))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1622b448831) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ba35462895)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xca15422843) (leaf 0x2023fc60881)) (.fork (leaf 0x15229c52889) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1d239c638a7)) (.fork (leaf 0x16a2744c895) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xb255d2b8)) (leaf 0x1fe2fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(bitC h 51 0 2 (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 0 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1aa334628c3)) (.fork (leaf 0xd219431825) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1722644b889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1b235c6a859)) (.fork (leaf 0x1ea1d432855) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xd613425843) (leaf 0x12620c09803)) (.fork (leaf 0x1622bc558a7) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1de33c6588f)) (.fork (leaf 0x1da1b435865) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1822844f891) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19a2b44688b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x2023fc4087f)) (.fork (leaf 0x1722dc4b837) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1d234464889)) (.fork (leaf 0xe21a432849) (leaf 0xce595242))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x2023c4768e9)) (.fork (leaf 0x1ba2744681d) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1021fc3b86f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1622bc48831) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x10e1d1)) (.fork (leaf 0x1e61d439853) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x2023f47d8bd)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1d239c718c7)) (.fork (leaf 0x16626c49883) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0x1ba36c668cb)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1ce1dc34867) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1da3945686d)) (.fork (leaf 0x1b627c4d88b) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1be36c6589b)) (.fork (leaf 0x1021e434859) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xea1541a815)) (.fork (leaf 0x15e29c4782f) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e2344678cd)) (.fork (leaf 0xfe1bc3584f) (leaf 0x12781e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16629c51883) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13583a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1da394568a5)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1da344668c5)) (.fork (leaf 0xf61bc3584b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x19226444809) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xda19426845)) (.fork (leaf 0x3643c85d0b616628849032) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf21d439855) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x4e01c)) (.fork (leaf 0x1d22e454889) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1de39c63867)) (.fork (leaf 0x16e2644b893) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xce19431843) (leaf 0xb6565234)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 89 [91, 93, 81, 73, 121, 25] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 1 6 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe619c31823) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1f23a4738e5)) (.fork (leaf 0x10d197) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfa1d432855) (leaf 0x12c828))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x640a813024043084)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1a233c6584f)) (.fork (leaf 0xe21b43582d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1ea3cc72875)) (.fork (leaf 0x14227c4e821) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x2023846e8d9)) (.fork (leaf 0x19a2444688b) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xf61cc35863)) (.fork (leaf 0x1ea2d44a835) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1a232462889)) (.fork (leaf 0xf21a433865) (leaf 0x121812))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1de39c5786f)) (.fork (leaf 0x17a2844e81d) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1c23746d89d)) (.fork (leaf 0x1f61ec3583b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x15a29416825)) (.fork (leaf 0x1622bc56831) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1e2344668c9)) (.fork (leaf 0x1021c428831) (leaf 0x1288a0))) (.fork (.fork (leaf 0x10210418821) (leaf 0x10f1fb)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x12e25449883) (leaf 0x1368bc))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1be35c678c7)) (leaf 0x1f22e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1151c5)) (.fork (leaf 0xee1bc34867) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1e23b4668ad)) (.fork (leaf 0x13e2744d81b) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1f637c6e8db)) (.fork (leaf 0x10c177) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17e2bc5582f) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe21bc3582f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1c22844e821) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1da39471865)) (.fork (leaf 0x15e27c4788b) (leaf 0x11161b268))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x14227c4e89b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ba3346584d)) (.fork (leaf 0xda1ac3182b) (leaf 0x123896))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1f63cc59873)) (.fork (leaf 0x17e2844f81f) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c237c6d89f)) (.fork (leaf 0x13224444809) (leaf 0x105e04406))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1722d41c835)) (.fork (leaf 0x1e62d4598a3) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xca15426845) (leaf 0x5)) (.fork (leaf 0x1622a452889) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ee39c71867)) (.fork (leaf 0x1aa2744a815) (leaf 0x11de34270))) (.fork (.fork (leaf 0x10218428821) (leaf 0xb4561234)) (leaf 0x37c3f8600bf1742d84f03e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 1 2 (by decide))⟩,(low h 95 [96, 93, 91, 79, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ca19422825) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1b22644a889) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b235c64859)) (.fork (leaf 0xf21dc33837) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1322240c809)) (.fork (leaf 0x1de2fc588af) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1de33c6384f)) (.fork (leaf 0x1da1b43584d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ea3545a875)) (.fork (leaf 0x1c22844f821) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ce39471863)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x16e2cc4b837) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b633c668cb)) (.fork (leaf 0x1d21e434865) (leaf 0x122894))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1f63d4798e3)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1ba36c4e85d)) (.fork (leaf 0x2022043f879) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1622b454831) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ba3646a855)) (.fork (leaf 0x1e61ec39853) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1aa2644a893) (leaf 0x1378be))) (.fork (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0x1ee3cc738e3)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1ce1dc33863) (leaf 0xc8589310))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1161ed)) (.fork (leaf 0x17a2744d895) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfa1ec3986b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1e2344678c9)) (.fork (leaf 0xfe1bc3384f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ee35c5b877)) (.fork (leaf 0x15a2a4528a3) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1d2394628a5)) (.fork (leaf 0x1a224447889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x2b03603c0600b21582a018) (leaf 0x1ee39c5b8a7)) (leaf 0x1822e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1da3446684d)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x124898))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1be36c6789f)) (.fork (leaf 0x19623445883) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xde1ac2784b)) (.fork (leaf 0x17a2d459835) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ee3646b897)) (.fork (leaf 0xea1cc32855) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x5d03a)) (.fork (leaf 0x15e2b45582b) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xd619431823) (leaf 0xb8569236)) (leaf 0x2023045c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 48, 60, 12, 108] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 90 [89, 94, 26] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 2 3 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2f0439e42d181de049a167c83d11490b1658381d105890b3608b81268597229c5ea88a4859309fc57f426184c22c02162c50109dd0b06135819a84f709ec57f42bf8eea18c42ec42bd92ea251a0a3c14716050a161428afe85630fec200819b160d0abe18a8311023d096e18c825a85572404084890685472bf455887a6853f04b43b786c10d790a663ad876104bd0a5657f829103b20a02145c6df0e7509e60e5828484ef24245e9890684eb2b145448a3915b909ce4548bd1115909be5488a95074509b653a8b0684d7269c4d4812284cf22e4459812684cb197c57b426392d625dc589425f9222097a130c23311e2097e48a812684bb198c57b425b862e047a12ccafd0a4a023c11d42578dbe26a435e42558e8a2ef439f423f953e2a44277423d95fa09145aa8240846f10045814233960223b408788f0844f0e141c1811e844b0da41b78124842f3e947da41818302381210ac1811c0508360c08e00841306046ff4207830237f20a8c1511a3508160a88d188403054468b41ff82a234520fec1511a2505960b28d0c83f3059468541f582ca34220f8c1651a0d079e0b28d0482cf059c67741d382ce33b20e4c16719d5071e0b38ce8838b059c67341c18016337a0dec16f190d06e60b78c84836f05bc64141b582de32020d9c0a918c905a60b48c54836305a4629416b82d6311a0b8c16b1889056e61b817102b630a20d6c17118490576579815c83570bcc58141a7927e2f644a1419b955a210c4ff41998626121a0cbc975127906563a28ba30e85063636c874283131d1c3648712830b1a5c34c8b1280a7014c08f41819bf200046fd4029867e00a41a3416d98ba317c043c5ef010e2c020b3cce3025a33920b2cd010dca340a0b0ccf1169e33ca0accd1d1a3e054e0c086ff15f5054668781331a2103966678ccd19422d1c65140af996e0392005c00b199232dc0a6800b02c605bc66480af18ee321c64c800b02de02a466480af199632bc6588ca119463254642818518e905366458b45191902be65b8c6d167631ba005c189015e05bc644816318f605b4635816918b6054c0a8815902c205940a6800b1f663ec45f5400b80162fe20a6c14d180d05960b28c1082c3058460f415982b230ba0a8c151187d054e0b38c4c815f05bc0b180a902d205ac64e8c9f191a321c63b8c7918de319c62a8c47031a056c0a98c271852308c60b80af1829063661b8c330ce106260b78163015232cc65a8ca1194605d464c8c8718f206166328c5d166a317a0bacca31942322c5a08c8c82e305c46098129182905c60a98c1682df31f40978c7e82c702a40b68c68815305bc0b8816302b6054c61c8c3b1866309c6148c23182e02a460a417182d631220b7c16918ad05b60b6816b02ce312a0b6c16918b105ae6208003188505a6627812b18a1059e0a88163187905460ac8151185905660b08159183905860b28161181d05960b281671f623ebc5f4416780162fda0b2c14d1809058e0a8815b185505460ac8151183505660b08159181905860b081631f5e3eb45f3416380162fd20b0c14d1805056e0a88153183105460ac8151181505660ac815b1f5a3eac5f2415b80162fca0acc14d1801054e0a88c0902a605647d48fa717c105660058bee82a705345fe415182a2054c7d58fa917c5054e0058bf082a32ffc0a6caf317f5002e5778bec801300245cb800a829700245ca800a829300245c9800a828b00245c8800a827f00245c2800a800f00245b9800a800b00145918006826700145908006825f001458f80068007001458e80068003000458d8002825b000458c80028257000458b80028253000458a8002824f2bd45788b0e824b2bcc5778b0c82472bc457a8b0a823f2bbc5798b0882372b8c005411995aa002a08bc859000d045642b800682272154003411190a6001a087c851000d042e42680068213212c00341079092001a082c847000d040e40680028203202c00140ff900e000a07ec801001503ee37b800681f31bd400340f78dda001a079c6eb000d03c6374800681df188c00340ed8c42001a074c61b000d039e30c800681c7185c00340df8c2a001a06ec5d50005036e2e4800681ab171c00340d38b8a001a068c5c1000d033e2df8006819b16f400340cb8b76001a062c5b9000d030e2c38002817f160c00140b98afe000a057c57d000502a62bd8002814f001c2bc8004814b001c2bb80048147001c2ba80048143001c2b98004813f001c2b88004813b001c2b780048137000c2b680008133000c2b58000812f000c2b480008123000c2b380008113000c2b2800080ff000c2b1800080eb131c004407387d20022036c30b000901ae184800480d30c1c002406786060012032c2db0001018e16c800080c30b5c000405f85a6000202ec2cb0011016e0b7800480b305b4002405782d2001202ac1650009014e097800080a302a4002404f814a0012026c0a30009012e0508004808f027c002404581360012021c097000901060368000806b01ac000402f80c60002016c061000900a602d8004804f0164002402580520002011c025000100860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x2bea11dcafd088e112411d42c382ce0b0a13ccaff052209e212bc12d04ad07060e08b0489172bdc32e8ba704b90a0649f8bb3128d068657f827d16b60a020cfcafb033e2d2c0d0429f93520a7a055c12f015512162778b068907139c583447f89e22c1a23ec7af15f911ee3d68afc88f31ea457e44778e2a2bea1d1c3a3160111d6000880e88e7001442d447182961552237c65b15ed11b632c8af688d7197457b415d8dca0572049c60915e6024a16ec00105b911a64788b0088cf000c2e6442388462c0a232c12d02610eae1d58b0088bf04cc37c445d825601ba06bc0d715ed036606c8af688b704a4015442b88562c0a210c4211605109e2138b02885310a45814459833e2bea0d1c1a315f5115e2428b0488a711fc582445189022c12226c12d0d7909061208afc8487090c57e444b890e2c12221c71115f511063858afa887f1c4c57d443b94ea2c1a21cca71160d10de53d8b06886729dc583441b94e62c1a141c4e9160d09fe1408afe83930a0c57f41b784fe2bfa0b5c12b0bb102ce0e480b319ae33646678ccd01ca05ac0598cd7199a333c347416b95ee043465b8cbd194e05ac0a6cc8b0c723232059c41b036e32dc0a681b7196e10cc20d80b302d632a464781b507ca05b40d8817107e206b46108b29184510ce0db8cb708362bdc6518ca7016605aa0a6cca1194e05340b540b3991602cc646443183960d5e15a8286863f3ae41ab8eba833b067457d431d863a0c7c08f442f9aa21d3c6a9442d87fe047a212c12910c216cc2c5418d8e8e063220fc25501e21d2c09343f187e230d20dbc1b719810bde17b8f7a883b0bdc7bc441b836e330a0b6c16d18c10f961f28c70805b00e40168340873f092c124812505d60e7c1a34223843e2d44111405b8282016c11044199cd20dc473544159b421ef46d1440f9d72245c75d4067867e019c1a0440d9bbe059c6ee440b9b5e36c46d08da31b2a2dc46c644099cd222ec73543f78f4e2bf21dbc347164e0d0a15cc2ef07450a8e25a81c1890a2df423e41b996060bbc28a84228367244c4878b1282eb2bfc0bf828f050505be57e86070545059e57f82b915fa1faa0b2caff052e09f20b1c6070cf10586371873a82a305fc13e40c1876e245c58040af96060fec2498422815304a42c5400b82c20fdc0a8816502d233fc0b381b90366002c054816302de337c6668ce1191605d40578c8d1916333c6668c5d18be030431d8af6815f319463c80af191a333c6378664815f321c63a8c85193632bc0578cc4836706cc64a81c101ca32aa0dcc1c101ca06e46578cc7001633821fbc1591a51058669e8d3b07ee34ac0b08d2c87ef05a467d81f9040a074e0ac8d2682d3074c1fb81b7198e05a40dc8cb087ef33740db8cc1196e336c6678b49199906de0b48cad195605d40b5c15b192105a60ad81b3192d056e0db83f7081205a40b583f102b510260b68c6287ef0f9463943f1986216dc61940079bd6001c6f643ef9c4a001471343ed9c6621ac71a43bb9dd625ec774438996063d2c1c48f4c85ef2c0c17b8f7707763dd217bc2f7160d0fae7ca814b1f2d06f67ce80091f3d06e60d98c9b037a0f940b18c76836706e41f5816d03650fae1f28c7482db31740b68af7010a317a0acc15915fd0fa670b88451c310f9e091886712790f96636860918dd0f8e09383df825e04921eec5990e290f6e36c874087ab179c3c843d19e5e116479843c58dca18243d2823a878318a4315812281e31cec078873e877f0e041bb8124848b091457e4199960a12cc0cc43bb8a062c0a1dcc70f15f5054e0a98afe876b19f406f83b38d12049a1cfc247049209340928373073e2c421d8c34700522c0c215842300da015c09243af9086242a1d4c66115ed0e9e59b8220874b092409e822287431434126821e873f12341ba8346873b2c0c24a83fd08450e6605a80b7023d0e5e2098411023d037e33e80df0cf10e561128340872723b458042cd92160b344804391849604921c7c08301ad0e3610e8b3104410e2624b8b04870f2c142428b7f08fd0d9e57f82bb02e609fa11bc23708fd0d9657e84e509ba08ea1b1c7650ec22c4a1afc86302450d7650f8a1916250bde7ba8f7705ee2a4c580435b8e862e7c3a043579246247c09343558a2a0e8a184c98106110d3e6ab8d6c869b36841278da2867b1bec14543338dc20cca19dc90b1756241219cca4f06610b161fd82c48597210c52582ca866f242c5d68908857f176c15f427d84fa2bfa19ac45f16210cce557826b14062f4450343098fda0c22198cb0508fa2e24240432f88fa2c120a2cf5f028a3d82186c95b06190cb65b4827c859b039c166432b90be2512194cf2f1e62288c5128126864b210c55689008647049c40e88f4864325e413b431b9d163a8209fcef5027e3bda185cf8106150c565c184ee86231ec457e430f87f613a2186c62d10be2512178c2f11f150c2e1788f88853f1bec36f829e86132b1c572430787ea0bf2181c3030cfd0c1657f827f16ce09ea181cb9f0d010bd655682f4860318a42ec42fd960e149416242f9828a0be217dcf2f08aa3cc217cc48b089a12ac26842f79eea145c7bb42f590862402179c92116250bc67c281491f0d0b864318811101d0b7e37189fe85b719e45d7867a85b31dd43b9812285af18c432d42d595fe079413d42d38e76)) (q (ReplayFast.packedGroup 6 0x143c23840e582b603940b845579c9239720ddcd510376354a2aac25f067609dc41d85fd024d154e301812281f31b6450380f90e85154648a85fd120d153e7898f22819b058437180cc8a9b35443ab8d528a9735dc6bf45498a0213ca2a3cda10f8a368a2a2c1430851078e40b847483c307840f1811e83af07540eb811e8a872bfc14b81730591140e7488e9888f7242c073890081e72ac4303816f01e611ea066c0cd0e85048657e87b70a0504766678ccd023a04840924541906e243229fc6df024514f67588ec480e301c422e453b9d8a3b5229cce070356382229bc18b04f50bfe17f82dc836f2bec29881b715fd14d641b890b022622ba299c53304be241a16ac2b505a914ce5d685ff0a5914c65da83b88a5f3c9c79b40c181820492220c3bb042a0bc420e81d3061606f21b3caff052e0d9a14ec6fb0dfa048a0dbc44108860a740a981b68937126c582432f960a12d419742cb8b6a0b2a295c9850a5514b612f8127106e242a295c6070b6a19e2294caff04f62d5c13f40fb81f603dc23e43239602098412f85eb0645149e582817f0a472c1424a83868a432c1c0ec851f8a0a0a0a28bc5171609146e301816a8a332bdc2f687d908dd0cbe582818b065d03562d4873f01aa19f228bc18b09760cba146caff051a0ab413f45138a322c0a286c8c9118a2c4a284ca4d08a1141e24e803b067d140e36d847c89f7293422844f98bf61a1c34244f794960582278cafb093a050c2788183033913c657d849d02860b940ce84ef82f6047a276c2b3050d13ae2cb80a8868b0d045bb834489d32bdc2f4868704c9139e249849a810f021c57b449b88a62d74225442d87fa10b21c7caf705420e3a24bcb030286129417781b9170e1082247c2e305b907ae580850500f60e8a0f4c1eb03d2047a243c2e705b9103617784a5067d0fc657d82a1026e067211bc23709262c0a13ac957079a2c02081c95712a2255457b849d00760d02080c101020627fa0ccc493160a0fcc0cc414b92b2052c3ed827487df3a5475743ed9cde3a0a1f5ce451cb10fa67228e5e840f081c1f643e59b4e36f21f1cda71b850f860f38d90871335ec6c843819af6365a0acc1591ad901260248d4886ef34c46a443338092350a0f8cd311a8506c6003840d1ce1001e00383ef1cb5001e19981b103e2001c707433387d2391a0d8c3330362126c6ea4333855e125c6df42af83fa123c6d441fd83ce121c6c941e783ce0fc46be41e782b20fac6b74159825207f46ac41298092079c6a24049838a0564699402b801e00340948049055e00aa180c3811182232c1bb83e285ef178409587710c060c0215fc09701120cca0fcc12b0bee0afa04ac3e10129057e2a8815e82b7056c0fc417182b632f40b883e519a907160ad81c5071232fa0a2c14505ed127e0a2849e87770eec24f44df9e563cf226ecf2d1e75136e7958f3a89b33c2c78e44d39e163c6a268ced90419133e75a8eca899b3adc76444cb9d6a3b22264ce8b1d45131e7328e7a898b399c73d44c39cce39f2260c2011ca106066e48180897f372c0c044bd9b3e36ca25ccd9d1b6512be6cf8db4895335d46c3400b80163592102c00b1ac507e665e81c482b707e40ad8c9283f3323c65441bd9f1a06f20e9cf8d1f2502ce0598d4c835b02cc6a5400b8166002c6a74169835a34d2059c4a903a608140fc80b302d233f2254c1ad1a71129e0d68d36837b3e440de42f19f060bc217bcf7305ed127e7b882f6883b3db420e41459e9205121ddcf47028908567a18214841b3b9c10642099dca082209fcee3027e0eec777413f827e3bea206ce5707df0fa472142019c2a08020ffce1303fd07d670881f487db38340f843e9800e0fb41f78e0b07d2386a1f7c3ef1c510fb61f68e368303376c0c041c79bb2071a0dacdd70369081e6e981b0800f126c10380071ba210346f04007800e37ba24dcdbb092f3694247cd8f090f35e41f8cd6b07d735540fecd4103cf056469741c599a605c20acc3e502b207f40f38cf519a207120acc1591a410f9665d8389991e32920b6cc2302d9085e610816c837b085c0de83eb1f3506f60de8fa2842f085c1c483eb1f310e260de8fa0828b05147ae83891ea505160a28f66842b08547ad83891ea108560a28f64841b08341dd8ef2841b04fc77f420984120eec7784209827e3bf2100c20104120fa4711420987de38c2100c3ed1c7d07fe0ff820107d23882100c3ef1c5d07fe1f68e3c83eb07d40ff83e91c3d07fe1f78e2c83eb0fb471d41f183e207d41f48e1c83eb0fbc71541f187da38e20c0c18103e210346f441f1800e37da0e3c215038e10346f341c7800e37d20dac20d036a10346f241b5800e37ca0d8c209036210346f141b1800e37c20d6c1ad040202cc67c81f4835b0564692417182e207fc0f881c719ed05c60ac8d2282db06d41f2816d036205c40d683f08903168401e8af68803100458144499eaa29347ab41879dbe3b740c38edd079a3b7a0c3c957160103f63f1867d01fa1cf20aac527075d014e5828aff0902121c0c88052826304b40c3815502610f76147814304410f6e0008867107e203a1d3caff02fe05921d2c74707b501be095807700dd0c2657d874b07b902b609580ad011e01ba09ec249027a0e9c1d2400980120c22170c00105c1111e095830085630fcc15841898312) (ReplayFast.packedGroup 6 0x1a5434d812684332d9410c451f89260b9419f42c5960e089c28f40ab858a2c1a027c12507220204023c047009e010c05546479a5a0ddc57d8d5b1aba06ec69f81f08c8b059c2da873e865b2bfc19682c885ab0b5457f464395fe0a3c0eb827c89db072c276405180a2103c760464195fe0a441cc827c85e7246c179463f84be049c41d890a8bd317a457b41618fca05822f4c5e90d0e0ea216dc98505b516964bc893c897b2bfc13e8b43039112be25e84af1b42368c6cc8d8d16e2362a074c46b01d211ba2bcca4b0679136657f818b0af1134e65b814d01c9061e0c384d8841b083426c41f5841a134a0dac1b503e906b60d68d5e8a7302cc6b044d98b4a1362100c5a51e3107fe0ff85390402394a2f5c1ff1c9d0aa60ff8e4c854b0a9457d82a90fbe2bda2cbc5e50a350b864d3883b05c113ae37e84ea8b27027c2c941e390ba078a2c2c585160903ce0798afc889323041df88cb089110962cb84248b8f118c2e343c98bd62bfa0adc3c902b506660cc8b0486ef085c1bb463d92aa18b44a1423d847a2bf223cc47915f918ee37286e3048a18ae15a8afc886f2ab421b4629952210ca06ec0dd0245189e5838a910ede09b2312cb0504b6188e249845284133b5410446218b3e120419f461f8e961d0211ec2b5047918760ec861b8522087a201c403080a047a30cc9551285185e05d80bd023d18560c384d286ff3904724437b86f60dfc58845a7825205641a781bb1a7d0ef61de840f1601010e0218045043d04fe76080518b4e3b4409f404f809a014410f4047808e013c10f461395ee09945cc83a88a6b1d2c29a43bd9d720ef475d453b8a7608221bfce6906fe39aa1bdce6b06f639a2308ce69170239aa1afc86506bd183e1df860d92fe16d4454460b92fe19e22f9c6310bc21dac2f945f782f205f408f406b80d60492025c21b009608822facafd1b16105415ecd951b55043657b8ca30219065e0cb8bb1057915b6548856c872309241c845f38c0a05aa2f8c191001a0c6401885de8bdf00c419f440b9b62102c6c58d948bd7072459f827a8bb32bdc3ec85d888b702f422d45df823e0e6422d45dd8b661bf42c880a882e305c42a38126884b1bf421245d995ee256c2cf846a866b3cbc79883d10669175e57d829708b117561a18b7506810e562498394873f124c1cf42b984ea255415c8b008b8f11840928a230b8d019e1e38b10805b019c01681248ba709d44a145d19daa3c9c10485cf8b4a3c5a2e4cafb02f617222e6c5e9024d172e4ba890085db0bb4092408794122ef45014085810a021a2e4cafb093a17221cfc345006e0e7a2e4c03b03390e5618983948b8f000c09343b196060bbc1d845c5908211d21f3c19712ea21a41f345c38542086a2e0c13b084516fe01b83cb0b75066e525819a875f25d41d745bd824609ac420886308e9156e72a8e731cea102472083ea8a3718d428d40d981ae011c06c41c38fc6156a0dfcd511aa606fc0e1812487671a1c1d9426f84de0bbc58145bb85de124c19f4055833a015422c45b98cfa2ea434042e985d20d1a2bdc5b50cf90c3e58384ff061d15be58184930371134657d8143006605f40ce44a78d8a2c0c28080ae821b03940e2810d196d1126099812688832c04548856e855f11242204187830e134209fc187027d085e10b84a6840f14e410341f58a7207d20b6c21702da0abc6e141ff8a7207fa260c539098106b610b81ac82d3085c0b4404982da085c02440b3842e02ca003c2170a7205b400343e1842e05b41f041fd842e05b40fe41b182da085c29c81b11d050cce0b682170665056610b816d02b104a610b816d0251071610b816d0389039610b816d01c9079e10b816d03ce365a254c00b09510eee22483ba828b11240a2449f8892127a10ac449042913662bd84d889a715ec2694209830e0822106c1871db608322d3c57b1e0d16962bd8f0882af055c23245a395fe0ad413c45a18c6a24f2013c19d004e068a2cdc18f0322047a2cac34d1b5d164e05085a90769078e41f81e2860339a41808e6a8adb25542b6458f8b6a292c45241a195fe0a440d0458d999e1a3c666458b95fe062c15981c88b132bfc15a80b104fd161e0b68217025210bc1a74585893a05fc2c1c453171611422c0c27512890a1657f829702fe0a122bfc5a30b1a02a21c7caf700760f2c1c7457985660a1223cc47917860fda102c85d10c2048a005c217040a15fc69f857d0af2002a2bfc1ad001515f60dd8d2a8af72c1478084011e05085e678814719e505b62bd816d0902085a2bdcafb042e00fc0b6457982d202ca2a1c6350c0205aa15dcaff01620aec2a144eb8c6e16bc275436795fe02c41b345778c6e16bc054410d999e043466645638ac6281a2bac6350c6e048a087c10f020a242a2b9cba508d515c6345868d162515be58081ab0adb17b41c944478c02111a2b5c843141515a657f818b05760c121e6c3cd12d22c022b3c03308b5034e06d80d308d90b6e30382da8acb1d1c36c873c8ac7042c4ff456195fe0a5c0bf82c88abf2c140bf855d892a114a02cc059024906563a386d703290626556855481172bec3a386c903122e7423b4071811601c229bcaff056614da29ac747024d039e48085351216039c093455b8e921cfa2acc6071201128e79b8f3905f63c7c79141719b421f0c6d1415b8946))) (q (q (ReplayFast.packedGroup 6 0x129c7984701869e360237fc34f07111be604282228def39cc3698e988d7b16a439e45f59b0217d2268cafb051e1342019c033033917d66c585f51b2a1af237acdc1036917061a78d811b2914be2888b108807100c2a442af89b6173c29782ae894f11842318124854f0a9c1e984a6886302c4148843087db2c0c28085c0836306c4581433f87d60fb2190c09d04be17f4190406d80da088a064c0c9018e0cfa376c83b0dd909ee57f81db0eda18ac13d46f381ee2822046c08d02491bc62da85788ddf04ec232450d9cd21434735448b8b321a2424540e98b2203a2226c6dd0899109e2138b028a5b2614296441f831a049c2d4841e8ddb288c50046eb90722304453433b90760cea374cafb0e8e1b2423b46e78db2289433546d795f61d2c2cc83b888e7288c23946c592fe2512068c0d104c91ac60ed827d051e2bfa129c25302491a0e57f81cb0b15111e2f184468217042c36b45938766164c2d48bab0d0511b635886c504c9032e065846c8db7286c5108b128daf22ac5d088ae8dab288c093441d92ea2512185c41d061514764aa86b289eb2c1c27a851d09091ace31686af92f225122d3c9790c790536357814d0b4d161e357814d0b0d0abe35982ae87db39fc1f6416d829a1abc0b644c99cfe132218dce7f063501260a6804887c3053435783e083fb053435781fc866705341994159829a1abc0ac40e5829a03921a7c6af069d079e357814d03cd12a635784a880171abc0058d751b110bc635982f086171acc18546d39cfe3a1a368c6af1ae51b3e3578d708d9b39fc744406d868e00a4036839081a7034c45346cb930a16c445246c79086282223fcb0708fe2dac141402b806600aa362c3cd067d06c60a185010845053e0a78464800f1abc73f814d000e0fb435a81b08d870d346c546bf83560eda35ecdad1aee0e221f1c3e303691aee57d803b15f604e435cc4a50339186609d86188af725fc2bd46298c522c1a35bc1430c311ad63088e548d673df455d8f7e8817366c20546b184ca2e6c12e42538f7a094c57e46af9ace076c6b4459595fa36346cc859483b7076c57f45cd88021732213c42b16a2109a356c391044500e601c836f0ba91aae2e78f268d4f219c43481228d4b00fc19f45ef879617ba350caff056a185c13f469787961a5a057cb0305de02ba277c18309dd1a7e4aa88f68d370f941034395824a00dc1ca448196060bbc34d403f890200fc57d469d95fe0ad430b85288d3713fc215469985de0d1a34bc0370691177631988690bb91a56216859b08a51a4e0838115010d0a1e15a817f052e02c4143454587f614042a241178212045c04344fd9076021c08b833a826304ec0984129829a32dc2c68128838b0e44122410d829a071408641119b02365427e4105820a044404346918b6a2614458467f92fe22c233dc2a91cc10c3e27f83fb061e2dac23f4545960612542a241c5838a163233bc42d089519d658283fb0a4d13ae43284ea8ce32c0c28a84950286086c21684288cdf2c1424983fb089519b60bf8451893a1142276c18b09d919ae5028bd3140d19a657f828f15fe07640a8456d83560bbc2b646659cd20efc7354663836a36ac6e044499cd2112473546618c7209d40d344e589ca09f22b6c56d160101361d1804d075519763a8873c8a732c042f68392836b14e40da42078a72081a0e3c539038d12fe29c84be830314e40c040078a72001a0d8c53903610e4e5808a910725195e2498b048c3f2abc3708562861b25fc186461d960e2a4421d433189760cc210dc143051e075c03d821a8a9736bc20584150a95186628a821a8803100458245c78b5a187a29bcb05093a05fc229452b95fe162c59f853689fb0d346d544d78a561f92253c4fd08e110fe43485b311490f9e21a8f1e86cb25e403242579e5e3cc451285c680cb15d409188651289018623b8b9d087d017e1c18b0100be0184032800112ea19741b28af712aa18b430c894514de21a412b829d0bc6146a12bcb0504ae2c0457b85e30a35095e09184a704ad0d9600b83831602198c333800100ca018402f86570cba2c1426b801515fe2c0c24986251496112c1db81530cc218741a986690b2e0a7c1f381230cca2b141b2461d8cd616d43338b0309260edc1a9865b12ea18741df8843114d19ae57e87e50a5519a63b8866886cb21a41b288c90c19198632b806500c22c0c00a80170c4a054c5258aff070619744ba84e516020a44330466994de1dbc1f3466195fe02c4330466792a20932296c5510a590d962da81c312ea1d1c078874102ce1f943f686e50da60d940d983e70c12299c483466592ea0f9c0918a6710d215442bf852c8cc7019403086570c72000432e84e50cc609fc0b385b50af215d2331c29115fd198613f858902ce2bf455881950a66197e2d6874b0e7d19765828afb093a114c0bf8afe8b5f16bc580465b960602bc249805684430924110405780ae10aa2e6c153070d16be2e6826082c316bc0b04659960a12740bf83868caf0184032849b160a124c581424d92ea0caa123c24d048e2c4232ac76f0ee2048a329c1670529019e1e980668ca31b84226464f8c6e169230ec24b00fa1872274caf70bd22e64274464d8d421a9c19445399b9e0a946e640b38a7202cc3258d46816702cc6af464b9aa2354c5b18d3e8b8f3cbc2e38f308c93) (ReplayFast.packedGroup 6 0x16c64ad8633049903be434884312ea2ab404880890aea16c40778a4b0b622bfc42186cb1162099c3488b0510862ab43408b030a4e0fcc37982b08d23109457d46818802149c58140ef8b1217f407786808ca3096c34c45878c9a170a2a3cabb157202ac57e45398b6a292c145425d807e0972040c515010105362c3814d15f5120e1a6854715f90f7628081d907b911b6316897906050b4618986a4827b18241684039827a00e20d6c1ad1aa202cc0b48d2d1a562d846a943d79602255c1eb436386c62bea1abc1cb06ad11762368af682b30224328411182b2044221bc6e90c8d0c563488afa83bf077c22e417782ee2c12052c5391601028e05280a2839f2c1c18a848282630ffc09840ad839e02b2060c0c11d710fc63968646837f10dc583401d803a00640df41af8dca06bc3a041a380760fc202cc42900b2068a2edcb0302861d420b5c5db02d51d4625281b88e9b124c01447478926112a3a2cb050926191210ec21d16011ba610b8b050e5a1ba46958d471a7e12ec0bb410f821e049a2accab90ab11cfe556890a893721ac32b849a8e7b0a9413f42659606145458182e704c908660a1851504321ada060cebb077a030201cc28f0072013a02cc02700b1087617183a28103020410e473b893a17520e2c1c515f91a66582849307f6126a089c4930d3104260848113114d1c1e43586c4827b072c147813c8dd31c3421786468db7054c22944e38822104c27186108d8734fc57d8d2b085e1c1a348c7d90dd10d96048807f01120d922fcca4d0cdd150e3ba854286fb13ac1bac29f02450dce525869084db2c1c3b68aaf04d9044608886f4866f25d419b42d192ea0bd2167c975059d034606882d0824b0924125837306ea0df4092439d84d60f6c09142659606050c1ce41e79afe16546cd854a82db2bdc2f6895504c9044608682171a8e1c346c081e7022205b22e1c6db1e5d16264c285fd121910ee20083fb087514a603b85c282d717e40b5445d801a089c03d845c837f06fc2178afa82cb076c0b243e39086261445241ed83da2c121c0caff056a0784294434f841e07dc25e41fd95fe0a440e5858882db043410b8d470e1a07c41a783811aee07f40b686c307c510c62cd8430808f0e3402345c38286170a02bc0570845194613586508e730ecc30947378636132a127c24f08bd1cd62f1861286db0db41db473383ba0b12221c74b08850d8e48983628677097c19d812688372a4420d40478722011c0924131839a04c2398c24904960e521b1c90f04be16741b1472f92fe1a9c49e457f8eba06ca1dccf3f04290d8e1b183b8808f01f402344998afe048a228c603120105de0bb8450857b35fc15e86f4854f1264153472d86ee10bc386438d84920e32369c6d31e5d0e360a0838c8e570fec22541e3934e078a20dc43317be106a393cdab038d11f673b84c887ef102472041ef95f6125457d828f0e4d07b61fd8624819b2bf437180cd01c70fdc071847c81f70e9c0f681ef0e45038e07180fa8e4f050c0d147258a0207641414723960a096c29b472190d616122b1ce9906f61c2207dca070ac603ec093464183ae1902305caff051e075c25e45fb8b6a182a29cc9650a710c462fd83108e3f2554316841c8e3b255436244d78c7202c426b471b8eae1cf2165c98505951c6642189850b1d1c562da80de836b027c0da46d18bd639821e3c3c7048d1b1e31c86c68d1b2bfc0bf866916861a32362c62d0d891b1e4bf894486af0a3c1ab41d3955a1b1a0dec1d303791b3e36c8a0086af185c1ab46cd81ca07c235cce770cd916be2ba84d6843f1414041821e85b716d43f282da870335dc6bf83810d710de67598ec486e7091c1bc83728147028c04e85ae8be316a439f421b802a003410d44bf8022003c2f841ff897e07fa0c0c18103fd130625f84c085e3060426041d385e2074a264c6cd09911a563668e9e8cdb1b3474e41ad835a1b42059c0b30da1071e6e381c68cd7357436746458d2a2c1223fc47f160d17d63358b068917122c57b428783ca0a1a187c30f160d15163368b0487cf0acc32243e187ce3c7a0bec5451605044608885f4805705f4015420787c2081a056c07701591b6e36d8f30894f129c79746d394363cc22fbcdab07c514ee759853a822317dc088437386e60e422c9cea51d5906d6050859282db05b40da447f89fe089c23f46bb8c6218cc091468d95fe0a3c0ec81c887cb0d3c1c0432181460c821f0c3e1069a0f92345c119036519ae32a861c86bb1a2c1d9868d0db20d74335447995fa2ae430387e50dc611e2323c6470d9d192673a86d282f32bec14b81790d7517de2fb8daa89a7134c08682bb194104766678ccd0c920472388c5ad0e7900ae05e802a8bef10546c644618e22081a1efcf2f1e620ca4231846107bd042e41c810b1411094e2fb827c84a336846d1825104a51c4e1008f2688df00fc23747118dfe0f92387c83f0b1d15c650c857081a30344237461195fe0e640b2455b8da618442ad46b98bea0d346d5411595f600ec35c410b822a042a21ecdc5038d0f9e1f3843d084d1c366ad86ce85d30da4174470b848e087a384ce730da51926099864886b30d4c1ac83b68e071b4c6ca8e731b561c0a1b9c373048d1c1e0f8834e83bb07740ef811e8e0b254414045a395fe02c42d147039cba37040da8e48894f)) (q (ReplayFast.packedGroup 6 0x5de1d48af682e725e422840f5847e0c8a075caff01d632dc0728217016603d43af8d8b15fa06a407a8afd01d632dc072821701661d7c6c581f702e603d457e80eb196e039410b80b30ebe362c6dc8181087a152c367817683ef191c2a581ff1b7210f20d4cd2b07e236e4142417381d632dc0728217016603d43af8d8b15fa058c72085b512fe07dc5828db9030210f42a583f10d9e34ac148803b093a05cc15d8a4b0ae505ce0b9827d03520c120fbc0eb196e039410b80b301ea1d7c6c58afd0c8e152c0ff8db9087906a60fb81a9034907ee25781fa81eb2c140758cb701ca09e407a897f02c6390442f85b5057621f413942bb90be1b1a07acb0501d632dc072821701660c4c21b876301ea02dc05a8db9030210f42d882bb02fe148c58142bb95fe072c0fe852b196e039436140f5960a03ac65b80e501ea2c1414b817f065909e607a81f3852e1ba207acdb9042e02cc69583f10ec6060421e85b10d860acc0c5827881d7058c72080eb057634ac193862307e103ae0f98337160a12740bf80eb080202c42b080f5097e190c18b8452866f34ac0b486cf064f134c6dc87631b0a060421e81fd08290b26216862483f71b2c0c040eb83e6058c720854301d6150c2d18afd1b1636e40f9821701661d840c0843d0a960fc43678d2b06cd03ae2d18afd0eda0a4405884b909d60cdc00082c904fa03ac07a81fb03ae00c422d832701c1150e0f98db9160a07f40bf854303162bfa2a1cafd1b1634ac26981690ebe1b3c142c1810a9610f20f9cafb052e00ec582817f093a07cc25e416382c636e4178416382c634b40b480b315f61d8c3af864701ca32dc57f80b1056a072c1428b0482c7058c26944b9821a328c2a141638972058c6dc82f0897312e46dc82f08ecf039410b45b19b0a3604205416395fe1d8c3af8b0503960a440fe8cb701ca085c36785b509b218e40b1441595fa362c20a85b08ecb0bac1db44b99b1a2bf4005834d09711d8e0058d85095d152e6c28d990a951d86058875f056a09e23afcd8b15fa002c25c84af082a35dc6c1475d90861cfa294c549160501860308afa81ef0fcc07b82b083bf292c2e341d38026077a07bc0f703a5032e36f819a818b03140654405825e129a073c0cf01cd0fb6525865f031a049a1c8c40507d9077600a800d03ba14a203ec1e302450086010801905220e4403e81cb04451d6e32a85968eb32c1c11385208eab166c1e4475390d62512360c60712f22402324caff016215a2067c0cf1149156e2ad87088c6b1a0c582433782461b0419b46018a0a0fae20384f2843b1c2432486b507d505be10e8b0081f32bf43f286dd02dd035607c80d5024d17ee31a86010bf5058e4bc8162888f1dd42234355960201ec1aa432b92fe0caa269c0b3035a05a410b8d3f09a634aa2b9c86f10fa22a2235c313031611aa291c42d0a450ea62b983a88ea321ac38c47358cbe2eec2e3472d854a09fa395cabb155a073a10ec3cb04391bce2d4846689f31f9427c46e982fe0cb227cc5b512fe13e2367cd3f085e199a365c1e70879094e14782528b1324542c445cb822a2c0a027c0190042013a21fc843149610fa262c8430b9507ae580838503d5130e26184c50d6a39821b9c84306e51a964bf883f0d4e22920f8c10d03e11a1630389850d0907ce0f981f703391a460ec8afe8ccf351c386464f95ee2554318873485bb0c5c16e438d8a2a0e322f7c3190bdd188e086830d194517fe5268544883b255420e45b38e96119a2d8cd991b5d058e3f281628aff18e433345678802114a283c0b50732096c17185068a8717842a144bb90d60c4c2c74177960a12ec18981768a070c4c2a244f781de2c1a126c95b0499033e06788ae8557181c4bc82aa8913103c2814221960e14940e7421d9602020c282821c82830da41b7804e804f050c013406382820882012c063004a047a08acafb02860452238c29b085511ae24984bb091111761a383cd08d5097612e845c88d70d0c01f83b708d5113613580ee884b2aec558848485330a642bf4059809601620a7c623160904d609a814e82af04ec0ab40df8d4e25d445240db81be19f406d8126866f0a74226433186260cc2019cafb093a10b40a18032859f219c16741a383462bea0c1c1830632159a18fc1270a6a033c3a042f3960a124c39542558b521d2c12a4205930a210c23d890104ce180c102837285372894367426f960e2aec55c848503ca2bf20c9c5ff122a2432081c29b08e1030618f8003018103360b382c88187097c41b8336817f2bf455c80cc815325d4434826f128a2c1457f80a9032602fc434884312ea0bcc27b842515f62c1406188691606040c38c44f7916209cc18984fa820709d418983710226040c58044258152024403f829c85e72c1404880a900fe127414e8afa81532c1413a826f018621a442189750b66292c05488a5116200fc1898371068a2c0a137c091011215d2077caad037e2f1421c404180f201041e5826e8187292c434864f018625d4582869115fa16c457b80ef15fe21a44218aad158e2b14212817f03162bec2d988b109ee0e9445b82f2884b2bf457f80b1084a2bfc0588568884b16cc27b816706090bce3f082670bfe0bcc48640c392ea2c143488869018602fc5818843114a2bf457f84250dc62bec15885268d2316c457b81fd01dd) (ReplayFast.packedGroup 6 0x16c2a0846100363a643a881a881e7032c52580990649016e5818b0107e615bc09d8515092e2bdc0198aff15fa03cc16d80bb04b5012e581851515f612540a1826502fe0a3c10d8027033a008c216867103ae108c02d804b05d905167878b031e2608042518215061605140de4033960200cc582818396062c1c1fd82ef09260e4457f85210eb20e140c881ec82d72bec249851509a2086c2164033960a2c04581816b0bb60994525851515fe08fc0bf828f04362bf43218033019a1b8c261818282d72bec0b58af70562032c2ee857c85632bdc57d8d3f194234ac0f88e91042e35dc05985cf03ce0a146bf842f07ca0d3439381ff07ee0c6c6dc84f9058e17747668b0309262c041f981b902760bbc291845515fe39541588af706190ac67208e491cba0ac479f8b0309262c041f981b902760bbc291845515fe072c16d82b5060a09fc0c88289052612fc2158b030a46113c17d8f0f1d220f8425885630ba110ae225825b02561752158c46100363a640d4886b04b604ac5258aad108609ac07386d90ad506a679f8b0305f60fcc787844b07f20f840c884bf0ba105ae57b8afb15fa1774581849316020bbc28a8ab102d62bdc57e8afb0bba2c0c2498b0105de0fcc29181b908aa04ec079825b025617520b5ca4b10861b8c50082b1058206e42158471025618c40b5813b1446049c12d81a88a831b8c52585b50fca0b4a0d4c6db0e6903ce58183f312ea2bdc57e8ab115f6124c52586db0e6a16d43f280f30c0e06a409381090a81180652586e3058117565588a4b10861b8c1358a0a847f145457f81cb043608fa155c5ad0e3505c634d81710555174675284af1d5a133c2c145cf842e18022a1c3270b290a662e88298898f0dbc34b4499861606f214cc4df05320eec7978f31037a118c263830a86c7133409f86151e26137c7918f3906c5064e55c8192821b150c08642ff85fe05ca23ecb0508fa154c57e447d95fe079429543898aea1262151c18b0545064e421897503250dfe1c4837f07e1102623e862306ff10241bf450d9e1e14320d9c7a10f462402030cafb00c228bc0d945ab960613fc1d844c78182131a2bec6470649156626683790b05154e42185588a8715f4333436389f60d8a024c0e50afa0122286cf130a190abe265853d0c2a0aba1b1c5ab03790c964c2855306490a6626f854280c32bec1b186c9053201822d5c215094914367878b030a1a128c10a84a5037a05160a284df09ba0bec78f44c7827e085478984a287ef395426383f70551160e30a820909b61aac2a1c3bb1e6e06f410a830a8403080479444dd8b9e1372286c5cf1e51133e7598ec6895f3ac42674285850a12ba005c00b095d0eee7b483ba893f3da424f430b9ed20c2a27dcf6b077512967b5830a86231ccc58341b186222bf204dc1b11605026604c809a87230e4458143f98b062c120acc5431609055e1fc8156814f02840534097812e056213cc15309f5042e0868278819f033c085812680930124386437b863613320bdc4a502f505261bd81490a19161e2d586890d09143e2c386a30c99124617785ee879f124428783cf02050fc61c485d507e10b1e72a86d1058d006e7258e5d0ab5006600c801b0cc90b1e35c83f700d5025604a82c686231ee418842af84123dac157460595721814262461d960e2ab430e421d843a3a62264cd4709910f1613b81550789013658084ff00990eae38483f080f32c041e580790d4901ae7248414809b2c0417783ab02261d34026806a8d531c041f2441586ce1052151cb05080e0a8a2aecb0507f615721d5cb0105de13fc1d546a596020bbc27f83a28d2b0fec581446195fa36341a684608b7b205c2de464d8c9a0ca435485c2857b0d3415e466d869a198a335c19115fd05ee1778348801f2c14009800f02f6094a19bce49066d15664c285588ca3392c1f4464b83162bfa323c099149616d404d41b1892a06c216fcaaf05bd023e047859a838b09d44a2408d95fa02340e2462388fa17541d44601821a1b3c69644379a7e10da20ac6b9082a175635a8e5c804f2bec147802688df124c08985d504ea11ba2d1c4930b4517ae1b487648b6f2934225435782fe0d5a2d8c6df06b5168e1b482eb0685152e4ad86b28a870fcc25983130e8d14be0a38b0309fe02ba1cfc125073d142e285852e8a472c0c1f984268a07280414d86d4821b0434386866b0c9607c2073c97501cd13e61f286630662134e1a6845a866732dc2c6833289931c342be80e4870318e41c044c38b6e0b4a25fc22703a314940e886008973261448044a983e21bfa22dcd8b0dfd114652588431161113657e8d8d069a365439340e581ca1c34335864b0d9910de3b38d470cd61b3c69686cc83f712a40fd40498ece012220ace790cd90fc673c8694875339e426443899cee1a521bbc5eb09850d9e2f58e6285530aa426143378552398a0e3cdad038d0cc66d686f4835b06b46c14327835a3612005c1ad001502ce0598d82857702cc6c242858166002a0a6c14d071109e60a68d80821b04341bb4217821a085a072c0e506ed03de20080f684df113458342538a462c1211fc25315fd026e04d86a483ef194458240cb9352032a0d4c62d09f1013e2818b04803f007c0274157839a055a061c3311609029e05380c283032ab413740ef81de2c1a0acc77302b1)))) (q (q (q (ReplayFast.packedGroup 6 0x3c3c57b8313092617e40a786db00b2059c3f28b9f1d9a2bf401783a50c5a25e41908e4b0c7e1054001874b09160abc25381af054a092c021824480b3095418985f9031a0c8419d402b96060fec57d809b02fa01a424a81430a0207640bf828f00b1001658180050332006a002c005085e3a3c5808b051606006c6bb8ca10b9e35fc10b80b303ce0a1469f8af71e3e103c57f802b0802269c4d486811e7e0f0469581f107ca071c0ff8ecd0b4e14744aa8979158e2b145368a6b10d613a46dc824d09f209ac14e806506ee0c6c24980f3089611845268160805700142a08af7000a2ab45808b05005618bc0a885a70a3a255453784e9049a21ac58183fb092617e436d84fd0a6a107c5cf87410dbe1a9a0b8c0cb064905467478d771942173c6bf82170166079c226828503fe2bf41a68d8d1b2a006c0158db90cc60ddc18d8af70c5e001457f8b01081e3c7c2178b0516063b342d3851d12aa2b1c5628f3f09d200bc2bf80f39e1e39040358e4907d203cc2ad874b1d320ca42ac40f39c823c3c1f4855b1d321564194850f0b3216a44478466805f2bf41a68d8d003635dc69f8ca108c21a6c01c8151009900ae5828b0300560fec0028aff15fa072c5568b0100360c4c24985f90db613f455688430b1212e4132841f0ce600ba015caf7061a00aa017c48b02e20952015cca1042e35dc05985cf03ce0a146bf844d03fe36346ca8af7000a2bfc57e81cb069a2c042078f1f1d1e2c147878b030036390420c82a906363b342d389550c5a2b1c5628f3f09d236e40798663009a01ac724869b07d21c2474c85590652095c287848b0496184c15286f8804f18c41354005800a00ac16d8af680471d5c35e400580562bdc5828b0315f612540a18b0100362bf44aa862d15fe05fc14781cb004e0cb40ce8175004600fc0b385e9036a149c129802f0d5a1474002886b024e0ce407b418390761a4c239402b95f62c0c00d8b0515fe149c0bf83fd0056182a0a8c00f0a4e0ff41ab413f860e2c1a07cc77301f1013669f828a800f328457b8cb7000d00e6650833315ed00ce0e58515051e086401c839b05d100965818515092d007619f8d7707be0ca400e8150803700cc5838b030a023c3c65082171aee02cc2e78db903f6079c21e83f715fe07640128e551afe34fc57b840f04560b6c7668975160a060c1fd868d1d1e3a940538485084a2bec695831b085e07c426584f90c2a0b1c29e82091e7e143409f8ead1d32006c0268d8b0a4a08e411881551e3e18ec48a8a4b10860abc29a81b30e220ca2115c025081e3c3c5818ca1042e35dc05985cf1b7207ec0f3843d07ee00cc5838e551afe34fc57e8d8d069a365433186d1081208ac57d8d2b085e07c4230801b06fe3b34582818307f63a3c75282fd1d3214f478f8ead04121aac79f836284572c1c57f81d907ba2c140ba822b0155071e39384d3038d0a2e57d8d2b085e12a2141cf31065227640ef407d94960a2c03e42658b6a292c4218aad074a1624093405b80b61c72126c5e30a3508fe5258564842b063c0ab41f582ce1bc20a2c2091e1e133409f81f50289080636c865c83db16d41d2852c81033cbc12b8417049602020b5cb0315f605ac2ed41d78ade04ec312405b888e1a9a019c05b004a2bdc57f89550e0e161457d85dd006506a61c183850b3505c60b3873c800f163400341518dfe120c34d410988c20cfa06ec30d1c81016e2da80cb149602a404c8324806716d4525803301321bec192404d9a7e328469581f115f610bc6bb86ff15ee05c431687e50b0d00ce4bf85b514962ab44218099064a1b7c45383a50eba11ec084831e804b00945808183160900965828aff0066076c5808b030a2a2bdc0268a4b051e086c0bf85db02ea03cc25e816b07fe10b401281670c5e008c2da830d12fe1cec37581a8809b2c0c2498b0105de00cc28a8af700b629bc1fd83910cb6037431781a7079a256c0f5825b009a05442dd40dd8066016c5348afb15ee177406e8a6f0eea1dcc353819681bb2bf415884c50c8e032c06e41a98aca0ed20a8c023044d016e7488ca1042e35dc05985cf03ce36e421e8d7f1a7e34ac0f88afb085e13e41638e5503f60fdc18d8aff15ee05440d48af715f62bfc0a885dd00662c0c58082d900b600041f9856f0276185c16d41a995fa118400d8e991d9a18bc581849316020bbc28a8f0f1d2239544ba824d1e7e39040eb8b0309262c0417783f30ade04ec0d4886b0402096a0ebcf1f03ae07b2100c1c5006a0d520a8ce911942085c6bb80b30b9e079c6dc843d1afe34fc69581f115f610bc27c82c71caa07ec1fb831b00662bdc0a882b10bba016c230801b1d320b2c7208f1f1606124c58082ef0a2a3c3c7488e551e7e075c76681ed8ba23cbc79884630602030419f84cd06f20fbc30a829883af2ab44218a4b01ee11c202dc77500b60b620a8cafb1606124c58082ef00662bdc57e87750bba0b6402d852308aa175202dc83f00b503ce57f828f02a1016e1358a4b05bd00ce0198b01160a2c1c57f81d9160614541fd828307060e142cd82ef09260e44312403380662c0457f80f3160a016a079c04b1609016e57b85dd0b6a03cc57f8ecd1606124c2178b0105de3a4465082171aee02cc2e78db903f6079c21e83f70636145472a8d7f1a7e0fcc24b856f1a5604ec0f884f9058e) (ReplayFast.packedGroup 6 0x3cfc1dd4129875212ba08bc31b095d042e1d484cc81f3042c20540f38e02102a00cc0190e6103a600c839481bb2ab42a340c3960a2c0c0a7866b08fd023e0618af6800b2bfc2038afd03ca0ad42928549027e085402f80050c2e023a04bcb05093a13bc1fc408f811e025a052c18f029d022e57b8afb0fb22a444b2808b0646029436b40cd8d4e065a02dc5a900b5029657b88850149030e2c88518809301242e740238362008c093409795fa072c120820304fd021e06e806a810b02a41604081960e009c136407b85b63632032cb0705ee09ac30e405b8d120dc42d9404395ee256c3ec859f0086052c275826b155a2bdc2ec805b05c2210401c808680b72bdc4ad87d90b3e010c1be40598db227fa026c5bd0ca9012e01a820880872bdc2f082d6806b164c267400595fe185c16a4003800600145818af7006a2c1458383fb09361c7a01acb010006001401a40398766287c01c403596060bbc5838b050d32124c1fd8319062e0e441884003800600145818b0507e612d42498aff160a062c22b401d87fa053a001caf7000a2c0c4bf862d006a000c4aa8aff160a1c1c0c5849307fa0ffc2848043003a2bf431a82a5051e2bec245875d01ee097a00ec9550d8a219c434897f0c7a2b1c5628b05080218b4557805b05b2007415f861f087627fc5408893007216e2021caff0c2e15a201cc57107650076370805a80073a4465082171aee00740268e411b720bc4059800515ee1634580804b196e01240f3843d05520c6c58180071caa19ec6bf8b0500723cfc7668f1f1e1e000c75c8ebb077a248c75285530892095c57e8d8d0d7201641a6870280073a4465082171aee00740268e411b720bc4059800515ee1634580804b196e01240f3843d05520c6c6bf8b03000e395458280391e7e2bfc01a8ecd1e3e3c3c001800515ee2c0402582da80072bf46c6834d0c6a072c6ca8663051e39240358d2b1cba04a40a6869b0ab63a641bc85d1028a010c00183ee806b00145818af7006a2554582870709cd00d62a98afd15ee18b44bf800516062c04582856f15fe062c57f82b302762c0417785150c6a189424d83050416071401a83a280732c0c58082ef00721a640f5886b079a1b12031c13b03aa1192025cb0515fe15a405d804a809b0c3457b404b95fe062c5818569017a10b40eb40399606124c1c881f6806703e457e40078186192c58240038006001a017c3fb08d5007e3a586f2803b02cc142401989260c4c1758369068d001e00c801c800b2c0c00d819915fe2c0c0028b050036001c58383fb0a420e141c1859b0626053a003c02f15ee001c00f8afc805f001c57e86e3155e2bfc58180050a2a2c1400d8afb0096086c0bf828f0d021ac40f780cd01e60ffc18e83390556038a00fc6050bba1802003caff160600145828d771942173c6bf8d3f15ee05ac02683fd07fe00e400f830d000d007e2178db909f1001e57b801b160a001457f804d1e7e25e465082171aee02cc2e781e7050a3904260816b085e35fc69f8b0307fa0ffc01c83e5038e0aa41898b8907f618b40e58ecd1e3e14547878e4906ce188c03282a50fba007c03186a11b720894017811307e2174c563807b1c8210bc1a6801b1aee34fc74c8e9b1d2200cc695800680cb36e457b801b1606001457f81cb0c5a01345828b890626019465082171aee02cc2e781e7050a3904260816b085e35fc69f83fd07fe00e41f281c7055239241b386231e7e0fec7668f1f1e1e00bc1f88ea500b101ee2e880810a1e17f4236402f9c82392400d8419085e1c242a0802f07d100e665081f100720d5c695406585de3cbc798808108c6288c512809d0339013657b830d00362c140028aff03962c0c28a831309260134152801f02b60ec41e1814f0896064425b84ad048e088c03d838b0e8a0d84243404d96060014582856f028e0bbc24984270a2a015c57f801b062616dc57b86db0bb618b40e58309009a2ab408b8237089609a425b84ad003e05040ad83b108de0f0c042870a809b2bdc00285db160a15bc0a3801b06262bfc0b58b0309261b6c1848ca1042e35dc05985cf03ce0a1472084c1085e35fc69f8d2b03e20f940e382a90a2a0bbc02b84190c5a072c1a68183134e112c25b84ad12f2025c6c6804d0bee39241b38623035e08dc0c88f3f160604ec28a8d7705120a4c1058db908c201941138a6d0572250a032ce4107d21c247528b0305de3b3478f8f0f01d201940a8874c835f007c0a0815b04fe0ec423782ad078602141d08b1083072bdc00285db160a15bc0a3801b06262c0c24986db06120bbc213851500ae16dc3168aad022d001e00385411b19045e373819d020b045c0828182833b049c1d9812f044a11720becf2f1e621b4c5128a2113ae098c166416182a60c12074cf0f1d9a3a9458183df1c823c7c1f487091e7e019204bc6e3155a2c0c28a8af7092615bc21385b7028e1bb404b830901d214d40938743144a1e5422f40e995ee04bc0fc83b1024609d431980e882a30f0c19a40278c66009a079cb030a4e2bea034c5fd060501961f88059895e160c2e884890a79010e2028080800b2c0c0028199003500167478ca1042e35dc05985cf03ce006c5818b05160200145838aff005614041fd81d9030236e421e81fb1afe10bc69f85271a5607c427c837706363cfc2078ea51e3e)) (q (ReplayFast.packedGroup 6 0x2ac189814f0322063c752866f096e12b452681991e3e01cc24986db09ea01842f58db91a7e196469581690d9e0c9c2ca843d1b1a2c042078e8f1c82058c766835906a606ac1728645073204ac1468067068200f401b8251014225d40f280730da60f7c04e874b03be197c2d6828307ce06dc36f83c50fda070c34580a281433c3c05080c50279037e0ca8532814f2c0c03984d701560c4c5808b0709261b6c05340ab960e01cc0558afb007612740bf85d701be02ac57d8b0709ae03ea06fcafd03ca07cc14383c902ce03d2055cb0302322bf44ba8b01160e01cc2498501015606040aa8843149615440b985b51222229c06f811b074a1b7c18f411b8db621ac38c411980e604640a984d716022c1c053c0a703260fb40b382948233135c08c829104f902662da8975038a15e404c81230aea180c33c411983b22c1a016c25b005903d62da863902fe070429b8a4d040216d44bf886b0976183441c80da80c3217c0308b0108f20b2c1898b03160e0fec1878383070a166c0a7408194962c1c0f2849307f60bbc0e78abb108602f2030cb0302a211e41658313160e0fec0f2849312a201cc07b844b0db62bec526818b010225e44a280f504aa05040b3811b0fc619cc08c872d00c209da0a0cafb0b3a1d2c298814081a71b34069414182822bea0a8c97510be25444a340e7960e0a4429081d901cd05364bf87148297076c1d3413d9b7204f2025c651032e04a402541418b3a110a09ec6630d220e9c068401d92a2078c00e40f58aaa2aec39580f48097012c04f404d853e25441b2804d053e25441b285970b7a0df2026c771009904ce58381e507f60c3c0e78385070608d43aa408d8cea023429340a185520282097c18f0b360c7400082e705fe0df2042caad1496210c0ce81730db20212080c54b05ee0d7a07bc29702fe149c007832d07fa0e62073c1a904f9022e37186050116066a068c4371a7e2bec695842f0d9a1702062c1fd196d02e6104809e81470f6c01c409f8c2a052a046c40104d9022e054826a810318e4357407380e62c140e5852a80e72bf4303847d160e2abc262406584ce19fa01fc41b160d00e62ba872e803b15d41954005800a2c0457b8955160e2a4405185ed046600e40328afb160602040ac8b050626023c0688afd056a072c2498441029a0074045818f013e09840998315007e18841a185a300e60dbc046815d02be05842db83fd0d420a4c1ec83d681032c0457b8955160e2a4405185ed046600e40328afb011e034457e81cb160a2c0c24985350fb21104556884312ea292c09e80c504c21b6436480f7084e140c512824f047901960408b0280732c1c57b89550bda18b417b80b915f6023c29a818d0c26019413786d90d921df45628ac70072117a002cb0501ce00140a08b0306260fec24986db0bf2040457d812f03162c0412f83ae8283039c0808b0103ed04063468b04800b11e457b8b01000a21ac38f400581ce040457d8af716022554525884312ea17b43ec80c5025e050400281930c7e06cc0ca400581ce2c140808afb15ee2c044aa8a4b108625d42f687d9018a04bc0ec8b0309260fec229890b031e001412f4141856a05345814005960a2c0c1fd84930a02292c421800508e20a6c1728429041e1a82097cb0501ba2c0a080c68d1609039e5828b0115ee25544bc862d0e0e01a40808af70e0e039a080cafb03062c0c24983fb01ba17e436d818b0c7d039e582817f0aba2c0a06ac1cb03ae2c12067cf2f1e620ca423180ce8197032c3538718819f2c141898af7025e179c112846e817b0fec27f81af08e2039a050c73700d6050204fc09f01420632040cb0715222bdc4aa8b0502fe00744358975083a02f40408afc803b2c140a7801d02a102e657b8b0705ee2a445568b0512aa1c1c316897902fe14dc2a28585046e29340df861d0c4e2b1c56281db1606033c00384fd00d207e40b68177054a072428e81670172035433e85f50e520402067caad12f22c1442186a701ee162406741f986ba2bda0a8cb07160a08dc13d861c817b2ab458281f902fe054421d80bd04f507e629b8319062e0e043a941f795ee255457d85ed013e02840c641ef87f6053a0f5cb01160e2bdc28e80a910ce195403241d795fe0a3c0bf84bc838f100422541bd8b360cb20a5c6ab09ba052a0b0c18b03190536582849302a61b6c0b0801d803a0ffc30b40bb860a0d3c0e480bb017a0844216842281a32c045838a9104da0344135401d803a2c12047caf712aa023a0a5c14b029a12620a8c3ff07fa0542004caa9001105460f0869c827f1c4c26f813f037a0c2c0a88f0f0a9d050629e814082d72bdc2ee864706e9002e005810d821a0c9a069c6a90cda116c19840358a7a00d4207816a818b0314069410f88f6043a0e2c975087d023e319808e80b71a2402d845c83631b9c0828126835f0fd4110419d955a032c10240698d0e01a20cbc6510439063657b862d0e71042e207810a81a32bdc58089550bda11a41198af70fb217b43b580d10d921edc3c840d195ee255431880d10c9d062e1d28b9f0319060e57b87d9091505ae74886f68283082410684db028205ac0de41299d4a04a20b5c6ab0296129202dc59900b5043610b810d0b9d056e21b87670991054679c83b8829b3cdc24f414b9e6e0ee20a2ce4b06cd050679f84fa827f) (ReplayFast.packedGroup 6 0xd60728d3f085e034a017c85f12a21b1a016c1cb09b1009e0ea8618804b068c12d400b95f60a8401d849d03460154016819e800f14040ee400380060016013800703d6001c5808af712aa25d45828b0307f62bfc002849b1289001e0058007001625d44218b0515fe12ec29b8694800f2c1c0128006804f2bdc316400b96060bbc582849312ea210c00583f30a4610d422584ba8017002c5838007800e2bdc17b80ca80172bdc57d8aff000e2c1458183fb09260bbc0178aff15f62c0c003804f0016009a017cafd0be605ac1c8802706321d62005cb05061e0e0c177849307f6292c421886b06320182003caf70c5a001c0058af712aa069a003caff000e2c042828b0500160c4c58180af006a04ec1098191044e1a942e989788017002c0038aff0cea2c0a005c00b15fd009e58283fb006a06a401e400b804e001c57b8afb0fb22c141898b03005e0fec24980350332037400284810db6292c0c8818f0a5e0bbc08286e706121d640938a6114de0a7c2f383d501da002c12e4027800e2c14189840114da145c0028521070a0e0c2cd814f1605001e0038b0280172bdc35d893b1272210408785c4800f2bfc5838af7000e00140138cb70b1a0bdc0058aff000e009c23c81cb000a05640428b07158e2bdc013862d12f201a417b856d02b22c142498aad06262bec3ec804300b601242e68279053a13f44208059024d012657d8007004e11e469f8a4b03160122005c4f704de10042ed8afb0dfa002a013cb07009613dc57b89a905ee0332005caff160e001c00284f708022bdc2ed8afb1d9a328469f8d2b085e36e44d4811100162c1c0ac808a80172bf46c6820700161dc4066400b99422bfc58380071a7e043400284f70802176c69581f10b9e2bec21780f3001636e421e81ff06ee2c1424981b9028e3c3c57b856d0a2a015c556862908663a44544802680972c1c5638aff000e2bdc2b68159160a124c556831305ee11e43168979056a03540e58afb01761f64021829f02a6016c2ee8a4b10860e740c5810e804f2bdc57d87d915fe2c1c0038309004e00140ac8f1f1d4a10640a286b9022e01e42cf8e41019e012a03ccaf715f61f641848b071d4a2ab418a847701821d2429e817d017101265838af70ada2c142498aff02b2072c03c80851e3e2bdc316897900d22c1c582831315f634ac3ec829f085e0404720805b06523c3c0248e91152217b412f851d011e1a7c07f80a68093328457b858d196e36e4088821700920aec07c843d066e0a140ff83771d9a021c025807b040d021628a8b0715ee15b4582849302862bdc316897900d22c1c5568b0506261a042ff817502ce06d40d8842080f32bfc0028007160501ce57d82a1007613c2038c00f15fd01860f4872b017901364ab81a6808312841b6403d8e4a2c1a01bc5af107a1b0201ac1ef1609007e5258098803b2c1424684ab0895003e23c8b03003e0074582804106260fec0a78191031e089c337849303ca00dc556800f15f60f2c01a80b500f201c402685aa806b06440c7822707f600dc2cd812f0079007e020801f160605640458036803f0104581801d1e1e36e40078afd03fa00dc0ac808502b22c14189849305de131c20c83cb1c82044c16882e906e2007c1ac81c6803f01cc69f8d2b02d22bec21786670a8610f465b8061066e00dc0758377155a3c7c76680ef09fa2b14563811d011a00d47978f310da60f7c5108185003d023665b80611b1a2bf457d829f085e34ac69f8651040e328c17b89790b6a292c42186a7116100d675283ab006a04a405c40419496003c57d80370b6a0b3c0e28040809f071414f86470649010614f8324804725fc2da870f0b1e20e42ba80a2801f2c140bf849d007600741e580371606008c1898387009e0234007817b07fa18441a880410bbd008e5818b0502fe127401d8297003a0f2c0398a4b0b6a25fc052886b0c1a22940838023016218e404f81790272069418c85b50a82028457e402380e616d45818a4b12fe00741e5803b014a21ac452860d020e2c140bf849d052e00dc0f9856102ca059c57e8aaf0dc604842a0802308b10236582808d01ee2bf2052c40d02f6217c45d860c8143292c435831704e607840e481670402036a00ec01d15f62c0c14b8b0502fe045204fcb05016a02dc164403f9d1e1ae401f8b0080a33a3c58083ef099e08240c38051027d00fe08586f7013e103c29d403d89260c4c172808106960eda00ec0a5160a0284189803716022c0c249829f003a00f443388690d4e195409585e5007e24c41c981ab06b2014c1fe844a807b2c0401b80a116060a7c00e8b050626124c052897f0b6a02ac249897f0626269c11b85cd038e15d41a983590b020b941a2859b007a04ac2bb826a81572ab4054884308a217d423a83710d7d029658080a1014a2c0a053c75b024502965828313006e124c1fd866f070e0d841a9829f003a064404083b70c8a06ac09580a90739028601b8b0101421dc42cb40a384e608fc06d40a1806e1c6414f86a6813b1bac1db408180be0b9416e4037806e2c12033c74b0be101866c68afd01a219b201bcb07006e0fec5814037806e019c57e806106262c0c05280c280c300dc0308b03160e124c0408491061e21ac1c183850c89019e01b847902662c0a01bc0ab006e196457d403796062c1c0538afd03ca))) (q (q (ReplayFast.packedGroup 6 0xa44004804d0cc201242ba802d02ce14e437881530b950026019800310be39040b1886717b22bfc0028d7703fa32dc3b380b3003a2c0403f8a4d1b7200ac0968085031e15d45818f0f1d9a055c0d3802102620ffc0318f1f12a6252c21b8095003e1b942da800903ce021c074866501fa10f41bb83371caa170c039402b8066000c015886710d22bfc0e582910072000c019885f10d62bfc00281cb052202dc05a8399160610b432b803505ca109c063806c807309fc0b38b0300fa1bc4025402b8066000c57f82910d05007603f8b05005600e40b38bd910ce00cc57f81cb003a08ec30480448073019c03f8039096a000c42f83cb10ce21a457f80570a0e022a02bc86710d2016c045403990ce0072015c03300062bfc435805710be21a4433806100720f2c58185130056008432b8401076100de001808300e200da045cafb0de2012a040c3590139016e019800307962bfc04181fd052200ec1c7805b0c5a15ea03fcb03160a219c435865708960fcc00e4047960a124c33b4037800600cc0e58291000a011c356403380fe2bf402b8033006d01fe582800300fe1922037c00307a601ba03fcb0315fe01f457e854080fb000c14880808027000c009842d029d01ce2ab803e80cf019c58140718b7e000a037c5110205019e09d83ff0add005e00181fc800f001c00b401d800e00745834061800e018202bc00700f901460038050807f001c01f4009800e0022029c00700ad00ce0038032809f001c038404b800e01ba022c00700cd00f600380528073001c025402b800e10e2013c0070089003601e80078072003457d8b03160a0fec001800700e500360018b05001a009c57f400d95fe25d4421800d16022c0c58280dd08f60ebc488853509260fec0278975108600345808b03160a037423d83af122214d40ec83fb1496124c045800306261b6c1f6816700f605cc1ad802b000214fa027ca4b108625d438c84bb02e61a9c36d85b0804f01fc2a98afc801b000c0418b03160a0fec57f800d03b2009c05b804e8117000c1488afe801f003c57d4047892617aa020caff0396162c58240298bd600a41db8041008e0dac2854089881e0dea043cafd1b1a0af2013c291004d021657d82a1026e1722039cafb00e6026a040cafb02fe045202bc19d160d006e00d8af68027004c02b8afe80f701ec57f400d95fe0034073402d805a2bfa02cc059160901fe0e5852a80bf07cc57f4027800a009a010c005004100d618b851e805701fc04486a715fe292c048807f0112017c015829d071207b2007cd2b006900160078004802f005c583406180c22c1a03ecab1160d00260048b06806700cc583407180fa2c1a037c325160d019e17a8b0680bf02a45834053873a2c1a027c00d0589012e16c8b06808b2b1c583403d958a2c1a00fc1cd026900360068b0480370a4403b80b501ad00360068afd0c0e2ac4262400d95fe0034001401790ce0072006c00d0822104c1cc84e109aa0a44276804b0072076403c829500ee01bc15b80450c350036148801b09da013c0068b0103fa00f400b8313003d005e027829103b209f401e815304aa019c0c585f9160500364bc800d0022005a006c29103b200e410f801b001a004c03c400d80a6003403c40538a0a076408f822703a608bc279401b8036014c000801c80a70a440ec852b0109005e1e580830a0a005c02f8053062e123c1718845075a245c39f401d815205c200dc01b003a2c040e8838500be2bfc2cd84070966070200ec01d15fd00e60388004803700e400d8aff003a025c1488b01097e07440c880b709c900e61518afe803b101c0ec808710d6022c42f8721065e2bec00d8291011a29342588039011a12c4526808b080e021c435832f0036003c148885f003a0a9c3908afb17b20764058805d160614040a780810b3604ac03b86a70446023c2e3809315fa2ac432980de807316d404a8afd0a4a025c04c86e515fa1494203801d065e2c0c57e801b054e07640a7854901260644113803904850266169816700f6017c2944097842a2c0a04ac5b50fca17ec16986dd0d4d024e1e3839e811f076437286dd0c560962046c08710d60bcc581408b82b22c0a042c08500f5021e58181990e310206203831700be0204179844507d5019e4bc818880730a440ec803d010a01740b385b501e2019c13e8191160200e42cd805f1606100c55d852c80871bc4021403982560a440ec803d010a01740b385b516020b3c03385b501e214b453380390b6a0cf2042c03d02ce076413880b7016a0e5c2da8b03010a0b4c37286ef013d021652681c0807b076457d83a702fe138c05a803d0e4501ee13f83c9031e0e6203ccaff052206f202dc0e10d1e035a012c0251609014e580822702dd0096217802500b60c64008800d15f6000c0a5817f093a06ec2a68d5303e619a41828afd160e059c55880530ace025c52680bf0e2e038a012cafb02fe000c24e81a3016a00941cc405b885e2bec0bf8003093a068c02b8643004b009402d400994920022034c2910566012449e406195620b64219405d82a609f202dcaff160601661fe855e80af003400a86408057003c015405580aa01240fa857480ab18e40d0401b800a006a022c05d0452011404980950585013e0b38294809702b421840498c7209fa021c6a7004500f657d849d0345) (ReplayFast.packedGroup 4 0x9fc02e8167149608fc02a814d0926107c2258839002616d442f806480270b94040400b800600cc4358b03160a2bfc00b82910082072c03e8317062601ec0b3800b073204b4011400b800600cc57f829103962c1418b807b02ce005c581831300fa010403c812b0085001e00385b5149621ac582831307c5001e019800315fe0a44002808303962c0c35b8afb071a008402085b512fe2c1417784930796292c005803300060f2c5828b0309260bbc57f81cb052200140418223079e217c1cf85ef056e09fc05a80470962001a005c00b002622ec11288a880270d24018801902b2004c0a9818b00a50066019800315fe0a44002808303962c0c35b8afb0082005c2da897f0ae61b1c13f805d02ce14e4011400b8066000c1e58b0509260bbc57f81cb052200140418223071a008400c860f068d00265828003003a2c040048aff05221c14140827512aa002c001803300122bfc0e5897900d1002e0058979003d002e57d817f0076006c00580d90c72169200fc00300662bfc0e58291003a2c0400f827f056e0ab40b381fd001224f431b85a1050209d4382800500861bc4189803d03562c0c2498028803b00740048718803f002431c893c803b002400e828110fa0dca00ecaff160a0c4c01b8b0280132c14019800310ce00745808aff0396)) (q (ReplayFast.packedGroup 3 0x88c1168461092601bc15b8125001a0ab401385b50016292c03e805d038605241f3874f001e001c0d6815b03ce10f40fd8e4105520cdc04983d105f2194478f8ecd1e1e00fa008c0030002002c5818aff016e02d43a240018066000c00580071d1e2c0457f8b0300420a440208005002e16d44bf8db91aee34fc0d68cb702b6079c21e81fb160a072c01280150022016457d8d2b001e1b341bb8001005e3b34720849305ca011c037806b14960edc0648359011201d41118e550492024c2ab8665077e12c437b88a91e3e014404a8108800300cc0018aff00162c0c02c8afb160a0ff400082910082005c2da897f0396) (q (ReplayFast.packedGroup 1 0x4402e807902560014275804e800b00cc0018aff000a35dc6dc8009002e32dc14880411a7e2c14008805f1a561b3401281cb000201ec581807900ee) (ReplayFast.packedGroup 0 0x19800315fe0a440e58b05000201ec0b3800716022c0c02085b500fa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x49008848000040080008000000004000000044020000020000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x49008848000040080008000000004000000044020000020000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x49008848000040080008000000004000000044020000020000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 77, 86, 90, 122, 159, 175, 186, 207, 210, 215, 219, 228, 231, 234] 0x49008848000040080008000000004000000044020000020000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j3.mp hpred)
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
