import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xe21b435865) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1d239c54869)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x10f18d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1322240c809)) (.fork (leaf 0x1762dc598a3) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x19e32c6388f)) (.fork (leaf 0xea1cc32855) (leaf 0x12781e))) (.fork (.fork (leaf 0xa213425845) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1d22a452889) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ce394718c3)) (.fork (leaf 0x114197) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1722d44c839) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1d636c678cb)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1181ed)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1f636c6585b)) (.fork (leaf 0x13625c49883) (leaf 0x10760740c))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x20230440841)) (.fork (leaf 0x16e2cc4b837) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ae35469893)) (.fork (leaf 0x2022043f861) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x10ea1b)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1de3a4738a7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xb6565234)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 1 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d232463889)) (.fork (leaf 0xe21bc3582f) (leaf 0xce595242))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1822844e891) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x11018f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e2344678cd)) (.fork (leaf 0xfa1ec3985b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ee39c6b877)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x1b235c6a8d3)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ba3346284d)) (.fork (leaf 0xee1d439833) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023c4768e9)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1aa2d44a815) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x10915f) (leaf 0x2023f44087d)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x13623c45883) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x106151) (leaf 0x5b036)) (.fork (leaf 0x1822c456891) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1be2844f81f) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xbf57723a)) (leaf 0x202304588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 2 (by decide)),(filled h 26 (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 4 3 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ae33c638c3)) (.fork (leaf 0xfa1b43284d) (leaf 0xca58d240))) (.fork (.fork (leaf 0x2782f03e04007a0e81a01c) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1822844f899) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x15e27c4788b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xde13c1780f)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1ee1dc39837) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x10e1f5)) (.fork (leaf 0x1da2b45282d) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1d639c718a3)) (.fork (leaf 0x1b22e44c889) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x17e2ec5b8b3)) (leaf 0x1f62fc5d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1a23346288d)) (.fork (leaf 0x10c16f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1171a5) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ba3546689d)) (.fork (leaf 0x16a2744a893) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xba16c2a853)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1111d3)) (.fork (leaf 0x15224444809) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x85)) (.fork (leaf 0x1622bc54831) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x1ce38c53867)) (.fork (leaf 0x14227c4b88f) (leaf 0x12363f272))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xba56d236)) (leaf 0x1141bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 14, 62, 94] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 2 7 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x19e334658c3)) (.fork (leaf 0xde1ac2782f) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1c629451883) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b235c64859)) (.fork (leaf 0x1a224447889) (leaf 0x131832))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xde19c17827)) (.fork (leaf 0x17e2e45b837) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e234467891)) (.fork (leaf 0x102a03) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1da39452865)) (.fork (leaf 0x1422744d88d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xb255d2b8)) (leaf 0x17a2d45683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1f63d479873)) (.fork (leaf 0x1131a7) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1348b8))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x17a2d44e895)) (.fork (leaf 0x1f22e45b899) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x15a2744888d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xe615429813) (leaf 0x640a813024043084)) (.fork (leaf 0x16e2d4598a3) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1d239c72869)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13c848))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xc357f23c)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(prev h 0 5 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 5 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ce324638c3)) (.fork (leaf 0xfa1b43584d) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x10e1e9)) (.fork (leaf 0x14227c4e891) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1be35c69897)) (.fork (leaf 0x19e2444788b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xba1340e80d)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1de37c6788f)) (.fork (leaf 0xf21dc39837) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e6394718c3)) (.fork (leaf 0x1b22644b889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xda1a432863) (leaf 0x17e2dc578a7)) (leaf 0x1f62f45d8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1a23346588d)) (.fork (leaf 0x10416f) (leaf 0x124898))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1e23bc738af)) (.fork (leaf 0x16a2b452825) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c23746a8cd)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x10960b264))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xba16c2684b)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1e635c698c3)) (.fork (leaf 0x14624c41803) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d239c53867)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0xb8569236)) (leaf 0x17e2ec4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 2 3 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1b234464889)) (.fork (leaf 0xde1ac3384f) (leaf 0x122894))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1c22844e821) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1c23646b8c9)) (.fork (leaf 0x11718f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x14227c1081f)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e2344678c9)) (.fork (leaf 0xfe1ec3585b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xde14427847) (leaf 0x112a23)) (.fork (leaf 0x17e2c45788f) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1d239452865)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13783e))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x1f63cc758e3)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1da3746688d)) (.fork (leaf 0xe618c29833) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xb613425843) (leaf 0x2023c4748b1)) (.fork (leaf 0x1ce2dc53827) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1be36c6789f)) (.fork (leaf 0x16e27c4c897) (leaf 0x10de14426))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1da3345688d)) (.fork (leaf 0x1822e45b8a9) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x19a2444688b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x79072)) (.fork (leaf 0x1e22c456831) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1be27c4d81f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0xc157b2f4)) (leaf 0x1c631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(prev h 4 7 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ae33c63847)) (.fork (leaf 0xfa1b42682d) (leaf 0x121812))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f63bc7586b)) (.fork (leaf 0x14227c48821) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x19e27c4780f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x104177) (leaf 0x1288a0))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1d2394718a5)) (.fork (leaf 0x17627c4e89b) (leaf 0x13683c))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x1be35c678c7)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ba3446684d)) (.fork (leaf 0x1021c437831) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1de39c6786f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fa3746689d)) (.fork (leaf 0x1aa2744c895) (leaf 0x133836))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xea1cc32863)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1aa34c62895)) (.fork (leaf 0x1922a444809) (leaf 0x12c828))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x4f01e)) (.fork (leaf 0x1622bc48831) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1ce31c53867)) (.fork (leaf 0x1be2844f88f) (leaf 0x125643274))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xbd5732e4)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(prev h 3 6 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1d6334658c3)) (.fork (leaf 0x1de1bc3382f) (leaf 0x123896))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1b235464859)) (.fork (leaf 0x16228448889) (leaf 0x105e04406))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1622b41882d)) (.fork (leaf 0x1ee2e45b897) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e2344668c9)) (.fork (leaf 0x1021fc3b86f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1f63cc758bb)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d239c718c7)) (.fork (leaf 0x1ba2744d81d) (leaf 0x1388c0))) (.fork (.fork (leaf 0xee1a433827) (leaf 0xb4561234)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1be3446788f)) (.fork (leaf 0xf21d439865) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1f63cc69873)) (.fork (leaf 0x1722a453889) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x202384688a1)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xe619431823) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1822e45a839) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x15a2744680d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x12620c09803)) (.fork (leaf 0x1762d459893) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0xc4d82302)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(inc h 1 2 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(prev h 5 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1181c5)) (.fork (leaf 0xda1ac3284d) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f23a4728c9)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1be35c698c7)) (.fork (leaf 0x13e2444788b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x19222424809)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x19e32c4784f)) (.fork (leaf 0x1ea1d432855) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1d22c454889) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1d6394718c3)) (.fork (leaf 0x1422644b889) (leaf 0x13583a))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1da394568a5)) (leaf 0x3703e0600b916c2a04c038))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1d633c6588b)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x16626c49883) (leaf 0x1328b4))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xea1942a845)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1b635c698c3)) (.fork (leaf 0x14622c41803) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1822c4578ad) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x139842))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x11b806)) (leaf 0x17e2ec5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1b232462889)) (.fork (leaf 0xe21bc2782f) (leaf 0xcf597242))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1e23b4758e5)) (.fork (leaf 0x14227448821) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1b235c6a899)) (.fork (leaf 0x11318f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1a233c66851)) (.fork (leaf 0xfe1ec3986b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x3ec3f87c0f71e43585b076)) (.fork (leaf 0x17e2c4578a7) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1da3a472865)) (.fork (leaf 0x17627c4d893) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1d239c728e3)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1da3346284d)) (.fork (leaf 0xf61cc31833) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023c4768b1)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x10e195) (leaf 0x10d613424))) (.fork (.fork (leaf 0x10c15f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ba3646a855)) (.fork (leaf 0x13a2444688b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x10c151) (leaf 0x6a054)) (.fork (leaf 0x1e22c456891) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1be27c4d88f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xc05792f0)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(low h 123 [124, 121, 127, 107, 91, 59] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 5 (by decide)),(filled h 41 (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(prev h 4 5 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ce35c638c3)) (.fork (leaf 0xda1942682d) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x10213d) (leaf 0x1f63b47586b)) (.fork (leaf 0x1822844f891) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x19e2bc4788b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xba1540e815)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1ee1dc33837) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1da2b44682d) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1e639c718c3)) (.fork (leaf 0x13e2744d893) (leaf 0x11562326a))) (.fork (.fork (leaf 0xea1a432845) (leaf 0x1ba354668c5)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1da374688cd)) (.fork (leaf 0x1021c437869) (leaf 0x12581a))) (.fork (.fork (leaf 0x109147) (leaf 0x1de3ac678af)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xf61cc2d853)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ba35469855)) (.fork (leaf 0x15226444809) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x87)) (.fork (leaf 0x1822c457831) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1de39c53867)) (.fork (leaf 0x14227c4b81f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xbc5712e0)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 3 4 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d633c668cb)) (.fork (leaf 0xfe1bc3382f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1da3ac668ad)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1f23646b859)) (.fork (leaf 0x16224446889) (leaf 0x105603262))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x620bc1682b)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1a233c48851)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x13a26c4a81d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xb355f2bc)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1a233c6588f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ea3cc59873)) (.fork (leaf 0x15229c52889) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x116a2b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x110619268))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1ea3545a895)) (.fork (leaf 0x1822e45a8a9) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x19a2b44888d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1be27c4781f) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xc3d802fe)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(prev h 0 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(prev h 5 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ce33c648c7)) (.fork (leaf 0xe21b43284d) (leaf 0x120890))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1de3b47586b)) (.fork (leaf 0x1c22844f89d) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1be35c63897)) (.fork (leaf 0x19e27c4888f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xda1341680d)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1de33c4784f)) (.fork (leaf 0xfe1dc39837) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1ea3545a875)) (.fork (leaf 0x1da2b45288d) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1722644a889) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x1ee39c5b8a7)) (leaf 0x17e2ec5989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x19a32c4684d)) (.fork (leaf 0x108a0f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1de3ac738cf)) (.fork (leaf 0x10e1a5) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1c23746689d)) (.fork (leaf 0x16a2644a893) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1e635c69853)) (.fork (leaf 0x18628c41803) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023e460881)) (.fork (leaf 0x1822c4578a9) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ee39c71867)) (.fork (leaf 0x14227c4d897) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xb956b236)) (leaf 0x37c3f8600bf16c2b84f03e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 2 5 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1d236464889)) (.fork (leaf 0xfe1bc3584f) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1101a1) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1c23646b859)) (.fork (leaf 0x14224447889) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x15a29416825)) (.fork (leaf 0x17e2e45b897) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1c234467891)) (.fork (leaf 0x1f61ec3985b) (leaf 0x129822))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1622bc4782f) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1da394628a5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xb155b2b4)) (leaf 0x1822f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ba3344684d)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12689c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x10d1a7) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1be35c6789f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x10e615428))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ea35462855)) (.fork (leaf 0x19a2744688b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x610a212422843084)) (.fork (leaf 0x10e1b1) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1d239c728c9)) (.fork (leaf 0x13e25c4781f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0x11e88c)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 0 3 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1a232463889)) (.fork (leaf 0xe21bc35867) (leaf 0xcd593242))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1c22844e899) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1308b0))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x4207c0e81b)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1a233c668c9)) (.fork (leaf 0x1021e43b869) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ca38c62865)) (.fork (leaf 0x1762744d893) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x1ee39c6b8c7)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1da3446684d)) (.fork (leaf 0xf61dc3a873) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1de33c5786f)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3b83f0700dd1b43506605c)) (.fork (leaf 0x1aa2d44e895) (leaf 0x10c611266))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x2023c440871)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ea35469855)) (.fork (leaf 0x13623445883) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x102151) (leaf 0x5702e)) (.fork (leaf 0x1e22c4568a9) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1be2fc5089f) (leaf 0x125e44274))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x11d80a)) (leaf 0x2023045c8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 110 [109, 112, 106, 102, 126, 46] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(filled h 22 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1b633c658c3)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xca13422843) (leaf 0x10f1ed)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1be3746d85b)) (.fork (leaf 0x1a22c448889) (leaf 0x106e06262))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xee1cc1b833)) (.fork (leaf 0x17e2dc59897) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021fc3783f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1d239c71867)) (.fork (leaf 0x1ba2744681d) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0xb5563234)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1de3446788f)) (.fork (leaf 0xfa1d439865) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1622a452889) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1d639c728e3)) (.fork (leaf 0x10d197) (leaf 0x11161b268))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1722d454839) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1be3646b8d3)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x18620c21803)) (.fork (leaf 0x1762d459833) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1f23a473869)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x11f88e)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(inc h 1 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x10f1c5)) (.fork (leaf 0xe21b43582d) (leaf 0xc758723e))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1e23a4728c9)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1be3646b897)) (.fork (leaf 0x11218d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x15222414809)) (.fork (leaf 0x1762dc59893) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1be33c6588f)) (.fork (leaf 0x1ea1d439865) (leaf 0x12789e))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1722c454889) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ce394718a3)) (.fork (leaf 0x13225c4a889) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x17a2d4568a5)) (leaf 0x1f22e45a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1b633c6588b)) (.fork (leaf 0x2dc3b83806f0d41982702e) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x16625c49883) (leaf 0x132834))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xda19426845)) (.fork (leaf 0x17e2dc53897) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ae35469853)) (.fork (leaf 0x12622c41803) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x110a1f)) (.fork (leaf 0x1622bc568a9) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xb6d66234)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(low h 55 [56, 53, 51, 39, 23, 119] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 1 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1a232462889)) (.fork (leaf 0xe21bc3382f) (leaf 0xced96242))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1c22844e891) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1f23646b8d5)) (.fork (leaf 0x11218f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1a233c66891)) (.fork (leaf 0xfa1ec3585b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1762744d81b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1ba36c6a8d3)) (leaf 0x17a2ec5a83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1da3346288d)) (.fork (leaf 0xea1cc29833) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023c4768d1)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x10d613266))) (.fork (.fork (leaf 0x10aa13) (leaf 0x2023fc4087f)) (.fork (leaf 0x1722dc5a899) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x109151) (leaf 0x5d03a)) (.fork (leaf 0x1822c456831) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13b846))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xbfd782ee)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(filled h 28 (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 4 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ce33c638c3)) (.fork (leaf 0xfa1b43282d) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x2782f02003d0740d01601c) (leaf 0x1f63b4758cb)) (.fork (leaf 0x14227c4c821) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x19e27c4788b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x420740c815)) (.fork (leaf 0x1722d452895) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfe1dc33837) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1da2f45682d) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1d639c71863)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x114e22442))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x1f63cc5d8b3)) (leaf 0x1f62ec5989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1a23346284d)) (.fork (leaf 0x1021c43786d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x28c3183305609c12023806) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ba3546685d)) (.fork (leaf 0x1aa2744a893) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xea1cc2a853)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x19224444809) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x7)) (.fork (leaf 0x1822c457891) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1be2844f897) (leaf 0x13a844))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xbbd702de)) (leaf 0x1161bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 22, 14, 94] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 39, 43, 51, 3, 99] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 3 3 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1b633c668cb)) (.fork (leaf 0x1de1bc3584f) (leaf 0xd259d338))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x16629c51883) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f23646b899)) (.fork (leaf 0x14224446889) (leaf 0x1318b2))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xee19c1b827)) (.fork (leaf 0x1722dc53897) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e234467851)) (.fork (leaf 0x104a07) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x15e29c4782f) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ca31452865)) (.fork (leaf 0x1422744d81d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xb2d5e2ba)) (leaf 0x17a2d44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1be344678cb)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1161a7) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x10b12b) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1ba3544e895)) (.fork (leaf 0x1722dc4c839) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x19a2744888d) (leaf 0x12e82c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16e2d459893) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e23a4738c9)) (.fork (leaf 0x17e27c4781f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0xc357f2fc)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(prev h 0 6 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 5 (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(prev h 5 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ae33c648c7)) (.fork (leaf 0xda1ac2682d) (leaf 0x120810))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1101e9)) (.fork (leaf 0x1822844f89d) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ee35c698c7)) (.fork (leaf 0x15e27c4888f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x13a2340e80d)) (.fork (leaf 0x16a2cc52895) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1be33c4784f)) (.fork (leaf 0xfe1dc39867) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1da2c4568a5) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e6394718a3)) (.fork (leaf 0x1422644a889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xd219431845) (leaf 0x1de39c578a7)) (leaf 0x1f62f45d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1ba3346584d)) (.fork (leaf 0x10716f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1e23bc678af)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1c23746a89d)) (.fork (leaf 0x13a2644a893) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xbe16c2784b)) (.fork (leaf 0x17e2dc4b837) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1e635c69893)) (.fork (leaf 0x18624c41803) (leaf 0x12b826))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x2023fc60881)) (.fork (leaf 0x1622bc56831) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ee39c718a7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xb8d6a236)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 2 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1d234464889)) (.fork (leaf 0xde1ac3382f) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1c23646b899)) (.fork (leaf 0x12223c46889) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xda19416825)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1a233c64851)) (.fork (leaf 0xf61cc3585b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x2023e47b8e9)) (.fork (leaf 0x17e2c45782f) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ea3b472865)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1378be))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xb0d5a2b2)) (leaf 0x1822f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1da3746684d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12681c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023c4688b1)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10e615266))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1822e45b899) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1ea3746a855)) (.fork (leaf 0x15a2744688b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb615429813) (leaf 0x2102202402803004)) (.fork (leaf 0x3603c0588ae1582a048030) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1f23a4738e5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x11e80c)) (leaf 0x1c631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 0 2 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 88 [87, 86, 84, 72, 120, 24] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x19231c62889)) (.fork (leaf 0x1da1b42682d) (leaf 0x121892))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1822844e899) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x19e2bc4780f) (leaf 0x130830))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ea2d452895) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x106a0b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1ea39471865)) (.fork (leaf 0x13e2744d81b) (leaf 0x1368bc))) (.fork (.fork (leaf 0xea19422825) (leaf 0x1de39c678c7)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1da3446688d)) (.fork (leaf 0x1021c434851) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1de39c5786f)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1338b6))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xee1cc33863)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1aa34c62855)) (.fork (leaf 0x11e23445883) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x5602c)) (.fork (leaf 0x1e22c457831) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x14227c4781f) (leaf 0x125643484))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xbdd742e6)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 3 7 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1d63346588b)) (.fork (leaf 0xfe1bc2782f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x10e1ed)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1b23544c859)) (.fork (leaf 0x1a228448889) (leaf 0x106605262))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1622bc1882f)) (.fork (leaf 0x1722dc4b837) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021fc3785f) (leaf 0x12a824))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1d239c718a7)) (.fork (leaf 0x1ba2844e88d) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xb4d62234)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1be3446784f)) (.fork (leaf 0xf21d439855) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1d22a453889) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x14227c4e89b)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x19a2744680d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x14620c11803)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x11f80e)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 1 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ae324638c3)) (.fork (leaf 0xda1ac3282d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x14227c4e899) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x15e2444788b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1722d4598a5) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1de33c6388f)) (.fork (leaf 0xf21dc39867) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1d22e454889) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d6394718a3)) (.fork (leaf 0x1722644b889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1ea3945a8a5)) (leaf 0x1101b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1d633c6584b)) (.fork (leaf 0x10116f) (leaf 0x124818))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1a62cc49883) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xa213c2684b)) (.fork (leaf 0x17e2dc53837) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1b635c69893)) (.fork (leaf 0x18622c41803) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1622bc56891) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ee3a473867)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xb7d68236)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(bitC h 27 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 2 2 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1d232462889)) (.fork (leaf 0xfe1bc35867) (leaf 0x122814))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1822844e821) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1b235c6a859)) (.fork (leaf 0x11518f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1422741081d)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c2344678c9)) (.fork (leaf 0xfe1ec3985b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1111f7)) (.fork (leaf 0x1622bc5388f) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1d239462865)) (.fork (leaf 0x17627c4d88b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1de3ac738e3)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x19a3144684d)) (.fork (leaf 0xf61cc29833) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023c4748d1)) (.fork (leaf 0x1ce2bc53827) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ae2644b893) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1722dc5a839) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x15a2444688b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xb615429843) (leaf 0x6b056)) (.fork (leaf 0x1622b448831) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x17e27c4d81f) (leaf 0x128649276))) (.fork (.fork (leaf 0x105169) (leaf 0xc0d7a2f2)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(bitC h 58 1 2 (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(bitC h 51 0 2 (by decide)),(prev h 4 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1da1b43284d) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x10b13d) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1c22844f891) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x13a2540e815)) (.fork (leaf 0x17a2d452895) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x128820))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1e639c718a3)) (.fork (leaf 0x13e2744d88b) (leaf 0x115623444))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x1ea3946a8c5)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ba3446688d)) (.fork (leaf 0x1021c437851) (leaf 0x12589a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1de39c678af)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ba3544e85d)) (.fork (leaf 0x16a2744c895) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x20238440861)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ea354698c5)) (.fork (leaf 0x19226444809) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x4e01c)) (.fork (leaf 0x1e22c457891) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1ee39c53867)) (.fork (leaf 0x17e2844f88f) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xbcd722e2)) (leaf 0x2023045f8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(bitC h 29 0 5 (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 3 5 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x19e3346588b)) (.fork (leaf 0xde19c2782f) (leaf 0x123816))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1da394668ad)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b235c4c859)) (.fork (leaf 0x1a224446889) (leaf 0x105e04262))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xde1ac1782b)) (.fork (leaf 0x1722dc53837) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1c2344668c9)) (.fork (leaf 0x1021fc3d86f) (leaf 0xeadce252))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1ba2744d88d) (leaf 0x138840))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x11a804)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1a233c6388f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1622a453889) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x2023846f8a1)) (.fork (leaf 0x1ae27c4b817) (leaf 0x110619430))) (.fork (.fork (leaf 0xe619431843) (leaf 0x1be35c4f897)) (.fork (leaf 0x1822e45a899) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x19a2b44e88d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x11620c05803)) (.fork (leaf 0x1762d4598a3) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e23a473869)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0xc4581300)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(prev h 5 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ce35c648c7)) (.fork (leaf 0xe21b42682d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1f63b4758e3)) (.fork (leaf 0x14227c4e821) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ee37c6b897)) (.fork (leaf 0x19e2bc4888f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ea2d459895) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xee1cc33837) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xda17426845) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x15a2944682d) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1d639c718c3)) (.fork (leaf 0x1722844c889) (leaf 0x114621440))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x1722dc5a8b3)) (leaf 0x1f62fc5d8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1da344668c5)) (.fork (leaf 0x10a16f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1de3ac738af)) (.fork (leaf 0x1111a5) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1aa2644a893) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1a233c2884f)) (.fork (leaf 0x16e29c4b837) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x3a43c86d0d41a630849052)) (.fork (leaf 0x13224444809) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x5)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1be2844f89b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xb9d6c236)) (leaf 0x1121bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(low h 105 [106, 109, 97, 121, 73, 41] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 2 6 (by decide))⟩,(bitC h 30 1 2 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfe1bc3582f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1da3ac728ad)) (.fork (leaf 0x14e29451883) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1f23646b8c9)) (.fork (leaf 0x16224447889) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1c234467851)) (.fork (leaf 0x1f61ec3585b) (leaf 0x1298a2))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x2023e47a8e9)) (.fork (leaf 0x17e2bc5388f) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1da39462865)) (.fork (leaf 0x1422744d895) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xb1d5c2b6)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1da3344684d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1ee3d479873)) (.fork (leaf 0x1111a7) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1be35c6785f)) (.fork (leaf 0x16e27c4b893) (leaf 0x134838))) (.fork (.fork (leaf 0xce19431823) (leaf 0x1de33c5788f)) (.fork (leaf 0x1722dc54839) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x19a2b44688b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2402803004003004)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1d239c728a9)) (.fork (leaf 0x17e27c4b81f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0xc2d7e23c)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 0 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(inc h 5 3 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b232463889)) (.fork (leaf 0xe21bc3584f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1d638c6586b)) (.fork (leaf 0x1422744c821) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1c23646b8d5)) (.fork (leaf 0x10d18f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xba16c0e81b)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1c2344678cd)) (.fork (leaf 0x1021e43a869) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1ca38c52865)) (.fork (leaf 0x1762744d88b) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x1a233c668cb)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1a23344684d)) (.fork (leaf 0xee1d439853) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x114a27)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x10e1dd)) (.fork (leaf 0x16a2744a815) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x10115f) (leaf 0x2023e440879)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1aa34c4a855)) (.fork (leaf 0x19623445883) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x104151) (leaf 0x5a034)) (.fork (leaf 0x1622b454831) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x17e2844f81f) (leaf 0x126645274))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x11d88a)) (leaf 0x2023045c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 0 (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(filled h 25 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1d633c658c3)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1121ed)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1be36c4d85b)) (.fork (leaf 0x340580a012223846010) (leaf 0x107607262))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x1722dc1c837)) (.fork (leaf 0x16e2cc53837) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xde19c31827) (leaf 0xb5d64234)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1a233c4784f)) (.fork (leaf 0xfa1d439855) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1722a452889) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e639c728e3)) (.fork (leaf 0x111197) (leaf 0x11161b434))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1f22e45a899) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b235c69897)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x12222408809)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1d239c64869)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xc658523e)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 1 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 6 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15e4573439395b61e9456d84f7146a1a62046c08d0ac22b921c8c3a5075a01a41e981d0871b076431d8634871724645ce89168713073c570437f91de2e8447841ad835a2b721bec77506c10dbe4498b9b112d0d9e4ca899703950d86451889d03a50d7e4238a4d111d0d6e2e28ad686ab0dec1a8c48f08d50d362488aa315c10c76490831c86970cf4191431f830223d418ec92503a50c5e2e48ad6862b2b842478313813a07ba188c0ff0202074217fca8d150211ca17cc8bd1182072a17bcae103f22ccc0fa418195ca23c40c088f485eb09ac12442cf85920b3c0e842f383ae2b64041808703a2009401480fa85e33dc47c04237846e3742177c2371b9d0bb611b8dcc85d708dc6e542e9846e37220f6c1ed19c90b9e0f68ce285c707b467042df83da337a16ec1ed19b907ce0f98cd6859b07cc66a42cb83e6334a162c1f319a10afe0f98cce83ef07dc65c42bd83ee32da15dc1f719690ac60fb8cb2855f07dc65842a9801632a2153c22b18a10a6e1158c4e851b08ac62642858456312a13dc1ff185d086e10d8c1e84eb086c60e422184423042116c221181d07ee600822d03f62fca133c22d17dd097e568880084bb2b44325425b95aa15ea12ccad50a39095e56884fe84a72b4427e425195a6094a09dcacf0275011e56780468497205c4ed4249866a0c8a11dc067039108e607a8ad8846f37140008dc6846732ec3248cbc835306a456e42238112020a013c299004e0a8210ccadb0d3e2d9434e4203984e30a40fec55f15bd07de65681d9195d07ce6658ccd02a72b740a9866915c107c665d8b2d197907b666c81dd19b503a62d18ae281cb326464b8c6b164e31b2005c00b1926320a005c23301ca08ac6298225188a088c61a821b184a03a40f881f303ee07f40f6800b1efe3df45da400b80162f0a0f6c1ed17a107f61018bda83ef07f45f441f383ee2fe20f8c1f1181103a610c8c1681cb08ac11281ff043608846338c6918aa315c6288c41188630dc6188c1f182203a40fd81f317e22fcc5f68be101ca2f7a074cc0117f603a456c4233845608940ff8c7d18fe31ac636823118c631446218c2f184e2c5c614423198da31ac62a8b2118ad08b61168bdd03aa2f7a116c1f317c108ae62381db189108960ff8223186507fe112822b03fe07ec0f98c03180a2ff45f88bf317da2f840688bde84570884609422584363082111c2230442086460a42238436308a110cc0b0006303210dcc1903ae306a10cc1f103fe301a0f8c1f703e22fda0fbc1fd03ee2f9a0fec20303fa2f62101c20304323df47bd8bb28433002c5e0420383da2f3a0ffc1f103f62fd20f8c1f703e22f920fbc1fd03ee2f5a0fec1fd03fe3dec7bc8bb083ff002c5df41fd83da2f320fdc1f103e62f8a0f8c1f703e22f520fbc1f703f63de47bb8bae83f7002c5de41f783da2f2a0f9c1f117a607cc0fb8f751ee62eaa0fbc00b177107ce0f68bc683e307c40f98f771eea2eb20f9c00b177507c65e481ed95a62f12005cacf176d00260048b63001507ae0048b61001507a60048b5f001507960048b5d0015077e0048b570015001e0048b41001500160028b05000d07760028b03000d076e0028b01000d000e0028aff000d00060008afd000507660008afb0005075e0008af9000507560008af70005074e56a8ad115e107465698acf15dd072e5688ad515d907265678ad315d5071e0058acd001107160058acb0011070e564800a837f2b1c00541b1955e002a0d3caad00150696533800a8347298c00541a194c2002a0cfc9790015066e4bb800a833320b400341979056001a0c9c829000d0646413800683032094003417f9046001a0bbc821000d05d640f800682e7206c00341718fde000a0b4c7ed000505863ef800a82bf1f6c005415d8fb2002a0adc7d700150566343800682af1a0c00341558d02001a0a7c67f000d052633e8006828f19ec00341438cf2001a0a0c677000d04fe33a8006826b18cc00141318c62000a097c62f000504ae2c880068253163c00341278b1a001a092c58b000d048e2c480068243161c003411f8b0a001a08ec5450005046e29d8006823314e400341178a6e001a08ac535000d04362998006821314c400340fd8a5e001a077c52d000d03b6295800681d7138400140e789be000a072c4dd0005034626d8002819f001c26c8004819b001c26b80048197001c26a80048193001c26980048187001c2688004817f001c26780048163000c2668000815b000c26580008153000c2648000814f000c2638000814b000c26280008147000c2618000814312ec004409589720022048c49f0011020624e800880ff116c004407d88b2002203dc457001101e61b3800880ef097c002407584ba0012039c233000101c6118800080df08b4004406d84560022035c15d000901a60ac800480cf04a40004065824e0002031c1230001016e08e800080ab02a40024053814e0012027c0a5000901360508004809301f4000403780f60002019c079000100be03b8000805b01d4000402b80e20012014c06f0009009e0358004804b019c0024023805e0002010c0270001007e0028023000d00760028021000d006e002801f000d0066002801d000d005e002801b000d00560028019000d004e00080170005004600080150005003e000801100050036000800f0005) (q (ReplayFast.packedGroup 6 0xd561aa8ae88b4b2b5c2e18b73062d168e56f872716ea1c92237cae908dd03d607a80f8877f0efc571447388e62ba22cdc46b15d111d623a8ae88b331d6457045978eaa2b822cac72315bd164e3908ade8b231c9c56f458f8eae2b822c6c75315c1162e00387e28b131a8456d430186022b922c3c0010fe107a60f48ab0896b001441741eb83d612d206ec0dd15ad16162e08ad68b0716fc56b457d8b862b5a2bdc1db0b2515e647b8ae48aef2464573457592262b9a2b8c91b15cd15be4798ae484b7027c12d456b82a62b543354569800208d22b2c8f515c914fe001853e83bf077c4bd456383b204b2181c30315c90c1e1838ae4860b0c14572456183ae020a070c0e115ad157e06c8ad68a9b036c56b40df81be2b5a018c1d5006106ae0d58adc831b063456d4187830e2b6a0c1c18315b506260c48ada8317062c56d454b83b218d20fac1f515c108be003822e8a8f1a7c56d45458d322b6a2a1c91715cd15064888ae68a7b29ec574453b8e3e2b7a079c0f315b103c60788ad888db11b4574438b87162b9a29cc1d70a910aee3ca8ae2851b2b6c09c813f025e0972110c2bb051a32846518c99192e039429c828d194203946518c83190e31c41108c5501d2315a29ccad7020e32046438c710442315405b8c56851b0a3464145379d12116c7454185830a2b6a29ac0bb01720722299cad70f3e15741ad453195b612e41f786e70639051656e8145036606ba1bac375039103de07b8ad88a1b14345ff428d851a322a1e6c3cd1e9114be1e68f468407080c61544fd89fa30ea296cadf0ab614ae56f87630e4514767928a511e4d0b4671a82d11c6d146e6b787671ae1146656f87610c821c9a28bce89124e3a2a28ac00503a1144e6d581ff1b5114466be8d7f1ade35c46b18b3f1ab5143e71a88a51c6d138e1908b1f0655035e56b80d9163a035a1e9c2a116120a72030c06115b10d460ff8add15b210dc02f81a8861b053456e42a9864e2d24190429b9246247c57a427b917e08c61a88ae8845709041e983a8844f091424083a4844b10c40b383fe83ff2b641138adc83ef0c344938ae483e70dc420283a483e3075427141ed95be1c9c5c3872281c718fc38f40bd95c219743b08754801707c428781ed03e6086c66481f7053609ec00581ff044a08ac6548cab0462038c62b8c551932325c6138c29017a16bc56b40e3985e310c1548c55192e30dc0718ad88553314461f8c4f18ca31e46418c8e84f709ec62f82a901ca31d214dc2a901ca0a6c63c8c91001632aa287cce719e107c66828d030a1e33cc0f88cf48a1f086c66282cd05ce0af66738cee84370af4287828d1922086c14d8c7a8a1f329c1468c8b19050a3610d8c7718ea08c4110c1fb18b5086e0fd827b18c107ee146850f0a22086c110850d03f514461018c2c8a1f13f461e450d95b22fec0308bfc8a1736dc0038db88a0f37c40028df28a0b37fc1378e0086b32b6475d83591d79120e78d84171e390f361e68f4509063d0a1e6c3cd15d10a9e7b081eb1ec500267b480091ed50a6e13d8c65054e13f41128c4084f70a6c282820304f5141627e8c3e8407309c56f8c290406023456b450395ce378c40c8de483df07bc57044ff8c8e1c7a27ecc37013e30e227acc971932189430f81d289d338bc7218e451c6a38dc7148b4f1c41139e27585c089c3074c26fc1db03a113763b1876106c11366000826909b1134645384d089b729145148a2289b308f411a44d78aae1ca226ac72515bd134e4ff89e487b33bfc1ec8f0089a322b40e944cf945e288a266c33d098d132e0a9809f0e9e07ba264c835145a288a263c841108e0c8a262c4bf0eee0e82261c8ef15c9130638e8ade897f1dec3bf8360897b0b6416981d083f307e4570447188e22ba225dc985130e072a25cc69b15b512de1508027075a0e9403a84b6807b0c4401e80da896f01a40e844a98f3e1e743d18ad715b6010406d44a5902e246a251c5c715ad127e0208ada893b20fc42281ca892b02bc56c406180c22b721c3c3d307aa07421c2c387070a0722249cae511ea2e5c47b448b91e22b920cccae712360664488447b8c42188c57a446993de27ac4f489ed03a6186c233c61d15e9119677f89f11e01118e49c893b03a5118609b839e88bf0f5409b83aa84bf2b940c088f1048e097a104cd6f041235c222ec6270c522bd21e6cf431e8a0f345418ae488b724dc49881d288b31dc457a445793e627e457a4455922a2b9a229c991131e072a228cd211a6d03e607c8ad8889323e4572417186d605c2221c91b16f22462220c815039510f656b8129024e16fa21dcadd035e2cc40d6443993be2e6c4f141e59e5e0794798419982460662219c37108e910b677f8f0113fe28040e940fb95b2087c07d442981f62b62212c7a515c5107e0e987fb11f103d656c8b1901e9027e04f8ad8883b3964737441b9d8e077c76444039e9e100a207c75b15c110261b8846c878f0f1c7ac4403878e3d5a200c9eb13d22bd20b8c48108e904c60b8813087f32b6c3d283ef95b61a6c0a4869887d32ea451143db9dfe0f5c78043cd9e8612147a243c79ea607a47aa43bf97261e520d7c1af15b90ed6094814f03a50e8644f88a115e904c609881ca873f0ea45a283aa833306640e942019ade08046b8439791222e7c447431f863e2b9204fc09f15c2) (ReplayFast.packedGroup 6 0x1a5e3b28af48d1b3a0474b4085810a158202ec35315b100d602e80348d172b9c405857103262262344c36103a6202c44c468795ce2de42b686668d0b0ce419146838a8a04542a346819dce19fe77b8f068cfb0d4c271467b902e293444c41f783ee074233cc5c109f20f1c2e182bd080600221e7c3cf15e519de3b181d28ceb0c9c5a583228ce335346b1466f8aaa14e2335c13f0b4519a6320853a8b1f1d8c2b6858e8ccf2b9c18e81d3101615c2332c5510a71107e572831f063a156c20f4661863a074c3fd85788cbf101c112465b95ca1ffc545848a8cb32b5c4a884f70cab2b5c2ae87af0b091216546848515c9049e29d812709a9194e45988af15e902d605980b50391194652c8431111d193e1c7839d08e9193620580410531192e0e781cd0c1d190e32e8598831b2b6c0c38b2b031918361b0876d0c1918f627681f08c73074c1b0880d113118d632285928c6726044c181ca82572b942ad859502561592318c9ed13de074a1bac1fd15ad0dce1b98374806b00d405a8165006105c60b88ae88c5f073c0e681c8847f08fc2b4462d847a07240998379039a18660a585628c2f0e0c1c081c8836f060c59a8184836706cc0db81d08c2b091420a82988c27120423b461195b600fc0db81888c1f09f413f81c88c1b0e843b483608c1720442c3460995ae038458a854c8c0f3b8477a46059dc23bc2175ced71d660baa301ce8f1d4118067318e788bff38ec728427584ea38922dfce111c49142e7088e2a8a0b142c28245bd9aea36222ddcd751b1d16e62a48d5e8b6f35246af45b59a923592286c50d1a6d0abe1578d128b6733e46894513855e3432283ccf91a19140e28185bf1d45140e28185bd1d21140e28185bb1cf5140e28185b91cc9140e17485b71ca50ba616285131c790b1613a85071c4d09d62818275058a0ba46ed45038a06384a13ac5b104ea16d46d045b18b5216cc6c545a98a9e16c46bb454f8a9216a46b045498a92153c6a545498a1a152469c450d85ba143469142dd855e0b74687422383ae088a157c2bf055e33ea01ec019002e2b5c057803c86bb036c1ae44e185b222ac45a82d309c114a63ea85288a4f25d429345fd94be19c2292ca5f0a4917ee5548aa68aff2aa44684521955219ba259caa90c9d12c6554857e89372b0c5054499958618b2241cac30a4111365608a9088972b0437643e7958219321b1cac1147508a6560895e842f08a410b404b8452012a12ac36304a90f36226844a85e3126c1f342cd8966126210ac4b1042907ee0fd82cc845b07ec643822d0906327a15fc1fb057e0bc464441e583ca0f322e2c1e50b8917062e085c48bf33bf478645f79df63c322facefd1e1517ce77d8f0a8be33b7477645ef9dba3baa2f6ceab05dd17ae7438e9c8bd33a1474e45e79d0e3a6a2f2ce851d35178e72c8e708bc3396c73745df9c62391a2eece331c8d176e7188e488bb338cc72445d785c6387211bcd95046d17566cb82368ba735b46c045d19ad636022e7cd6d1b05173669f8d548b9335046ab400b801634ba173c00b1a590b3664382be83f70b340fd8c5c859b316463940099eb6002215ecf5b1ebd086e10d8d1684cf086c68a400b8436002c68c422184ce33f210dc5c9057a0b9c16682210436331a2e4c2671a01171e1338cfe80133d7400443c79ea20f1a1e6cf410799171679f83cc8a5f3cf429745c39e7614ba0f2cf1903c9170678b81e489fb3c5427e44f99e2613f220dcf1109f10bbe75c82ee85db3adc17643599d6a106c1ac8ec08837106c76645bf9d1a16f673b85bb9cc216e672785b79c72144e71185078a06383a171cde105c50b7e6ef82de8597377416545059bb20b12281c2e90a0a141c6eb85031bcd141e2838df48a0b141470142379b4e08da158cda505610a166d182848a17367c13a42e98b6a0ba42858d9d0a2636b2285c50b1b7516d66c385b39ae616c66ae85a99a8e153e69a85499a3e143668582dd855e33da15fcc9d04590abe241850d05ba0afc65f8c9b055d14366738ce889073214178cc5918dd080e5f68202854f2fac101400985e200241538f66801300247b742f185e2120c1538f64890700247b641e583ca3cb42418f2283cb079479b44fd89fa3cac2418f2089fb079479a44f989f23ca42418f1e89f3079479942ef85de0d6476242ef88363b42176c2ed06b23b0a176c41b1d9d0bae17583591d7d0bae20d8eca85c70b8c17585031bdd0bae2838dfc85c7141470542df85be0b8c2818dec85c7141c6fd42df8a0a3822165c2cb05be140c6f542df8a0e37e2165c5051c0d0b1616282cb0a0637a2165c5071bed0b162828e04846f08dc16285131b690b162858dc285630bbc15885131b650ac62858dc0850b0bb414285131b610a162858dbe84eb0bac13a85131b5d09d62858dbc84cf099c171822119860b2a133cce719d908b611682df058a0ac4660422d99ce33aa101c28509fa080c13a822d04ce1432269c4f900862b5a252ceb1067e3aba06dc96f15cd036656b804101b6036414b8b130979124624884a4825b07640b6814b025911ee40684d288d3075c2a7854881571cbc39589da8107075c055809d010510ce5748481086511861ea846086db27a44f5847b08d108d6000823d06da08d22d3c96512de1254194446b83fe1f321c4ca9715d22a8454f838908d5))) (q (ReplayFast.packedGroup 6 0x17c6573831d03a6203c2b845ef82ae08622e9c33b15e5173e19a832a8a0738fc168875687a32a140f443bf8ba6173c6b78d711ace356c59f8d58824b15f4092858485df0efc2568ae885d71f0457442a785d60a9a171c2ef054d0b2e17785ee850b0a14165426784ce34a210dc21b1a550a9e39e85f084671cf47744203854e0f4410182330a050b7e16f83d105c6387a3d9c2df1c351ec616f8e1885db3aa4176420f8f622b7c3d9820f15ad1ec656d87b115bd1bd600886f48f3302b43cc412b82562b7a3e2c0ad0f891aae41886aa8db71b6c56f47d7890a2a3a074c0b101d11b3645584bd116a1b323b8c3e30ee11c7638e8ae48e2f1c5c56e408f811a2b3c04746c18b661b02371c6e31a3916ce2e385b288232b6404d80f6881b10442068af28fab18ec29d444388862b9a3e9cea705d91f364c9898d08d91bd630b86d2860b2ba445f8a810dea0c123e5c4f709a60a623e4cadb09d61d2a3e3c63f0a951f1605388bd102a1e623e1c94b03bd1f0623685610f711ef61d383ad0272105c2a247bb81d2072a3dcc37706f207223c4cadf0f1214ea3dbc4e503e10cb61a9832c81d302a405286f1071902de05b80e915ad03e656c80f7161e03e23d6c2eb0bdd0b5616a87a315e51eae16e850d08a21ae4683430f861e2b9c28b8ae48e7f3a4c1acc73f1d4a0d623d4c10b15b1128e56b835b16ca128a380c7030e02072a187ce89061e3a2a3d3cc99192e042c56c47a39c6a0b5c71b479989761fe42c342d59c6e0b5471a47959c6a2d3c71b46038c060a9a2d6c1ff085116ae2d685ab08a50d7e40b835e8f1b041c30f8ad6890b121456f46658de615cc332424b949a092a06ec0dd15ad1e265c784c08f0f2b846ac851b0e13358c6bc468195b613dc38442bf95ae31b415f42098e7a1a02100c20904022bca3c2cadf0f5e1462186c30d06a114466bf85111ab2358a361c4eb03e11ab636186ad03a519266b787231ae104e609c864915b51dc61f081d113fe1dc23c0ce971e0e3a9c77b82ed0eff1cf4773477d935214ea3bbc0f1163a03ca3bacae5060e2c5418143758f3e15742c2408d811a0dd23b9c00303a11dc600181d28edf20542c3476d940612d23b4c80f08a91d6e56d813903110ebe09b83d5075d013611c804d01e11d6625582f48eaf388471f8e410a1e38342df47558abe013c2a64753848a101414c475182060414579474d80ee07423a5cadb0c8e28bc2a2440995d2120420442bf81ca0afc3708c808d9b07740e94679815e2b5c07482ba8bdb25344ac8af488932b94224856e8a3b147436642218466342456e8adb19ea1ae41108d111a49129628e867885d712942f642a7854e1294175441b8a3a106a1acc4a506b1171e11985c68a0b0f4428242cb87a20b2a2d4c233040616a46c742df87a20b7a2ebc3d10bad099e11982668e8b08cc11042af840608cc157421b8466086a162c23307a2080c1624275840608cc1e882748b7308cc10185b88a9f08cc101854e85d3080c11983d105d23942289c2030466144a2d8c233040616c23a0c203046616a46c4450d8466080c28642dd8466080c16e42bf8466080c15f40e58466080c07245498466080c2a48d648b9b002c2e645c9801617222e0c51d0b81079628e81e48b8b14742e244fd8a3a13f227cc51d09f117c615385f08bdf0a9c2f742ed894a0bb2177c4a51d5a0bba39fc2a71db11cf61538eda8e6b16742cf81ca81c32b5c080803b01c11c9e2888d431a991c965128a2b15e91c8e3c0877d03a51c8656f86ef0ec607b206fc1d30c6220344f040dd81be2c1c06e46ab90261aaa38ec56f172a159238dcad9015e03da38ccadb0b122e1425c471783562cdc0d7470f9c6a138471b408d811a2b7a386c26904da0722385c56d08a91c263d785448e0f080c119850d1a111b8e68d86b90dc62b6a382c831106e072a372c4ad15d22ae457142e7906a288a005c23305ce1c1468386ff0dca002a382c26700151bfe35c8cf2854f3b4c4c98ed4846732ec65e82a704662b7a153c13915b5080e37f820309a60a9a37fcadb054e011410146ed868e2b5a372c221043519863308ae48dc332640838c9688ef11dc4f1438d8396114c331838c8b1f163c57046df95322a8c23a469d95b6072c31d8682860b2ba454c869c83fb07f42ae83048dbb2b94123855d091511265b984488db71b5c5b886348db310ac1ff463595be1d8431a46d795be1d8432284d48dab205c4f341a5948606944f2414f8a76053c2ca466995be1ebc33446d3849e15a21a3c34712ae2b92368c03900611a2e08d81170b0511de0bb89da813311e423b408581320212091c5410d1615c409181d28d9f0e1c1d446cd9df217e433c86cb9e0e3c241ed8eef1de51b263f985868d8f0b6414b46c59de63c0a0e0cd1b03823472361cd6f0ede35c2360cd27045b342428341fb95be164c5c1859481cb07ec072822c8d7f069457a46bd9c2a38a235dcd1b0dbe347235ccd1b0376347235bc11909711ad67718ef28d670af400446b19a8a3532357c12103a51ab66b787731ae1118e74484631d151aae3fa85868d5309e413981c88d4f224c5cc88948d4b18ec0e543d19ba6091c6ea43cf87a20f3a351c7ff13691a866b7877d1ae11a7e2b681d28d3b2ea429e46978ebe1a5a321cae10ec2190a34dc08d0aba157a34cc15509a9) (q (ReplayFast.packedGroup 6 0xdf41d0465195d20fc41fa83f3149a21d440b8803090a053c095865106c223d42714651829e0604095825f06c213cc328480395d211d459e846c8ca320ac44a463d8aba1e7c4a88ae707e6154c37b88650e6a13b431e85850b96018456e8ad9043e02bc083842901ea205c434809f01b618ae55087e489cb2b641a9832084bf053c18f41f1890a14ea02ec18111e5001e56f879f15ce288440b8adf0aba2af41f98ae910ea0fd432683f107d6293402e85871442246456f83f307ea19341f883eb0aa61bdc432873510060fc41f9846d090a2b7c2ae8ae7102e2af4574887507ea293456e8ad9043e230c00381b503e225f42728b2304be0caa272c32305520d1c06d86510b0907c65738869154204fc4ed880502a62c8c38b832b00c20d1c0f884e5063d017631582c30566017419588c7053918ae3158b3d08ea12140a78ad912620d1c0c08927063d18ae56f855d08da12140a7853b0b2a2b9c2ae8817100a02dc56c8b230c5524c6191892b96460caa463c347118d194606886509007089456e462b86560d1c24cc1810769017605b85a100ba0aa212fc3470fba14cc2c2825f123e2494086811110061264315491988562b72478cae910d211b4304848511e119de3b086768137026c079479991960d1c14c45638266158a2c3c83f0002029c56e898f10261aac2c386c90f320fac1f88adf0aba1e7c1fa864d07ee0fcc36c8431149a2b9c55e892b0c9a1b645748919039a073c0e4803900622b62496c0ef112920662ca85a3090a2062495cae10dde2a7c4ed8929090a239c1d2845502721ccc2c849298b2a14ac399845511c2249e3458895123703b4415491991b2186448c848508d924665738adf0aba1e7c218813f15b214d44024917807200c2402cae710d20c8c1548aa1068e036c402868b113104fe48884c102aa04fc42b4915827214ea489c535064124460a1815913c102461d280910751193619e864c81032ba423c847501020eb2162c8e31c96224c16285ff12120ba2486c5bb0509242e20a829692131e54710490795ce3d2c5508f4c8b93238c69e85c88a2335a4288490595b20e1c026834f06ae0f3a481cab915d123e605b805d06411a660ac869891ef1d9c1038ae091eb036c44c43b58e2614cc2c2810d07691a9627586a491e714ec1da859491e304bc29d48ef89da039c068873d082a0a7230cc1330c31239657287fb1101238e69885531a651c9e5708d5b1ace1c9a46ccae9090211b2204cae90956102243dcae509c60cac56b833f10f521a657488690b3522c619e88b091a709143dc8021053123463bf8ef683e709140f948cd8b7a1412464c2451191232e269804515b5232624083ac918f01142c248c59ade08146b848c395d2166c2368489091a11f457985d3069e0caa45cc329169a0c9a45bc353015e0c92458c353015e0ca2456c89315b2320c37082dc912f1274353485f90be224e62a80b718ad14be6a78d630a5d154e2a98ae2911322ec57348878f6238b2440cae512a221ee2ae84c290eb12041b88409167a11d2439c339015e0c9a436c4ab081121ae41c883b039521a65ac847090cb1bdc37c81ca90c32b942618ba30add217e0728c8290af27845ce89e290a303fc08584a28ba70cc42e9403b95ae040401d484f82721e22426c1390b21212e71a84bd1c6d212672184e91c6a38dc40f8e1511561924423c2851af23632421ce350d9a38da41ec3591dc520de1b582268fd70ae4159829c8fb3142c28142b580c20ad4447452b8a561f623f0c13307490ac603080591129014e1808053060d0a163f5828484071fac10142378fd60efc6b482371afa175c6c885df056210743d885e51c5a1eb472185f31cae1f8425245058fd61412418c7eb056117563f585d4905f1fac11b42c58fd60b1213ac7eb04e90ba63f582e8905b12041b583ac9057165429d858301de0ed2232ceef04663bdc28e85f91dc6129476f84651e0d015e19a84c6806302ec02b80308c132b9c1a6824a88ff11fc0f5403b95ae00ec30445e195ae254427b85848a7b2ba454088bf0a79082670a8e2f09d2176472b85e11cd6179474087ad1d2e17cc3e98209094920a631d875a904f261c3e348258a2e39d2358cd7d0a22146c3584823869a123c4ee482195ce2a7c2b987e48dcf346c3738d1c903f38d445a8e368a5f35ec6a185b68837276c5d289dc83cb1fac77785b51af236341428e151c5238fc72a8e671cfa3a4c1ac82331dee17e42db85bd0a0a16fc2ff86010c063b947798f0909f207941e386b3080614bc20d881d9e063c142328edf0c09206e77f8f0114021dc240cc3a5027304e456f4811800a074a2f8cae7063a17c42b6838a900f01a41d6480595ce2b9418f85590be12006107853a88932b9449084488fef077416744698ace11a2362cee30d891fc6331854a8fdf2ae457147ed8c36188421647eb9b36083c6cc421b8436342468847719dfe1dc478047e98b3e18f23a5cadb0f3a1d2a37ecadd02ce06a22a9c6fd15bd06e60dc81b515e514e62a985388fcf2bd43b28a870b291f965738541174215d23f1c94104de0c8a349c6910d2614ea3f0ce6b1e0e3a0477b8e970fa61dfa3efccf50b662b6c6928d270d72341c28347dd867e15923edc3530d520c822e7c2630b9d1f660a781d28f83205c573473d808a07c2224c7fd0891) (ReplayFast.packedGroup 6 0x46c496414195be15740038adb07e20fac1f98a4d0c8217bc24282ff075a0d34500882313ca05045088546826b0fcc1f887d111b21c2c2188ae7102e2b7c2ae8ae9000e2b6c1fa8a4d0b3611b41a684850bde0dbc18f831d0986224c46088bd15be157427586a505f2114c29d81350c11224e2c285cb09c6036c3f2811f03a606440bf89e5143e22621b7cadb07ea0fcc27886b70b0a172c50b84e3023603bc06d836e8bdf2b7c56d8641027e130450885ee8e1710ac56e470395ce249438544e58e061392415c56707151ade56d84f10d6e172a414cabd15c5207656f8a8b0c8e1e223e8cabd15c50bee17d88028f9f27fc25a47b78bca1eb23d5cb8d0e0d0436086835a86630d3c19883248f331574071ca8b01c51df62cf873505f217ea3a0c347128a0c8a39cc9450b0913962b9853889771684272411d823a167c37b84bb10ca12742fd460b868e251419245fd8ff2261430545fb8ff2182a035c55d00d5144e2f285130f5a17ca235c8f703a1070e40789ed13c9069e31f815b0f3e070c0d3846b0fa21f3c2fe85fb0ad62a9442b89ed06da25541da47078192033421c45139c42385c2748e2901221d5c73585128dbf1fe424546bf893a046c07786511026225232dc5090ca31edc0e544398c62279421c880d0cba074a289ce8102b23a5c73385128c9b2a7c125463d83b6074a04cc489013109d613a84268bff03bc2c145e393ee27f457a40d381a6072a23bc66308ed173645581d28b7304e41d44007800e2b8a2d8c19f0d7d121e5748479090e11d22d4c7630ec21a5c45481d28a9f1ce439989da8a9313f42e285c3031e0614359451d9dde3bcc40e45139cfa1f4c749877f06b23bdc7718f071de61714781818f09fa1acc286c5c3030911ce5748479091211ca27dc47908fa2bca252c48515160e92003cab9000d0afe44982be8413392c483820888cb241c23241e5920e392c0f2445191c6224c3d542039c96224c4718202846f392c4838236889f241c28e443f91c6224c383443d920e1292213ce4b0bfd107644988e30b51100e72585e287cb392c20e42af91260aba13ac89311c609d21e3c89311c616e21d9c89311c6153a174c8931c96238c17442f19126144a172c89311c616c2170c89311c61d0216ec89311c6143216dc89305b9039644980e484ab238c228425191c6224c2a4421191c61732005c8e3001634fc6ab418f920e0f1a0c2c907080505667258e548263238c69e40d591c634ea048ce4b1cad001e003842115b901b603688c7054101b64a884fb0b0901ae4a8865a807315743cf802b021a1612015c79f0a661e642d24007800e0fc41f583f507e6293457388bb00722b8447a8adf0f3e157437785870ec21d8c0158951106a1374353806b016e0c8406d867a80d720d452680d502b21a22015c3f307d60fc40038ae700722b8445e88f515be1e7c2ae88c111760fd41fb8a4d0c9a2b64498834706760cc401580b70b3e1cd419080db014201ac2428a8b0dbe0ec440b80d280d72b7c377879f07e20fac1fa83f707e629343c48139026218fc097863b01220ea41728adc8057193456f86ef0b0e1d8c3b08ba10a66161408688cb03a60a7440588ab0056121454588d7075a27fc25a402b915600144658331066a1e2426181390d1e26cc0c880910eb606141d4806b005601b416d85d305c2109c17883e482b303bc27985ca81ab24d42158adc81a7114c33189da8073001c57388bd11762e8457483f107d60fd41fb83f3149a21d4401848508fa11e456f879f0aba1df40ac8587029e14ec01c895111ca20d456c893101aa02dc39a832101420d3c579863d01a613ec21e882b105103564a881390f3e0ed427180d501a60ccc050818f03722b7201cc3f307e22ba40038803090a2b7c2ae879f02b214ec09c83eb0b0e2b9c3be847908fa21d445d8ba1118222f41fa83f7149a193456c8931068e0cc426189b30752084405b859f0e6a0c8409881d9025e18ec06d80a10ba60b9431e803904a22ba411883b3039e1942128c43f11e2205c42b844f039e0f8412a81c904a21362108c13915be0ed42c2800502fe232c347829d0eb608440c2482986c21a9a328c235039118f631d81390ca220a2172c53b02721b640dc8189102e215c02289ff0b0620ac47982178d162242108c02b00da0b6c108821705c90566573877d15d20fcc1f8800710062b7c2ae879f090a22f445d83eb07ea0fdc526855310ca0d542cd859f108a0d3431e88170c9a2b6449888c3068e161446588ef01a213ac3538159036a2b720acc1890eb604dc26084e1028605644ee477d87e60fc41f583f5044a2b72328c06d030911de27984ed03a6114c23b458783da2062003cae707e20fac526877d15ce161c510800712a219441f883eb07ea0fcc1128adc8ca32af456f879f0aba18f4328477d95c2249c47a8835157a2b7c3cf855d0dde1df42158adc8efb1df440b881909ba226449a492795c22b9c1f883eb07ea29343268adf0f3e157437788f5124e10ac56e49278efa20643b1876114422af456c881707ea0fcc5268931066a0d1c48c889901b6249c154493595b2036c40b83f507e6293419089278cf2287405549198d160c740e9817f0af11df656f8a8b0efa20121d8c3ad076211d247ac3f107d60fd41f9822515b9201654f897d098b205c4f2437d898a)))) (q (q (ReplayFast.packedGroup 6 0xcd4194483d89f60eb2087cc99021e325a1d6c3ad16560e9a209c83d089d0d06209847d068208340f541138082105419e870d054504460888112922b1214240805c920f1e7c15d48f58a72072a3f3cab915d116063f38ade8a4b14942c048f18a36356a26fceff1e0210b41f183e109bd11ae10f8adc840b35bc6b8820508d511464f6880d13c9079622881e488f7058c23d4773843e03c206fc2050ee5032606780c9019a037a103cd6f1ae2192410382050a2923be6b78d71040e081416748e39dfe3c044fe81a115e922be0308258897f38d44578e3680eb1ee446c403b8082105401d8345044e23244858755026e01d40e843a98de212fa1d1c3a916b20e8a46bc3e30e1d231e3dc84d8918733d456d87d91186141406580cd0b7a13d422885b6918733d456d87d91c7e141471a8e370b7a1b342db87a708a122a671a8e37103e17323ecce0d0fb11e563878298821b04342c2477799ea2b6c56e8d090d721dda3abc1590f2a1d5a449ce290fa121d66c88830903b010408e48199a4a0352404c26f02391f4671f81588f970acc15c83d28eef141c12a470b8f620a1410446cb945a25f451146c18a023c0235bc53505511a763e98e930d3915063e985408bdf390c2f280910f5a39ac2f98e810bdd1ace12a8d4e8d5f28e41b1866c8d3b0d64232467f84aa16da334c5bf1086109a31bc7d303c9186671f81591ccd17be3c0843c8b8739f439f45499b1a0a12150c2551a9e358a089c11315e50a7e1508b0d053d15062f9877f0a3b19fc21e451386f21ee438689168a030f841f181d0899325f452684c889ff0c7434481d306c22e643fd84b4830f2b6c23c84fb0372082c0c344bf8cc61f1a1f9c3f3157a2b8a24bc98f0d55030640b8609069a0302241c6370cae152a23dc1cd0c310fbe320879d07de151c277815710ca168a1bec4bf06f91096241850087ef197450089dc827b397409e43f387ea001c56b833d07e62b6449843f180b60e921f5c48508d90e36544836f950e2bd2166c97d1dbd0a662df842683e31fd43b74173832205cc4f041858332279208ec33d0531011e3fe89b480431ddc56c4007800e10ac56e400787e600841668ae315ce16742cf8adf0aba001c56d842507e204742a98047117a0be41c6863b15c20dbc29d404787d60fc4010800715b6109408e855315be15740a080270b0e2b8c2ce859f08a62b9c5268047153e0e3440a854f13ca11542a089f7123e25ac5598696808f001c56d802107e60b342128adf0aba04742a981411dbe0fac1f8858715c616742cf84531dde33cc3a2821b0b9204c46a18d51077e320c07286c101aa353428885d50b422b9c28b8e731d3e3ce45268ae11ab636146c8883105be0614710881712220bfc72e8d090a0e07c405f86e7103e09542ef852f0b6e0f946c685e5050a1eb402341f195c2008457183f3059a001c56d80b7084a2b7c2ae811d0aa60bfc52683eb07e2161c2ce859f08a60fd45738817122207c4242880286df121440142ff95d221d20f8cadf0aba0c7c3a0418588622b720a0cadf151613fa08ec3f300420b345718ae70b3e2b7c2ae800715b610941f8811d117a0be423688650c7607c208ec3f307ea008405b8ae30b422b9c56e8431102e16742cf845315be15740038adb084a0fc41f58a4d023a050437780e9153e0e343268819004e127423d876f0e6611542a088e701b60614494414187e20b340108ae30b420fcc0038adb016e2ba421283f515ce2b74218811d11b2397476f88171c42320c0728cf31a12141c2ce859f08a63bbc3a2821b0b9204c46a18d51077e1b0406a8d4d0a22175428b8e731d3e2b7c2ae8f3907d629345708d5b02821e4c40c82ff017e1b9c40f82550a5e16dc6c9883105be177c1f285e50f5a36146c68285008d061619e8324808f1ecc7168e43012239ac7408e970fa61dfc77b85f9008e383451a86ab0d39011e7778e151c5238fc0ac8e671cfa3a4c1ac8ee3008e3bcc36586030b8a18040c784270d6616fc0c285050b8616f427e8d6f1e0623dc3b843659ade23dc6b8411d95be15745458647023a14ea17fcae7102e2b7c2ae802710320c741b282ff069a11ec357845486cb2b9c56f855d063e1d0209ac80f02690d7606d8490859b2ae4571417f8232160a095cadf0f5e19a409581d2827b2b9c73985170a250086010813b95722b8a023ceef1dca147477980468183051c4f2408190121b22034c09f0fc900860038adb00421e9457140479e121522013c3ad0752121448a402195ba1f440038adb07d60fd41f9842f0862011c1a389510f960a6415080270041011e1f583f107ea0fdc1f986d9085e2b9c56f855d008e001c56d80c115c22074034843107d60fc41fa83f707e61b6457380c115c22a7c56f855d008e154c2c3800715b6207440b87d1149a04e41d4893506de1f9433b8733026901a63c48485094a0eb402d8069027604f41668ae715c22a7c23a8081092d04d64ff89dc81830fc41fa83f30862205c56f855d008e1f440038a4d06de0304242880281832ba456f855d0aa62b6c29d887504be22f446086a50b0a12541a5404b82fe130a023cadd086210bc3e8800715b60fac1fa83f3008e0d1c4a887cb05320a840138020808f2b7409a4021868e1d04498832b0182008403c835d008e012c1b2436f95b613c435b85cb142e) (q (ReplayFast.packedGroup 6 0x124c3268417102e2a7c4f281a1147228fc259828d15be15743cf854f0b221d7c3b286970536194c245449398da0afc3bb85b51af2364c41887b11c5a1764172874f0e8e115415d879705350b9674f851b1c4238346ac85b70b760a1470a84e90122100c56c8c830dc20b9473987030a0a179445487d90b7e1eb421381590d9d122e4b087c2838f0cf42208a23082e0a5c54f88170f8a071c3818439116a14243534441902e211441f81c7953e034c0d3c5730cdd00e6573881715c62b6c52681a7082a122c51180390aa62b7c55c86f70dde2acc25681c6883b00fc36341c790d20d3430480c113ca15ac0d086ae807300e456f40459cda39a44804039949a2b8c2458a2315b6069c20a895b1c1a33d43a2821b0b9204c411080d51aa60efc42f87771a9e14442ea85d715ae2b9c40b8d0915ba1ae455c855d0f3e2acc55a84ad007209b41348b49008a39cc0e384cb0c99071e6ad852f1b2620c43d88ad91906071c48880c10c6e161a0e3cd430b6e2b5c3cf855d1572288c7108abd18d6071c5118e21083a046c249441d9c5a176455c8f390f3e157476f8abd1d3e383477785171e1e251c72e83e51b0a0aec2f28d8d02be1dc4142861d11c608220e3cc990b4a107414281c7022e03b435341c79dbe3a7c28b8e2d0bb2383470a84e90122100c2f287ad1a8616dc79c8eef1e1e251c72e8771041239ac6c280cd1dfe3c04740864907c63a5c2bb404595ae1e7c2ae8adb082a205c5708a9f0c9a1974331854f13ca110429985a5034203444a5804514721a9c2c08297147a22ac27081c709360f8c503403995ae1e7c2ae8ab915b6105455e802b0a9e2b8456c891712620cfc01c891510060ddc4a04637929e21a22bbc70f0c6d153e3cf855d15b6105440b8a9f0c9a199432e866313ca1afc0d0831d147228fc259828d0b22140e2a7869712c22472265c747120d110656b879f0aba2b6c20a881715c2132c3268441056614cc0d0876f12aa23a451c853b147e12cc14644cb8f3e157440b8ae1153e193433284410566197435f81a10102074c479861b0c3a163c54487bf0b01122e5718845107e122c4328ade89172b9c5718add15b62ae42568adf149a205c56b883f108a0acc570826f082a2af42ae879f0056114424e81d909062b6448b8931067e00e448a831d10060ddc3dc8535039e0d72228c41515ae00ac3cf855d03ae2b6448b87b9126224d4401833f090a00e402e41a7834e2b7a174c85713ca2a8426542b3953e0aca0d3c95b1c42383467a874504361724098822101aa354c1df8c6b10be1ddc6a785110baa175c5718ae715ae2af474f88171a122b6c56e86b90a2e29347878ab90aba1e7c545870715c2356c2978d631b2620c43d88e2d0bb2069c51187c5082e122c49f8d43027e16dc0f785530df21bdc432865b095a361456c8c83063a3634424821f050a024470a84031c52140c0ac8e6d0bce240473482e9019a1ff44f68451019212d42e68aa1052e132c2bb873c927f29345738ae3102e256c0d38a230f8a105c2458abd095a2b64498457790f215da174c4f50c920ba2480cf39127d07be40b879f1516157409f87c50b2a14ec4d189ad0c7e279454d8a9303de072c32d831d11f6252c392815b057507be57081d703de073438641ef95c22a2c0eb866f0e1a2b6404f814b043e07bc38f834d13462792249c0ef0d4d122e5458ad70f3e157419f8b49066a0dd4249848b00720c744d689a112222794394890110ca034444741a784de29345738ae3108a20fc4328ad70e0e2a2c3cf855d1572205c5598ab5034e105456d41a780560db44f28aa1057604fc2ca853b034d257e0b28163039107e6170850483eb07d40fc81530c111c1e545879f0aba205c54f864d100a1bbc38386650cc6127451187c51346034c394865b0ced256e5718adb15be2b5c15c855d0f3e10543f548b184c622c248bc165122d01b60368ad692b32a7c42b89e50cc6205439a495784c60d4c1bc83770a6a0c82360c6c11dfd1ea64fb8f0088832a7c332844113c9026e56c87a90135254e322871e85671394069429f85720acc19e829e929f073c3dc494d9b0a1522194c33f0651159e2b3866e8b9b17340bc406d80da0a723f5cad7056601b43f549499af22432233ceff1e0227f42334947926a25061bc87b90a6a073c1ae886901820c72233cf01085a1fb44fb846691e323c4297435d85520d74434493f9d063a5c3e982e308ca0d6474988f79ce639f20bcc31d0c6205e40e94185818206123b8ceef1152390c0488e6b1d023a5c3e982e308ca0d647498e7d1cce056471f8e291c2a0a142dd8d6f1ae223dc3b885f3087a3c1c77b877f1dbe2a2c4d8853a8fe71fcc2bc493d883a0a121bac37515ad241e37789069277120440148c392c2115a2a0ce970a81140e6358ad71186231428146cf9cda39a43674769953e19dc18e87688a3b17cc28e493990d607c40e549378f72200a49acae90902200a407c2550b691b3e740869d9cfa3a5c34e469b9a860b820bec0db055105e640787fd096903862ae808d01ba03fc34d80e102f205f4367418b83162c1c0c4492d8442035241ece4102b11a864d8899f1445140e71f85030e1e141435085bc879f0f3c41e49299a862b7c21382c51c6a38dc40f88ab0c910416082836b09f60e42478c8f11af1249e19e82a2923f) (ReplayFast.packedGroup 6 0x16fc2138e68807b195c42b81550a9500ee733890080732b641a9837706f21ee429a805901e207fc15d402b95c62b9c28b8cf50e8a086c09885c915b629347878e0d15ba1ae401c897d131a26444c78edf15d23ce420a8adf1a8635441df8817005601043e588091c4200ec05b87350b5631b415f88ad0fbe095406a8d4f0a2217542eb803d15b62b6420a8041023a0cf44c68ae9132611ec249821f0e1a075c041809d08a60284075804f111e031406d871a807b2b843c38a9f0dde364c25687911062163c32187b11152177c1728d0880772b6c01c897d082a00ac02088090f9626345748d431e72264c56e86b915c62b9c67a8a4d067a0474485826900f6011415f87df01aa353455e84ad068200ec23d8493016a11cc43482a9012a036c03c8af30cf6082c027403b9d3e38343a2821b0b9204c46a18d51077e14442ea85d718da388420a881715be3b7c77785171e1e2b846ac8787153e1bbc28d8d9310622b6445687b104aa38b473985b70bb216ec142803b041e3424172876107ee03da01dc0af067a010476f8e0d0eaa00ec01e8e5d01b103de2dc85a281b31b0410440a18d4e19ec03080db01e1013e56d890b05a610543aa80d9036604dc0c1404595b625f420a8041023a09a419e890b10121f2c40b898d15d2263c4c88993149a03dc570847b09261c3405a81d708a62b6410f8083013a031c02780fb01b60ad2015ccf50e8a086c2e4813115b600e44c68ae91a8635441df8adf12fa105479c8edf131e26444c98add1c1a2b8c7778ae70a2e29347878ad718d61e7c39a855d157a217c74f87df01aa353428885d50bae02840ac8e2115662ad425680f715c2356c6b1802b0aa61be44328d8511b2196c6c88e731cba320c41887b11c5a21242ec809107ca39ac2f28e810f5a3a5c3e9877f1dee17e421e8f071dfe3c0450089ff07c6192427a870f03c900ae4c68ae9132611ec56b8abd15be15744c789910e6a1e7c015826909261c341f581d7029e114c32d8ad9063a14d41ae402b931a2b7c56b855d0f3e10544c98587157a263c4c88735005601b4022812902c2036c56c867b164624d432987410ef6246207bcadf0aba1cd43cf8817153e1bbc33282b30b0e009c32d87610cee04d43998768809f2b6c20a80f701e2013c0308195033a1a9c39e8189121604dc25e415985721faa050cad7157a263c4c88735102e26345748adf04de211424e8865056612b42288ae0808b26345748adf082a207456b898f13221cd4015855d0f3e264c22880450656200c19f8914808b1cd40778650807300e43f38ae280732b6c56e86b91c1a2b8c573851719ea1d1410d81310b9229347878d09044203546a983bf0072096414f8e21014231b415f87771a9e14442ea85d715722af455984ad0f261e2c79c8e9f1b0a364441887b11c5a176456f8d430b6a21240488403008a010420a8808808b011451184171a862b7c40b851719ea3c3c54f864d0cba146c4f28d790342269476f8a3905ca28fc39b84b302b101166ad852f1b1a0a1470a8d5b15b2320c3708045038f39cc2f24159851a168a050cae3007202dc573881719ea1d1410d85c90262088406a8d53077e383428b8a4d157a167c64180e50eee353c28885d50bae2ae45598ab5095a1e4c79c8d851b2220c43d8815915c2356c2978d8d050a028451181c703de0aa212ccae3007202dc573881719ea1d1410d85c90262088406a8d53077e383428b8a4d15ae2af42cf885f0eee353c28885d50bae2ae479c8ab3156a12b43c98d851b2220c43d8815915c2356c2978d8d050a028451181c703de0aa2100c26d122d07be20b8ad901b60d4c33d888f034601840848a3904b214a452041c795be15745be80e30ef9028670a8e2f0bb213a404884031b0a1e4c2568adf0aba350c56c8e9f16fa167405b8eef1e1e09bc24e80570662120c0718e5d1ce63b7c1048e6b0fc60aa425d85e51d023bfc78083d90676028471087ad1d2e0f8c100857682b32b7c2ae8b7d0b3e167440b8a9f0c9a256406080d3093a1f143b78a23082e068451c8a3f09660a343c485a311ce140a071c0e315bd04f606d84428183198c326403995b62b8c5738a4d0072010414f833d15be2ae409e85530df21bdc377849d15c2288c20b8297157a12b456c80af06ba0aa443489251242036c06081c703a501166a18e0d05c214143ec85bf02b224a402241c7916a19ea09ece0d19ea1d1410d85c90262088406a8d53077e350c6a685110baa175c5738ae315be2ae401c833d15b60a7c71080411a122b7435c8517149a3c3c0e38d5b1ac636146c888310f6238b442485d90122100c2208a23082e047414b8abd095a3a7c24d8e9f00f609a41368adb15c236146ad8adf15723ce46a1822101aa3bbc52681ef1dbe0d0456c8c83015e0394154877701b6028403c852f0b6e0d7c33d82011b1a16f408482d9050a14144a384df0279126e63682bf0eee14bc6c682851c2a2b6464186e105c239cc28285e50fb216fc0ac89291cda39a44804493839a073c386448b81b619ea220cadb0082105440441c79c1a33d43a2821b0b9204c411080d51aa60efc6a18d4d0a2217542eb8ae715c62b7c55c8f3900720cf456d829f1c42010440b8d0915ba1ae428b8a4d1e1e2a7c326851b0cba27942208a23082e068414b81c71dbe2af45598ab5095a))) (q (ReplayFast.packedGroup 6 0x121c282833301c20ec20c1cad70f3e15741db802681c30f3c0dc81870416038442781828c132af4571452f8a5e2b7a182cae115be0c1457345fd95ae31b445645fb917a230454f881701a513ee27d81ea8bf32e8444045e39c8602422ebc8cd0a362b7a015c3f3005516f656f83c70b7917562878e0c8b9312b41828ae68b7b146c466418d831a1d6c40045bb95be2a2c2ae879f0a5607b42dcc8a70b510166131804100b2249a2d5c33d126115e639a829e86670ccc1a783268aef02fc23145699a9a1e1a2b3c2730da5153e04687888a87150c5cc84548a97157456b447f88fe2b7a297c55d0f3e161a294c4851502200a282c48515020ec2071c0e307e50cb6057832c8a071ecc71644ed9a9a08da041c1cf010511fe2ae879f029d0836106847e881f2de420744e98dde19dc2d144e58aba1e7c3c444cb8b6a23c206bc6d70c6a083c04680d686ab07341aa44bd8ff21dba0c7c6ef0cee1ca2004c18f001103263d580c889771e1c2a444b395ae254427683748937156c2b6857a87830f0c1e0859a88db2d6c236449795be1bdc3cf879881c7038c56c4161930a0972071c49715c62af4071833d095a0584249845082c312b4571849715be2b9c55a8ab301c62af419e80af149a22c42a984cd06460c9c06d897d102e0d7c33d8a23021228940b0449780560dac24b4499820e12a224bc4ad00562b8c55c83c30b3511ee072850688df390c13340e3805612b456d8ad708f6154c5718abd08de2b840e6849315be2a2c2ae879f01c6165429d8add16622b6456b855d0906104c00089310e6a0cfc1d4446f95c62acc55a847b0aa62b5c57383d915be2a2c2ae879f08dd120e19a893088f700ac1b5802b095a11ec56b8ae715c62ad455983d915be2a2c2ae879f0dde11ba23dcae115c62ae4118446f8dae038c2ca849d0ebe17f40e5836f0a560c7440587fd11f6252c2c085a90ed91146057832281c72b7c37b80e288831f4441e881f0b7e192446642ed85da0b8a213ce831d2d104e570820103920c560e78314820b03fc08181010209100e5ba8578862b2b8410f831487d71cac39443d98b3a13921dac1d3063a15ea0a1ce8102850ea6572871109310dbe2cf80a30cb50ca64a283288683264437b848285bf175416f4331905e0b7a17ec5d50bad0af641785d6831f063c15e40918122100a172c0911cd9099e0488e6a8263099c098421b843604c2170cd931061035669380d4830f11f40c3412b830204aa16cc91915c90afe38883b4856f0eb43de407580ea2ba2159c93b15d10ac605b84ba855b22fc43642a5906a202214fc90715c50a1637d8ae284bb22f42fd42598b4223e212ac48f0c11088600786f484130da40b384070db107be1bc847a83cb12841a0419d93060ea2035c06b15c9065609c825c831302a4052845282873a5c73387d31cfa1dfc749841281ef1a6c282403988a624e2015cadf15ce205c015883515c633d43a2821b0262172452680f71c422af45598ab50dca3a7c64180e50fbe03546a9803901b619ec45188a10eee353c0a1818880732b8c01c8abd0dca2b6405782a883132b84377816082870efc28885d5114622743248e7315723ce457484c91dbe205c2878eef0a2e3c3c6c28d9110620b7c2ef8189132624ec72e8d4307ca16d42f28d790f5a363414287b31c5a390c0488e6b1d023a5c3e9877f1dee17e421e81431e0d062641a885d1445050e0a18efe82c32b8454f84430be20a6c3da864282873c044db8a01033103de5718039157a22c456c40eb9b223634418870a81b327ec0f44059854a0ab4271404f867219d201ec0af15b100e60158ae315ce293456b8039016e16742d0859f16fa114c49c879305ce21bc1738a2701822b8441a803d15722ba43728ab51566076456c8ad712a22b7c2ae8583009e228c311862101de0a6c57a86a7150e016438e404f95be15740608ae1106a2ba40ec8ad912a20c7448a804f00b2200c07581cf0f720364066861b0c3a0dbc47940d9902e2b641b081d30c7213fc15889f901b60362075c0c115c2205c41a8ae915b221a41a6845515ba027c08f821f06c2028201ccae30056125c01c807915bd036622e80f480b31f6c0e787db0cea027417e8560809f15744a88661063e186c30e836e8073293456d8ae715c600ac06c84c9102e2b5c4a880eb0072264c4c68ae915be15741ba853309e613b448a8453075a14e42b380f715b2027c56f855d15d2205c41a8a4d029e28040278a87151227744118a9b121e11bc0e682bb03fe057c1d0889b0cf6018415c82c1058615a402c40f7863a0d840e987fb0f9d016629a80f0809f050c335403995c62ae40158a4d106a2b8c5118a271462105c0758ae701b2132456b8abd092e205c4a88ae915be15741ba853309e613b4431885b122a013c56b895115be0dd4279855d0a72159c04f8ad900b20ddc1bc80390a6a02840ff82ba80b3009c2c38911063a03da027c1cb095a076401e8ab500b20c74353867b11f6018406d8ad9150e200c22e8377009d03de3e781d281d72b8c56b879f15bd036624b881715ae254457082b309da0dd456f407b8bc63c0203ccad712a20dd4276886480b32ba456b89510aba0dd429984f310c60c742bc88fb09022a1c401845d06ee2b641a9853501ea0adc190403995ae075c29c809f0071013e29a80f4808b) (q (ReplayFast.packedGroup 6 0x69a0f8c8bd03e109865268444846b098411a427995c2103c2cc403584f200d21ecc8c107b107de0fb8e888d3312ac13584828d03006400a81bc8cfb007c00d81bc84772174706407380e6008c11d405d821a01720dbc1b715b519be1b8865e8cd72b6c51a84f707f10cde56d8a350cd50cbe19b832f0371125606d84951171090e12183ac824b216c1b08855024907de745830f03ed19ae31d86808ccb2b641a9805f00991986572833901120c0232dc56d0ae9195e41d87e88ca72b740ff815315b600ac328c47703572cd40d5464593260dc452682e68c832b9c54f856d0fc9020e0448082846b093c11a417582ea064c448463f87622b8a31acf071dee1dfc3e988f71d31134e2698ade8afb169418b857d011a0704180434d869a2a642cd439183a209041c8462b84a21522221cae712ca110a25bce9506b101b61e9806c81bb0184447408b81160372117c053096d082e105822e8c47049c34c81d28863171c56e8d091a2210c230dcd4d0e4e35a43584609816e0c82128c85f0b8e344440c8d4f04a223c456f45fb9e0e0d0e27c83428bb70ce419645c98e0a09720fccd5b03f101ee03d8efe8b772b6404e87728317062c56d45ad86ae0d3c0dc459795b2320c37082f08b1b1dac306456781b6027c56c80af020e03e21a1c5c50a1a0ec400441c186861bb20decd1b1a3a2b740e081bc8a9b0cd43a9454781b6223a298cae7102e18aa282c6e709bd13961a38930884b12ac212403985f200e21d2c807074911de0ff8476869b0d3457342c987ca1792126c24d05920b1a271c0b50645134e2aa8140897b1aec37381d287df1e74323854686ab1ed414d4351930212f2038c07115722ba217dca81083d01c655e8070853b0fbc56f407195720dc4038409b95ce2a7c3814071942a287413b8ad915ce0d4440b83b106a60c8405b842515ae24c41a3805f00e2197c1aa809b15ae1e945738a9f1432276c32e84e3053e2b7a04dcae110060bec10f848515be196432a85330aba134c278809b080a0a743fb831e89c7054c57381ff0e861c5c22a831d09e214c21aacad70f4a0ec445e88c106aa2b5c50c85fb09d60dd456f435595c2200c2428adf0caa1a942ae84eb10ca14ea1a8cad90762109456b827706a60c8405c80b700e2159c1e7816d06aa05345708351053e2b7a265cadf0c82151c0ab85a28967190427444a98aba05020dec1bd03a101c60388ab915d10c4e10f831281d70bf4075407184ee0dc4255807115b1100e37b87d482df107c18e840282db05bc0b6447782a606a2218c22d051f1bfc40c411989e2169408c871880e32af402f843112620d4c147828b06420b1c1ff80bb017201c40b644358b1a165c5c88ae0884b09dc33e44239a9a0fce3848548844b102c112422d8b6608b406a43eb8f523bfa1e7c353122505b60b681c8876f350c6a684cb15bd06260c48254876312b455c8ae8860b0cf438685a6854b139456f42959c42177c2ed8e351c6e207c71688ab0f621ab40e1cd7905c1063e545863f07d6209a0c1c9e5171a2782015c02b15c2172456f415982b20a2414a892a82b30a2414a832280572b6c20a802a826b10944574105818619140c74059945a20d4511402b820a016456b802b149a2b8c56e8ae115be125c3778a8b0f3e15743c4859515ce22ec5d088bd11820be439a8159086e098c09a897d153e070a0accadf0dde1e7c2ae8a8b0b2a1d7c296847f092e12741b781d3156a2acc3fe880b0b76226425a896114061602064c97d019104d656b82bf068e24c456c410580b22b8456f8ad70aba2934571879f0dde00ac0828305108a2b9c2fd836b076e009a082c105060a00ac57388bb026a255c56c4135805629345708add15c601640828adf15ce2b6c56b855d0f3e1bbc13182b1086e14bc0ac87630ec22a7c4608ad712a212cc1ba847705f1041656f805915ae15745268ae30f3e2b843778105060a00ac573813506d60edc0134135917a2e8456b85fb153e205c0528ad906de04d44c9837906ee092c4f285350cba0aa406d867b0aea065c34f4135953e15743cf86ef004e14bc33b81350e561ccc33c8182843b14d43a18182830f036c3f2418382fa1f920aacad70b3e12ca082c02b11762b9a02ccadb020a016401588bb15cd04165708ae3020a2b6c55e8155156a2acc0c1881d00820cf414b8ad9015e0aa406d8adf15161bbc5738a9f102e19ec1af87e5021222ac2b685bb01ae074a0c1ca4d07e6041456d86cb02ab09bc41a881c820b00ac56d810500b222ec573410595b6041402082a515b229345718ae115be1bbc0158ae711762a7c40b881d015e0cf4154829701b60ad433d835f0fca0424455809f0ada1b340e980ff0b5a190a082cad915c22b741828adf15c61bbc0158adb14f2060c0f280af06660554211843506d6121c1e781050372082c10e822f0ece14bc020833d0a9905560c18ad9149a2b8c56f815506a60ae4271415595ce2b8405788350dde05545708a9f0b1e190c1b0867b01b60aa20aacae1015e20d40aa80db055105563df87b515ce205c54f86ef0fca19ec2b687430e5a0d844ee89fb02aa0e843d085a2830700ac45d8ae681c31ed42cc402b860a2b8c570802b01c60dac56f86ef03062b6c5708ae3060a00ac0718add086a182456c8423020a2ae40578adf067a12a402081e506d6) (ReplayFast.packedGroup 6 0x22643f28061032e027c56f8d4315b2320c388821b15ba342407d8d111b0a040440c86c101bd00864b2802115b91dc61358a4d092609bc4be8a23134a13123b7cae5048a1204330476d8af2123c4f244c5949a1b9455c886915ce15e424784c4892b27bc318831d0ab615ba093c495024e011e0e98631008d1dae40c86ff01c91da633f86ff0b6d1a8e51b86a28adf2b94545856e8ecb070418f44e78e6a1e9427343ef87de2b6a3adc7130e4d16e60f48933125e074a0b6c4ab02da02e419043ab8b7219da1d3c3ab16860e9a3a6c8c9074a1d323abcd6303851d56137833d108224c22e4c5c903950fce706846f04ce1c3c714867d118a385435983f281cb039406a8d0908f510c6218875480d71ffc54585f900d51d566c28d090e42350c12dc21104b51d4e192869901b61f9457243318b6a1c4c1df87270661099e722826685cb391417240919c8a024239ece4305c917663d985d88e731ecc71747298f621762170cd7b05c115266bd8548826304c46a847218262354a005c1310015086e10d8d508e27086c6a945b58436002a21fc43f0b6916de21f85b68d5f10fc6a745b390be16ca2e3c85f0b8d039607285b284ff059c13f43978ec20e5a17bc71305ed17ee3578ae886d30da42fd405d80ba2b7a08cc11915ad12a62548ade8dfb1bf457346f5931e1bd2185c263061505360a68adc8e3b2af4571449f8f3e127a1b9c0cf06e50dbe052836e88d32304234471b95722b8a267c56d099d07c641c81f086a322f41a841a78de6069a218cc8301ca10c238cc247076d1c5613584ab0695096e1df825a866321d4198425b84b60cc2384c70902623422388c0e50b8d1c266c28709057916361bd858c8e172b846ac851b0d9d1a9e1b286810dce1a9a384c00b077e350c6a842af95b2320c37082ae8767091c26141f9876607e2383ce211c520df2382c09f0af2110a010cad9043e008228acad906a6145237ec925023e110a1d0c3a115ea291c44c46f5907e1dba2ffc0ed0bfd194656e81ff02a61942363c1ef0d511aae131891e864b0cf413583248baf023442641238af6048a117cae5048a08ba0fcc5d703f116fe135834a8a2b2b6402f85ba83171e9c087851509e904ce099818a80a3014407d425d898621840e0832a82d3260412e81690d5515ee363888e899f156c3b189250af50df63ab87d08297054c0a6814b0c9a2b82014cab515660df2012c025005203d2196c7d1107a24242df430b867a0cb2184c97d099d071622d8ae681c32b840e280e1074106e6185830903711bb613584ab07fd13be56d8a3709de1512369cc99192e1e9c3c6884284332b6c5178218835706ac0d443d38efe0f4a0ccc14703311386270890a8d7f0cf413188b684b7186c43a40dd95ae1684369402195b21bb406e80208243048412d46af8c5e08c21aacae104f21efc1aa45dd82a61bf22ecc5d90bba2424716460d9a86186a0f3c835102e07c435741e383c6079c078450790be141a22cc1510d7d04163cf855d151604120e2c8a1113e071422c860c8de3003400985428d1320d434446ed80be0d4c01045ef8f62177c71683e50bdd108e6ad8d431b0a108a2a1c94d0c5e150a375cd1110311b6e386833d09c51b666c288748daf1efc34b422d845a3852369c73915ad1b464ef8ba713b91b3e6b38d7c8c7b1b9c31e46cb8aba172a015c247005506de09c81b68d7f1afc56e425184a22b6a363c1091131158e3cf85628d7f10dc0d446b195d2123c2cd46af953e1ab61ec80d2805f2b941228b5911a600bc18046a7918a145432445fb880a1b62269c345008218521dbc405000e0ffa128c4f70a8908b621f8d430b6e217c11683b715be243412883650c9200140de440388062b7a0abcadf0f3a134a0a4c14902ae1ca22afc139044d127e56b820f0f3a127c2af454b9c5211063e884411c6d03ae1b280ea87a73bdc2fa85fa84e30f4c2a5806c82d705ac13886d08d4b15e454b886881d7146c3248ae1000623140e840df9a9a08441df82370c3603ac6b78d710c92037c3c3449b8cee0c7424d81d283e3263c0f8469f8ada249448e463d8d7618f40de469b86ae1d422b4ca4d093a288a2a1cadf1a8615a2230c5530df608c2221c54315cd07de29b800303ed0dce573831d101622ec22140978b1e0d82045c3390115021e04380970ac109fe13f827d06e6183a121c46104850dce0a68372885f12145398474884310842178af28ac72b7c2ab872086e707241b985628b332b8433187f10e2a1662112c071044a2b6a31ac67d0e1d10f67338e830bd61eb42f98635087911c6131835e88831f4422088ab1c69058641f816088db2ba42368470848707441c382428c571fb403d405d95ca2b5c2d089450f3e157402e853281172b5c188808b03a11536135854c8b1b059c36c457995422b9a274c4f70f4a172a098c1311a36086c3a28cf519e62ce468e41bb95ba2b6c0dd86ea87532b9419a895c84af105c51c42539196094a021cad70086095a0c7c6f1031d0e5e3b48ae685ef1c541d4429d853a2b6a08cc11915b505be0b78ae481af1b6c06b425184a224f20fac2f703e90b761a980db0f820e5a128c2dd04a1132e16e862a892b132c56d44458af22b8a082c0cf0209103e2748ade86df029c1b7434992ca12520e2c1c50b1908961328224841b0d2410641a79182))))) (q (q (q (ReplayFast.packedGroup 6 0xd2a12ec0db06a619ea006c4ab157a09ac00682ff0736059c12e439b95ca120c56c42ff8f3e2854006816704ce2b6c55e826b143a28843c88ae7025a15741cd83d915b2088c49883470946117c3dd8a9f117a020437e82fe873700341fd8abd025a2b9c2ae879f142a059c1338adb15722b841598529080611fc18e8ad904d6088c498834705221f7217fc78503a50a4622f82f884cf03f407684b8801b2af41358a1914422acc55a8ae7001a099c205858d05fe067456c869915ca04141ec83510396142414842ff95c22ae417f8371001a099c205826b15720ffc003839d10050bfe17f8ae485232014064836d0935099e0068abd15721e7c3e48ae705222b6434c8ae50aba05840c7826685232b8412e82ff15c9099e1ec81ca84bb050456d400d84d6287450c8ab3156a2b9c0ff8061025a0dc41b483b7048e090440b857504ba099c5738abd04d60dc409683b70f222ae4006426795c21ed41ec80c10306193454f81cb028e054c3a18509035e1f940d9896103b616cc0e9425d95ce04b4135836906e20edc1238575102e09142ae8a15143a286455a81ff0f3e018456d82670f6a0f640c1864d153e1eec0a381530e860344284831d035e1f9425c86e901b625841c6825c84cf2b9c55e879115722b84006c23d048a091c2ae837104d61e7c2948803073611fc006826709f60c74261834712622b62096c371080a04b20b5cadb157a09ac1048371076e091c2ba8ab9047a157405b859f0b3a182439a816b06462b6422981d901820cec14881c915c2073c29484730b5a03122bac8bd0de904b6135812c810b2b941228481060e014c04243918d660e420e2c1c50ae91de6359880e89f703bc27d4777929616023bacadb0c8e0e4a3b9ce21112510f672f80df1c2a1cbc2a5843c8ee3187c344452d81a214b23a4c4970a761274350472f8e7206da2f6cd430ce2187216bc95105ad16ce22b85b28baf3bfc78083eb0bae27f42f6470980c606a2365c3470ca91a766ad8d6315c2070c17086a70d37350c33f461d81be1a9c42341418f3e15740a0443d9cbe10f22ebc07b085a155c30e84e88b6729340c145938e921d0c20d4563850e14ba129c0d10d2a094a2a8c0ef01da0b5a2a4cc6b05e114b607682528a030de43f044fb81da0c5a273c72b09cd0c1e572824509020c1a129c13504a513b607788f289cf1cbc33b880d08350f2e2a881ec86032b94122848106010f165728415048a120411385d706010c0e1e283cb020107f63cf830303fa12142ca44cf95723ce224cc7b90a510c463df87b5071908b66418ad91c1a11bc0db86d3045901fe31889b480a32b7c54581ed03f601fc2c940198032005c56c8311015e0142235c5b7119a383414c86350589117e05280a709cd0bb65738e730a2e39f474b8e9305d90d9614c88c506ca212a1eecae51cba145c733869c87a712ac17f43a385a211ba1cac5b915e90d0e740878106850e466b180de87133a042f38e970f5a1f4c1e9437f8a2e39d473e431b902615ea189c31315c10c0e183877506062b5c04683470f3e161217dc2fb15c90c663d381bc85af1e7c36542d58902200a169c56315bd08be3f881ca825b2b942408335045d0036006862f02590ad670b850a84cf09ac19e826685031a6413583b715c9099e25584e2849b10dc02f83530499088e13585aa8423361443a41f388161bb20e8c5e3035602420dcc47b0cfd06de237826703572424714418d8272191c24081f2826f264c1b580c081ab16cc06a8d090a0d040e22f8390820306ac56e40df9a86037c56f40f995be1bbc2968499099d037e42385490a36356c33f40c595b610540c64085837206ca03fc20f036d009639187790f06229c57a402195c61c34134833d004209ac131870d15723ce4526826f00fe009456d83091dbe33cc3a28e0d0e121dbc2498269016a02147878e21067a036c18d83191d3e21a45738e73091e12242468531102e145c1af8eef013e15ec56c8c8300c2158411186e1069e039456e8adf1a863974389861b1a9a03ec06380c50202040c63686c1040e103421f81c30e52221c1f285e50f5a14743bf87d31d2e3a0423787a309f60b52010cae7149a09bc05a881715b2027401083b1064d01fe386876f04c609a405a849304de0cf455c807f01b60c64434853115ce027c33d856104462174429885915be0234322852906fd01fe55e86e5064d0096573841500820cf406f829703ca098c526870d04d202d4249826f15722b6404e802515b2205c526826f01b60c6444c82b510d20b5c244828115b9009601282d308d60282012c41500820cf406f82970ee20794386876f092609a405a8085004a07440ee81370746140403f83dd098a1c341318ad9013a205c5268269016a09bc4c9821115b2129c3a880f915b908461c482a911120842140c69b01f508464b2812281bf1dc476f8e0d0e1a1dbc131826b092609a405a80851e1e0cf41208245050206f472e8e3501be0ec44c68f391326293413787cd04622b9c73983951dde2b7c6a188170a2e3bfc56c809d04220c6c010421199061c4410d8ad90422205c5268e2104de3a7c19380db06be15ec0308add1a1203ec6888d850202206410384ec81bf02140de8edf149a3c3c710826f0dca2ae455e84c51e7221a474f832715ce39cc2bc848f01b6205c28b8eef06be) (q (ReplayFast.packedGroup 6 0x1c44688876b0e420efc706875b05fa361443a872907ca17943d6852908fe1e7c2ae85950a76200c79c8d5b001a3c3c0c0868f0f22098c01083171c4204a445481ea842b33d4296847b0cfe037c70a872f1d023a5c1ee87d30a961dfc710851d0d7e098c1588eff1e020c5c4ff84ec84270c0c26c85fa804734246418cf308f62b6c5738ab91e72002c3888d110ed61c841df8e0d0eb60bf46ad8ae1157a3a7c01885170aba3b7c0068f0f1ce61e7c29488030902350c72e8d4d0d3a1ca41f285e50f5a0604011826304d238842fd8d8507d5083e7778edf1ce639740058721077e1c443ad82fd10ea1ca41f285e50f5a11ec6ad8ae115ce350c6a68d630c3a38543978e811d2e0f743e987d10efe142c28e8eff1e0228044ff83e109ea18f40fc41df9c1a077a0c0c4030b5624c41a3845f05f204ac0c0891a836f385439741b39ab62b84706888707e606dc35d80df1c29037656c855d0f3e098c18582b101ba01be272858480632b9c40b806f153e2af456c803113260ddc1bc836b043a1932018cae7102e01bc54f8ab91a12320c3888d110ed61c843cf855d00622af456c8201028a1c2c6ac83d90a2e00347878e7300c206cc79c8d0900161c841df8e0d05fa3a7c28d84151dbe07fc181823509b238846a18d4d1ac60a540e188870522056c2f18e5d0bca11bc3d68e811d2e1f4c3bf844f1dc60d647498e7d1cce1f447148e150a860f041868868836706cc710888b04c61afc15887e512621d0c1a3864d02be16120d9cf3915ce34240058c830e2234443b58721077e383417e8e9f15b2146c20a85171dbe39cc6a182911a9a177c6b181c3110e178c2f287ad0366091424084830b0e11d43f082690e5a14c429a817c8367383474f8ae70a2e36140f0415f81a2114a0adc171077623220a2c7470e62051432689930a5216520a2c36b0a521652037c14500622b84037815b15b101be0d98031028a2b645738817149a0dac1bb8993157a1e4455c8ab515c207bc2ae81ff0f3e0804289806f0a6a14b4317809d04de00841ba86a5098a028418b894b032e06940af838d09d906ce3cf800d0aba00c45708ab515722acc55e81450f2206cc0ad8ad883672b9c56c8a4d06ee264c57081ef03fe0804289806f0a6a18bc04e826f004207d40508a2309b613ec01286910b4505160308c831a121c44688876b1ce600347878ae70a2e00c45708d5b15722af474f8d850eb621d40058721077e383417e87290f2207fc0a286b91dbe083c030879f190634243888d110ed639cc0068f0f0aba2b9c28b803115c2356c55c8abd1d3e36143ad887500161c841df8e0d05fa1ca479c879103fe051476f8529100612046a1853b08fe39746a681390d1e1c3c1f28d630bca1eb410988030902397474f81ef082a34243888d110ed610ec181823104560e7426c81cf03661b6c3d38548842707847108ad904c61afc3658930841f33d423d86b31ac6037c70a873903a217943d68e0d1c2a3ce420a86b90aba3b7c3cf8529100612046a1853b08fe397433f81390e1e1cbc3088e811d2e1f4c3bf844f1dc60d647498e7d1cce1f441cd850b1c42233413188ef040a090413841eb8902350c33881e19dde397476f8e7315ce221c2378e811d2e0f743e987d10efe38a428e8e151dfe3c0442383e113fe03aa0adc37703de144c29a851480fb14a4401848104bd01be1bb899315c207bc0ff80610402144c29a862f0b760274191886903ea0cec24481e10b5a06ba018c15b13260ddc1bc836b00622b6455e853507f500c60ad836b06f22d641bb8993157a1e4455c800d00c22b645708adb03fe14d415480db06a60d5c1a7806f092618bc2d58741006101be434848904aa14c40a98477013e06bc03e826103ea111c03782150ba62bcc206832303d60084107821287f72b9c54f864d102e1d0c3f280db055100c601888cb0ca90a4671a8e37097e207c45588b3062214aa0adcd090016320c3888d110ed61c841df8e0d0f3e2b6c0ad87b50f7e0fec38582fd1ab22b9c55e8e9f15b20f64679847b0a2e15740068f0f1ce6018455c8ab30f223ce46c288750e520a44684800b0e420efc706870b05fa21d43948f391d3e3b7c0ff82351c42221c6a18d4d097638540e885e50f5a050c72e840502e10a467778a4d102e03a454f849d1a861e146a684bb1c2a102c44582630d7e190449884fb0cce0d1c148440b95ce205c28b8edf1c1a39cc710888703a238a41cd85e505ca1eb47408e970fa61dfc28e807b12c219042bd842c880b0f0c186c3c90351050e6ac8e0d1a861e146a684bb1c2a1cbc1cd8142846b2b64131830d046a0f3a1fdcadb0aba07ee398852903f50fae72e8e0d1ce62b9c6a18d4d1ac6187470a872f1d02077c1ee439d9e723b7c70684591c42350c6a68d630c3a38543978e811d2e1f4c3bf844f1dc60d647498e7d1cce077e1cd854b0d7619fa0adc06103fe320c68487111a221dac7398e0d001a3c3c573851715b633cc23d8ae11ab62af474f8ab91b0a1d6c43a800b0e420efc17e87291e722acc55a855d1dbe1e7c29488030902350c0fd847f1cba35340ad83e51ac6179430e87ad1c2a1cbc7408e970fa61dfc2278ee306b23a4c73e8e670736388443f888b08b23bbc28e8eff1e020fac03d89ff0536252c27681de87373834714854b0fa218d433f42ff8042) (ReplayFast.packedGroup 6 0xbe429c414595d2120449b400d801a2ae4574405380a6090a0a1c3530d55050609c8836811f027c298400d87620032011cd431a990036573879f0046023c0068ae50aba0f640b0818f03961424559810515ce0c74545855d0f7e1e7c15281ed0a560eac3fe880b135212d2037c5ab00dd03b6158806e81c70f1c4a4400d9052023c56c848304de0cd4011800d15ce1e7c4be8a9f149a205c51180dd0aba2a2c15281ed13461cac4f340dd86021a844d5854e811f39cc573808f15ca145c684800b19061c44688876b0e420efc706875b05fa361443a87291cba0f942f28ae103fe003401180dd0d7203b467a847b1ab61acc6b180df1c2a1cbc7408e9710523a7c3e982e3149a2a2c2ae8ab90f3e01840a08151091e040432787491182038a0a0cae5102e29344be8a8b0aba2ae479c8f0f0f3e0f746a1813f0a760e6c35088851c4103b63cf84a881bb050456d408f90522b84011800d00ee120c56c4077949a25f413784931446269426240339ab6358c34d82e0805f0f4457a402d848a1204029402383fe008c5728245090200bc56c882909060cd4137826304d20c1c0298301018e023c20a83ad0fc20e943a680770e1a14d401f8033005a0bcc14b408f9a12320c679847b15b6008c5728829066a0c04046802f15b2120c1318e211d3e120472f8edf001a3c3c7068e7315ce002c3888d110ed61c841df879f011e2ae479c88031b0a183436c8785057a1ca429b83e50f6e050a063cae713260de41b5864d0a6a19743a18b8d064e293440b80db0af6071201dc3d7074d00be0118ae51cbe3b7c0068f0f1c1a39cc5738d090016320c3888d110ed61c841df879f15c2356c3ad82fd018e0dac77788291d3e0cd4180803b0d7210546a18d4d1ac600bc7108ab91e72361443a872907ca03743c8808d03fe01845598ab5149a0de41bb899315b2120c29a826f092600843868a2309b6131404e86950d2610a418b81b108b9037667a847b0cfe037c21e8e151dfe3c04397854b07c628047408e6703ee17ac480403b95ca0cd4180808d00161c841df8e0d19061c443ad82fd1cbe3c3c3cf8adb19e604ec23d87911b0a21d439483e51d3e0dac1bc89931ab62b847068e7315ce2b6424182630926008471086a5098a31ac27d88870496350c022822d028e38547408537073617ac01d402f95ca0cd433a8263005d0226572834501120c02063cae100462b94240871b1005024e28183a2811f03f407682670b12105c2af4087908e1a9c06f4067890a04e41d340558d021412022cd5b0bda2b82018c4830301008e0188ae7157a008c56c806702c601144c9837706d6193429a8743171a0aa440b8186808b3834684800b19061c44688876b0e420efc0338d85057a1e7c573855d00462af40a2870b10ea1ca456c8ab91e72356435c851b1d3e145c76f800d1e1e39cc6a182911a9a12ec70a873903a217943d680731d023a5c3e9877f089e3b8c1ac8e931cfa01147398ae70a2e2af474f8edf001a3c3c7068d090016320c3888d110ed61c841df803100ce361415e879f0aba008c0a2870b10ea1ca456c8ab91a86353425d8e150e7207442f287ad1e720a440398e811d2e1f4c3bf844f1dc60d647498e7d082a05ec3c280e9044e39743c88e6700aa1dca022ccf50a5a11ec06e867f1c4223342a5804480e711bc39e8e5d0fa2120c71482631c41019e0118ad9157a00c4039899300ce0ddc1b5853507f501ce6848c8319e611ec56d80230f7e1ed42ae800d1e1e383400587111a221dac39083bf03f61c2c17e8ab915661e4479c8d8510ea1ca40398ae707b203a424e8a4d1e722af474f85170aba3b7c7878e0d1ce61e7c6a187851a9a12ec70a873903a217943d680551c42050c72e8245090205c40ad83bb082e0adc0af8a2280e73bbc57383d901d212745268d59157a3a7c2ae8e0d1a861e146a6805509763854205405595ce205c54f8ad9157a15743cf888b0d7e037432084fb01a20be4333402380620034011899300ce0ddc5ac836b00e605944af8d8515b22b845738ab9157a18bc4348255102e29343b6814700c219442468d090016320c3888d110ed61c841df8e0d0eb60bf443a87290d4a3ce46ad8e9f0a2e07fc29a82a9013a145406d842903ea0bac02a80c71a8635346b1808700ae15ec511812304a623543c88374810f388476f8f0f1ce6397404783e5012617941e687ad04c21e8c0f04073804600c40068ad91a12320c5738ab90e2234443b58abd0a2e361403383770a6a0aa41a98e2101b633cc23d8adb1e722b9c1b58817149a3bbc4c9800b0e420efc70687110eb60bf46ad8ae11d3e3b7c7878e731a8635346b1869d0e52221c30e8e1503a238a40ef85e505ca1eb474083eb1d2e120c02b87d300e6124c010857b0cf61dfc04384c5120231ac28e86c11036065c734810f0196192423541299d3e3b7c7398e5d00161c841df8e0d0e221d6c17e88750e520f942f287ad08f6356c57083eb1c42242435f8c6b041d008e56c8d090016320c3888d110ed61c841df8e0d0eb60bf46ad8ae115ce2af474f80310a2e157476f800d1e1e39cc0ff879f00c22ae479c80230d7205946c282b310ea39742948d430e5235341f28d630bca1eb41098eef042a01840ff8ae7157a2b8455c8023006205941098e9f1dbe39cc28b816305663974684800b1906))) (q (ReplayFast.packedGroup 6 0x356c5708abd1d3e3834241821f0a6a008438682a918d6027406a80db0a0e350c0fa87130e4e0cc40228899004a21d470a8503032e35c439481d11c52077c27a85e505ca2404734846b190501ae001879f057501a655e826309062b62019c6b30065019613b84ab0cdd01362ae879f10ca03440378ad88093358c04340038f1e000a01fc7111a221dac198875b10ea383439483e5007e071c3d6403f9c1a1c44688876b0eb621d4443801b009200fc17886d308dd01266ad8ae103ba0fcc01fc0170d8217cc7398342806f2b6429a85150391000e1d88002805b2b9419a808480472b942408415048a0cd4183802d04c60e94167874d007e0a8a006cad9115e14d4084825d064d000e02480230006101c0b38371001a10ac376400d806e00345728a4d00ca2b9c01b800d0046000c55c804c80cb2b8457381e70b3e01a2026cae503de0dc4203816703fe0184401852908f211f4026800707fe06b413e860f15b201842d685350b7501365728951048e17e436e400380ca01241b5800280932ae45744003806e01940248ae7001a008c55c8a4d106a07fc24380a115b22b9403589510aba1e7c030841504c60a1c2b180270ec21d9c3b183d709fe000c07784f30aa20e1c2c180b7009a03fc0f289050b5a082a050c03715ca2b9c006806b00ca01240118ad9157a24c42ae879f082a0a4c013852f07ae1e443b084dd12a215743cf855100de19dc18e8867101612d2024c03715ce00345708ae50a521e440244065806e2b945738abd1d3e0034787806b1dbe145c4a88e5d00461ae47398c831a121c44688876b15722ba43c8806915c2356c3ad80650c8a0ddc51a8cf51b0a11ec43a83310d66358c06f85d907ca17943d68ae515722ba40f78f39149a20d405081ef15ce205c2878ad91d3e2b9c57285170a6a0f3c1908e2101b6078411d889880cb00dc572800d12a22b9c3c8855115721e7c57080648143008404ac86f06e901a65268ae7102e07fc0308a9f03ce2b640688155015e0b5c08382390852036c034406595d2293457289510aba14a403e8ba11182220447288f30b960344431845305cd01263cf8ae50aba053c4a88551063a22044728867030d00de56c803715722ba455e8698806f00342648791001a20d455c8ae915ce018401b89930c8a0dac1bb8379102e293455e8049012a2ae401b800d15d219144c9836b157a2934024802315ce205c1bc8377106a1e7c030816512be01945738ae903fe01843178869098a09540a3806280cb2b8432680ab15b2019415c83ce812b028432680ab15b21d1c04a80648143008c0068ae115ce2ba40ff879f00c22b6429a80830142080431740a1906a2ba443484c5091a122412a814702a606bc197832701b616b433d81e50249025615c83ce81072b6429a817b079d01965708ad9146a0ddc122833510de194c06381fc80c720d456c8535010602740788515024a122a024c02315d20dac1bb899315ce0184328864d04962b84352862f04022b6201bcab915d212044018ae111b211d42bc80a10786025401b872b157a2b6400680230f3e120c20a83350ac60f1201bcab3157a2934573881715c22b643df87b50902003441a80230f3e1b440708063001a008c57087bf15ce205c3688ad903fe01840b18049006e120a031c06503fe01841a982c1057209141958321047e0eb429a83df00c60cbc0d7406580ca05743b1856d0869057652681d311861a22070cae107ee09141d6404995b20124160823f079d0286573881715722ba4240880311b22b8456c87bf08ea15e4006802303fe0184080865100c60f243688ab30142012401b40a1957a120a032c0ef09e615ec12280db10e615f201bca4d15b220d420a88c90e1a27f405c803701c20282024cad906a61aa405c80648027004c008870d0905008e0068adb0f3e008c51a826680472b9c024800d004619ac19b815c80472b9c024800d15ca2b6c27b865905ae19ac18e81ff00c22b6405781070472036c214809f00922b940118ae7071622ec111415d8b3e2b944a8873505f21fd40b74049809204ec5744065806e03c2024c023001a2b9c03083930eea04e41b88ab908662b6455e8a1d066a24c42bc81ff07ea0ff41f681a908ee0e7c1dc824a80472b6c0068ae70f3e19ac51a826700ca063c3c8800d09022b6c51a86450f3e2b9c41482670cd620d427b81ff00c2008c4a8865905ae0c7456c8873015e041c06d8429013e2ae423a85790e0a1f9446d887710e1008e006848115b628d4322879f15ce20a433582670a6e01247398d0919061c44688876b02763ce440184750eea3b7c74f8e5f0a1e388468487210e16002c1df86d905be177c1f285e50f5a2b843df848115b628d4322879f09ee12e40ae839302723c3c55985d71b0a008c2378e811d2e1f4c3bf851d1dde0eec1d3418f95722ba2032cae512a201945748adb146a1914573866b0f3e099c1c9813915ca0c742ae879f105213dc3c8865905ae0cf456c893102b20a1c25288e511e5061e47982d680cb2b9445f82fa8093012455c8ae88093003456d804900e22b9456d818d07250126442888d15b628d41f48abd0f22191456d80610092061c32c404995ca0cd402482c305720caa024c1ff11b20cd433a804915b224c435480650e11061e35f8ad88047140c01184ba82f71454363415f8072) (q (ReplayFast.packedGroup 6 0x1e7c24082bb016e167c55c8ad908a6200c0508377068202ac35281cf12be144a055c0b1149a2b9c40b80ab01b60aa2055c57b024622bc467857f0a4502863cf800315ce0aec05b80a10156124c35240ab8f3e000c00c8ae705761cd45268835144628d451880b7102e276c07f89e501560c6c06d82a8815700643cf800305762ae42cf80b7115e147c291844d07ce14840ca856b0e6e02ac26b81b10fad02ae5738a4d0d12036c15440a184922b9203bc07715c22a7c321858f06c220d433d80db013a02dc154409d8f3e0aea03bc00304c601da041cab915d101f67778537085a150203bc79f04b20aea035c06b15ca2b9c55e803f03de01dc139808280ef000c3cf8259057501ae55c8ae8807f0064001879f15b619ac51a8267157200fc574848115b628d43228802807f2b8454f858f007e293456c86890cf2036c19a8326807f1e7c15d82630561006600c8ab915d100663cf80190df2000c2ce82ba80330ec400c40259ab60e4200ccabd004a00645268ae50aba1e7c5738a9f102e2b64035898f107e22f407f86c90136074c03b80b7007e048c06d82a880ef000c14f406b80322b9c40b8a9f149a000c06980a5088900fe13188b106a6182c2ff403195ce2a7c22a8397063a19743ae40199b0a00645738817149a167c2298c8315b22ae426780b715c20094572855d157a1e7c15480db06a638840268031000220fc0b088bd0d9219240358553092618bc3a0820100fa2b6c1b88f0f1c1a356c38885b50ba20af476f8ae515ce145c5708e5d1d3e00fc0e681cf0c5e350c36d8201043631ac67986cf01ca02ac43a84230da61ca40db82db07ca179c3d683ea807f2b9c40b86a5013a1312018c0190b3e2194573802515ca01840188adb007e3c3c0b3816a807f0064641803119ea2b6456d8201082a1cd41a0859f10ca02dc55e82a906a6388406d8d8515ce205c526802515ca145c2298ab9099e2b842ae8e9f1c1a1e7c01f81cf092618bc24b84990f7216ac11e853b18d6009c09780ab11ae278201fc45315c221a412a812f115e149401f406b95ce205c52688690d4a0612026c57b04de13343a085fe806300642cf88650e6a36145738ad91572133c05b8ae1004a2b942ae8abd0f3e3424457852309620134787826b06e214a4018404d99061c44688876b0c762b6415480db15ca2b9c28b8ae10aba1e7c01f81cf092e100c0948499040233ca01fc55d10d214c4090859080332b9c56c803f0f3e000c5708069004a2b9415d86f7093a36140638817149a397455e8e0d00c2320c38885b5015e2ae47398e211e72145c74f8eef0d4a21a42d582230552123424480211e1e036c0f783790af61f9456d8cf31006350c04f830901ca11f410d8d4d01f6006476f875109be081c3d18236807f1e7c00182bb15c200945728abd007e0584026826b00ed00fe0128ae515721e7c0018ae100d201ac05d80b909321a946418c6b0b8e0aec37b849d1b0a031c7108f390a2e397455e8e9f1c1a3bbc76f80a1131e114c02680d104d61c346848a0f1e1e07bc688803f15b633cc1fc876b0e1e083a050cedf1c1a171c2da8d4304360efc15e8c830f3e0094572855d09f639cc37b8e21102e293455c8f390a2e356c72e8abd1d3e092c070813f10f215ac6848e370ce634442ef85270ed60f94457875b1a9a179405388751ac61eb402681e104d63c3a035cae1004a2b9455c879f000601a44348489091a1a9464185c70aba13ec739821f05761bdc24e8d85018e388440b8f390a2e397455e8e9f1c1a3bbc03082a901b602843f2826b013e3c3c07d80e10f9a114c23e80d1062e342455a8ab308ce044468887a30ed60b3403540ff902e29344f28147049503c635786ff0d65038640b87e5149a226427d89e50496065c0a381d30246047c17c80d1062d037e1378740818f2b640128ae50f3e000c570806904c6222c2ae8abd1162087c27d82bb014102ae76f8e731cba171c06a875b10ea0cc439483e50bca1eb46ad8eef00d6078426f8d63021e1aba050c817149a1a9402687e5131e22f4174809d8332092a035c75b066221d42f740258f3e009437c859d00060aea012c06b095a0092035cab915d1009601286ef066a2af4001809d016e167c12486750552114c573826f01b6205c54f867b0c9a29340c181090cba065c0e9858f092601aa04ec02500060a7a035cae7153e205c52684810f9a060c3268147032e074c320856d038a0c1a012c09d004a167c22983b100d502763f78ae880d72af456c80b70286293402b8ae1066a0c8c249879f0b3e2ae41368ae7102e0aa406d867b0af62b8456c821f10d2051412a876d013a15840cb814703ea023445787230a4614842b586f7025e1642012c02515722ba2034c55305750096001879f05de2b8403586fb07a601ac37d855315c22af43cf88d906ee0de456c84830a6a0084386809d0ac2023427d8ae7102e2934035855309021f3435289e50dee12745708069157a1bec46c837906ee092c0a38ad90a6a0aa406d8899032e120c386809d0ac2023410f81f5004236142b5866d04520f9c1b18a23034226943cf8723004a028434a8a330d220c5c2c284c1033e23ac1d440a184ae0a340df84c0804b2934573849d102e279456c8a2303423c3c56d8cf314662ad43a28ae70496205c52689e5028e14dc6848e211ce6) (ReplayFast.packedGroup 6 0x3f4284808f039615cc410875312c2220c4b580ba81371c4c30686d880d3106410640599a862b5c6ac8c6d0cfe165c684403195ae016455e8ad9008600c457081ef00c30cf4010845080632af456b8ad915ce205c526897d00d205840ce8a9f044600c407780fd0a12023c17c81cb0ae620842218961110625ac49180ba80632b5c02c8069157a2b640218223033a2b9c55c897d013601843778ae7102e069c46085730f2200c2030c569013a087c030815102020f0204ec9a50155026e56b805908622af456c88b11c4201a44be8a4d0162177c02182231e1e0674377851b15ce2ae46c286b90a2e31b42e382af19061dac3898e730dc23a7c7068d590e16026c108849d110e342418485e319ea179426583c70b7a38542a5829900e639a474082ed1d2e1f4c04e40bb8e4a288a058cae7153e205c71a8e3710f219042e686310cba1b5204eccf51e7231b414c8e691cfa3a4c1ac823308ca113c1b588d91dca39746a1820281372b9c54f8817118215cc410809b017a21e40bc404395b61e743238a2f0d06010c2a2406995ca2af40348adb15ae02745728abd15ae00f417a409d92fa28bc01e868504de293451140699572016404e8ad704da01a204ecad715ca0d140208614813301041a2824509a62d1c485404381a204d4021403b87020e0c01d406b88560dec026405980b21322034cae511b2120403a838f0cc1016604e8059021202c456b8ad900d22b9c4b280ba80d302bc2df405995ce02740b480c700b22b5c0348abd102e01841b881e50d4a0264526841b02a62b6410f80af00d6040419981b50841031e56d879d0c8e13bc432815715b6191c3ce84ef10ca28dc5458633024d02c6038806515b501a6573809d15ae2b640348109018e259405880ba818f109456b80af102e293441a889901b60c92034cad700b2027456c8069018e2b5c0578714818f2b8454f88170dde2a2c4a188bb12ca107c01f80bd0b26223443e80ba80d30ce41a480c702122b6403480bb0d31031e1b8833906922b8454f881711b20ab4526897f0d3e10e205dc8330cf502c61b8822481572934402409d95ca2ae4204408f8f2e1ed43af858a80b328b4573808f15c2123c04e8a8b0ffe25f41b5827b0c2602ac570848f15b22b840a88313149a016413f820881572b6c3ce86470d46099c24a409d811e2b842478ae506d6184a047c36b15ce023c54586ef145a2b5c1a6897d013a2ae42368399099209ac2c6409d95b61e7432386a302ae099c01e84d50c4613bc0bb83730b921f1c39987e501b60aa2047c36b15ca2ae446c406984ee176a026c16703e500ee01084e28033023c573801900d20134058803a809b00640478ae700061bbc026800d06d62ae4118404d807e00341b58ab911b2167c2ce845315b2168405b80690f3e02aa01dc08f15ce205c526800d00321bbc2cf859d08a602dc034855d0f3e0184026836b15ce2a7c0f180db0fca1cec3a785950b46279c24281390075013600c808f15ce2a7c00186ef0b1e00fc40b8a4d001a0dac2cf859d08a62b6455c85a1016e01a42ae879f0552036c1a9804d0be20c740e982f901d216643318adb13ce10540c8819702b60272058c19d02c21cd2055cae7102e293454f855d0552166c23680db06a61214298804d0b2a1ccc34388ff0a56279c0c88197013b130c06f867a80330274006836b15c202ac0e68493011e0544573801915b22ae42ce85a100d215743cf852903022b6c5268415041208042098749016217ec1de84d8816308f401340ab801a2b842478ab910d1023e0068ab9011e154c3778ae1091e21a2050cadb19e61aec0dc409d801a1bbc570848f0aa62ae4434408f80061e7c15d4069811e167c2ce845300d22b842d08ab9016e2b94006879f066a1d64124826f149a288c20b80dd06d6056a047c06900062b84377879f057501a6572800d091e2ae40b84019801a123c55c8170801b0ec4034859d0b3e003400c8ae90df60d9c573807995d22a5c29e401980f201a400c800d15c2167c52681e715cd020e294840280f3018403485a1016e2b9c00c800d00f2205c5268835010615ec06d82a88107167c573859d00720d0419b8ad9043e2ae4041816706e20f4c203808f048e001c1ff85dd0c960624434408f863a14a4440408380f229342d080b715ce167c2ce8453106a288c41a82a910ba122a03ccae7016e14542ce859f0072076435482b080d301a40018ae10dde0272034c0030f3e0bbc00c800d00061e7c030806900f20aec37d86f70df22b9c01c80d115b20b5c057810710d203d404180fa80f32b9c00c800d0f3e000c0f880790575020e06d808e801b0ec4006407d865a399a031cae70a6e39cc389860d05fa1b642ef888707ca11bc2f28e810f5a01f2006c00d0b3a1be4001879f057500360068902807f2b8454f8642801b00345728abd0032132434c8ad8801b00fc3c9803f0df62ba43778ae10aa62b944348489091a1bdc00c840910d62b9c35288d913262af43cf8083149a092c07f8a2302a615ac339852715b2087c1bc837700c2018c3dc895f03aa06bc197800c810700fc37b80190aa62b9437d840911b2264c56d8a350ad101de34b827880d701840a98716807f01ac5728abd007e1a6456c406b8fde2ba201fcabd15ce0064001808300ee01ac00c883515ce2b9455e803f0006)))) (q (q (ReplayFast.packedGroup 6 0x2acc2c0403f9e1e015c6a688191a22342200dc291007e018200acad9005239cc70688b11c42013c6c28c830e22086c3858875110e10c4394802315ce2ae479c8ae1015e145c74f802d1dbe31b4157876b1a9a12ec70a81d10bca1eb4031801b1d023a5c3e9877f00ce205c20a8041067a09140888015017a0a5c33d86410d99019e72e8e671cfa3a4c1ac8ee3089e3c3c38a406399061c44157876b1a9a12ec70a8e291ab2110406f8d08809f12b456c88b115c2008c56d8ae7015e03a408e8817149a013c00c888f01b60aa2030c09d010a1c3c207852b07aa019a027c4ad15b22b6c641871119e60394389870b0dc231b435780fb1ab2358c2fe804e80af3bbc76f8e730e5239741f285e50f5a35646b18e21097601460f080d1002e0382027cad9005239cc5738ae1004622c455c8f391c1a388444384310e52146c6ac86e11906145c74f802d1dbe350c3b489491c2a074471485e50f5a00d472e80c51d023a5c3e9877f04463c3c0678ee306b23a4c73e8e671b0a110201ac0c3116203a408e8a9f102e29343ce86ef02222acc33d81230c8215ec26888dd11be165455a85a880532b6445884ad005200d40f7806115b100d65738817149a20d401181f115b612b401a83370aba254400c873509d2195c447856710ca057a01acad9006a02bc38a403595b628d45268835009e33cc63685fd0052008c5738ab903e2350c32284ad1b0a00b476f8e9f01ea3974710850f19061c4467980e50e262b6437086af0a2216d41df8adb087e03c416f85df07ca2b9c28b8e730bca1eb47878eef102e3ce404380c501a23a0477f8f0107ba0f844ff80bb01d623343b48d5b0069013e0148ab915b212b4057803a807b02bc17f40298dca2b64057802315ce0cf4458802901b60c9a014c817106a2b8454f8ab515661bbc0144035815e0aa406d857b0c820a7431c40298cf61f943208029012e227c45083610e860d543da831101b20e82018c33915ce044400c835f1261008e0168ae5090200c401e80310dca2b940168035009e02cc3dc8022807b0144018802d007a2b9a028c4d3082a1dbc12285010e1900f641a8ae5090210543b782450a020c1408988a50cf500c655c8f390dca00b457284810672397c74f8edf15ce2b6c679879d0e8a16d401e804f0d0a1f8c1938e2100a22b6c51a8ab90dca00b4572864511b200f4018868480a3036c52688171c1a04b42bd876f060e0c04386826d1e1e01d43dc8d43011a073402d855308ea086c5708227074e03542bc83bf0a320a0c1dd845b1c6a196c031403195ca1204122828907e20422016c03104de041c0348057005a132405a8031067a1b942634031957a015c0188069005a0144131811f016b07bc05f80b4823f1b940348057005a07bc17f4051820e1322018cabd00d212b45268ae7102e01a4018888f01b62b6405782a8805b00b4570819d15ce04740288abd15b222c2028c02d0dca2b9c083805715b225f45268a2300d228ac020833d082a205c04c80af15c21bbc018888f12d6258434b8051011a127c4d885a2823b09bc40b833d093a169c410409992fa28945218a22805b2b9402b802d04de20d4269402d80ae2b94016811f013100b602b8ae515b2041c4be8069099229345118a2f023a1284253802c823f041c264411d95ce205c526806900620444447403b867a00ec1918493046102261f285e6805b2b942698415011200b4134870d12be04ca073c47b1905015e56d8107145e1e7432386830e962b9c4be8a4d0dca0c24073883f10ca047402b803c823b2b94545811d0682011c2ad871e823b2a2c56d8a4d061220fc3a580e710ca09bc19e897d145e0fbc3ce86470d0615a417c855502920c7402385a71055044606d896510e5042613480890db5041e56c84af157a02bc135834a812f2b8454f803f012d00c600c803080ef2b84377807681fb2b840a8831481f72b846ac851b0ead03e614582c681eb2ba416a404b912205d402540f18386146c34e40ef80160efc6a1813081c3027426f40df95b21b8464185970ed1022e3ca860080b3010c3e840498b8e344402c82f101e20122021c6d301ed007635d86e70085006e39e81ab05c9005600e801b002a2b5c057808a81bb32643128c9681af211c068c5d9018a0f941c440cf895a113a063c6d30b79030e3ce80c3019e12ca062ce210a0601ca05fc041082a08f408e40bd84de20d426940bb9c2e38a41be40b18baa09d200fc01f003a212a04ec0bf018622a2042c0cd019e22a200bc015002e212a039c46f0baa06da034cab915d1016614780d4808720440de403180622b5c55e803d0e2900c601884c9008500c60188ad715b22af44584031957a00c402c81cd15ae018456c405980b22af40188ad715ca01a4526897d0aa62b6434c88730eaa004c5118357145e0104572833906021dbc04289ab011a257c062405995ae2b8419e804108622af474f8ab91e722a2c0ce851b149a38844be86b90062154c63685c715b20abc05788191b0a2b9c7398d4301ae026c40b8a9f02c2145c07c8d4d00b222a425d88cd0bbe140c70b87070bc601cc2f28e811d2e1f4c171809d067a39cc57380af00823a7c710806b1e1e132470682991cd239f474983590466113c772836b082a180c3008e5d10e6015c240824501b619ec1d784e0813b201421c89eb01de) (q (ReplayFast.packedGroup 6 0x73c067cae504021ee4294805c802f3b7c6358ad7017e234439f80691cfa014c004804f02a63c0426f80cf0d02005c178810a82eb06741a881ca81c72b84071800c82df2b94545855d0f3e0be40e5844908d2254c0e9408d8aba23b43c440059a1231ac6798507000a2b7200dce2118d6171c06a8713011a177c43a86d3003505ae37983ca80e70ad403941139ab62b84635809715ae00940898048829f067c08340c78a0e388404b82a1108e1af4063410b82161862063cc6b0176031c30c4063829e2094031405598d63b7c05f88d10e7e01a473e80530c32002415a804f01ee01540a94163949a058a048c603012105a672e80bb1cfa01843e980d1017d059663580bb00861862093c12715ad037e76f8c6b0b8e1c4c02b8507028e21d409f82c90f5a38843bc8847018a1af434687d3017e1cfc73e80bb01be18620b1c0db01b2208424e407d9c42221c635850700420a8434688470fa61af405f873f1cfa1864063807c821f31ac2838e9f15ae06dc34687d3017e1cfc73e8619056a03dc08780dd040e23346a1867e80b3383476f8c6b0b8e1c4c02b875b10ea04fc16487ad1c42356c2838025054206cc35e868d0fa6016405f412789e217fc345812682a3191c10c40fb8fa618640a840d181f6032c068415d8fa6233405f80bb0b85054673e873f017d02ee71080ba817f3b7c05f40fb9cba2b9439f857701a33884068404b901a012a05fc06700d2014c004804f02a602fc1ed8eef0d6902460a88f0280e70244039815d0f5a17cc0298009009e054c46887d301f618642ea807c82bf3c0c0ad415d9ce6018a008cd430c35003e0078011118d025e2e3809715b901467848050817f3c2405f415b9e1213f20abcf0700a1054e78380be82a33b8c30340919c2e1ce2029cf0f00a5018e0488062829f02442f3401b803614420a3c6b30a2103b60768ad68103114c04040418e02010209fc2df011904d643a825b011904ce1a985ce82071c3424140e381fa040a010cc6b01aa141c3598d6308de008436980e282632b9454586de81f30d4c13180f1126210dc02f8221049e03e2096c31d090a0eca094cadf0aba25543bb4115822a05fa093c6210a7d049639a88f480b31cfc73e8e6700b20cb202ecad70f3e2b942ae85950a76017427282f682431fe42b7411f95ca100c17c87dc812b2b5c4a880948163388407b83650161047656d87af0f9102be3d380ae816b2ae457440a18cba2a7c4f78a4d12fa1b52002c0a1000a02d2089c67d0d76062a088cad70aae187c1ad410b804a1af2083cae50536041a084cae5063a074c29488e480730cdc01c4107871a1592081c6170d6103ee47b806481eb2b944928559098502be08780ae8103072c24e8080803328d400c40d981b60d4c09140a199e631ac56b80a101b103c613183ce81d7086c02b40cf9932325c27a8627019d039656c810b0821038606584f4817702ec73340df8da607e2058ce2101620b1206cc4f50b6d035e135824881a31cfc25b830f0cd21802067c62908ad030e390872680ff1fe403f40478c8e28bc0234097812e035205fcf0f09f102f678384fc816b19fc18c87688167114c07f40af882a040a00acabd0029025e37f86ea812739f404e861880d317dc03483db1ddd019e7718066811b38842ef85d50e51021e3028f0480d31dfc2fa40678efe3be2032ce831d31018e74085e880c33a0474c40578b6a0efa005c00b077d014e79c85c080a33ce42e2404f9e721432022c05315c90106229822e807f2ae4571403d808a2b7a01dc263049900d62cf86c28063030c56f402d88be2b5a014c84506dd008e37287e28043024c062401b81aa1aba00ac01515722ba200cca4d05cd005656c8015003207bc256803c803312b46418cf301ca350c6a680351ab6358c00d8ad9002a00a438887130c36008c5738ab91e7222c440b8a4d0862383405785171d3e00b46c2887500420064018803f1e1e0c9406d8a21111d008600d8ad9002a00a46a1802315ce2ae479c8cf315b622c42188e0d0dc2145c74f802d00820dc41bc80211e1e120c01d4041805a3a7c56c801500522b9c0118517086238346798d4311622b6c00d8ab91e7202bc37080f500763c3c38a403f9dbe39cc3948e5d07ca17943d68eef1c42078400f8017013a081426f80d6806b006c56c8d4315ce2b6c01180351b0a2b9c0118ad9005222c45268817015e2b6c074811d04463c3c00a8cf315723ce42188e0d0dc2145c74f802d0076006444780db055100ee76f8e731cba320c38880e50e26186c43a872907ca17943d68eef1a9a388463685fd087e021c028401b95b2005455c80af00750056256802915b2013c6c28c830e22350c10d870b10ea008c5738ab91e722b8445886b90862383428b8e9f005a0054018803f005a3b7c74f8ad9005239cc57380230a2e10c4706804f1b0a320c3888d4304361c2c43a8729116200540188e5d07ca17943d6855d0f3e2ae479c8ae10dde38841b5806b1e1e006c00c8ae100462b9c56c88b1102e293405780e9023a223c06d82a8803724b400d84bb1a86353200dce15018a38a47408e970fa61dfc0678ee306b23a4c73e8e6700361f4201fc03f15ce2a7c00686ef06e2059c3cf871d0956019409682810aba0f645268817048e15d406980a5108a225c222888f143a06943da87bf12c2) (ReplayFast.packedGroup 6 0x640aa8ad70b3e098c2ae879f005a2b6c20a8025001e08f4155806c80332b8c1d8801715b20d4c1318019016e0c8200ccae30032076456c801704c62b845738ae515ae15743cf84ad15ba00dc56d801d174224c41e783770a52047a00ecae315ce2b8400b8ad900322b5c256879f15ba00dc56d834104c62b942ae801d06ee03b4498852909e21d9200ecd850b8e2b8c5738ae1002e2b6400c8ad7095a1e7c37b82bb15ba00dc67980d506622b9405480391c1a1d6c43a872915b63424283805f03fe0d040ec835304c60b446ad8ab90a2e157472e8e9f0a6a39cc19482c90a66043418f80e51516320c11c8edf022604443d6801d021d00de37b899103b20d4c1318ae515ae15743cf84150552010c07c893101720ddc11e81c1019e14a42c3853b1742130c15f812f149a05ca00cc4ad003100960f78201006d00665738ae505f2005c56c835304c60b445708ad70aba361401e800103e238347398add1a12087c0218adb19e600ec05b8c8306521994098804700320384012403b95c2005c56c803d00022b740218cf315b634245738ae51ce607c470682f915ae15746c2803b0196076c066892509ea01bc00c8c8280772b9c5718ae515c2005c56c803d000239cc6c281f11c1a342456e804315b633cc05682f905a22b5c3cf80490102009200ccae715ca145c72e85c700320af404b875b10ea1ca41648e9f1dbe1eb428382d11ab62b845718ab90226043c0db81bd0d1a00ec3e98eef00a901be0908ae4804b2b9c57285171cba171c00c82bd012e1d6c43a87290592141c6ad8ae315723a7c25e8025036e1a343e982a7017e027439f86491cfa186415a88cd1a8619fa024cadb131e2a2c08c8a2f0c8e01fa023cae512421fca021c1ef01e100f65738ae505f2005c56c835304c60b446ad8ae115c62ae428b8ad70aba39746c28e9f0f3e171c43287350396049415d8c8303ae11a404f81ff15ba3424067805f012e2b6c67980f31ce61d6c19886590a0e21d47068ab502261ca40db82c90d1a1f4c153803d021e346c68e86e3003a1ba4428894b071a017201ecadb15ae15744be8a8b02a204640a480468033350c075401795c60ec400b8c8315c62b940aa8d0915ba2b645708d851d3e006401e8ae515c22b6456e80170032320c57181551c1a211456b859f1a1215746c2879f0d7207bc739804319ea13ac01a806f001a03f438640439dbe3a7c0778c6b0b8e025c3ad8875027e2b9c57285171cba0b243d68d5b15c22b8c55c8507004a03140b48043021d00f656d8cf31ce603ea00cc84515c6028c0528ae7102e293455c8ad70aba1e7c4be8a8b0d4215a44d2876d10d2154c29d401795c60ec40848edf15c62b5c04a8c83016e2b9c572803d05f20d0446084531a1203bc2e380970eb6361443a813f15ba2b6440b8a4d1c422b8455c85170aba397474f879f055239cc06d82c901661eb435c80dd19ea006455980831c1a3bbc006888708e201243a08059156a005a06ecedf01de31ac2e380970eb621d409f82c90f5a29347108d5b15ae141c01280c50d1a1f4c05f873f1cfa059405d86bd01ee383464c8c9701ba1dc2084cae315ce2b9401e82f9092e2b5a04ac09515c62b9c5728ad9007a2b5c256879f15ba320c570855d149a205c08b811b1dbe2acc55a82f90682342407785c7012e1d6c6c28875027e388455c85171cba3a7c32c8e0d110e012404487ad01063bbc7398016812b2b6c67a8add15b21ae45718ae715ca00f456b84ad0f3e320c2ae8a4d102e045c08d8edf05f20d0468480ef0b8e025c3ad8d8510ea04fc55c85171cba3a7c283816f1cba31ac04b8507004a02ec7108d5b15c22b9456b816501ee1af464c8c971c1a187c04a8645021105be01280c50112109c3d687d3017e1cfc7398e7c802f025c346801681070dac041411b95ae125c17c403d95c60ec401e404998d6171c04b875b10ea356c57080c508de1b4c024403d95c600f456b859d0f2639cc64180b71a122b6456e8ae51b0a3a7c573811b0552036c40b8a4d15c22b9455c8ad70aba1e7c100817904de12743a0834100b20c7418f84910c6e14a208dc0b315ae058424b81ca81672b945738ad715b633cc01c80fa80b317fc10b403d82362b7456c8ae715c602cc5728adb0cb238346848cf30a0e2b8c5738ad91dbe03bc2e380970eb6361443a813f1ab62b8455c85171cba3a7c6a1803d036e320c04480051ce61eb40b4816f00b103ee7068edf01de171c04b875b10ea04fc5738ae50a2e397416487ad0a0e38845718ab9022601640db86bd0cfa1aec346870f01f5027628385c7012e1d6c43a8d5b15c22b9c5718ae51572145c72e809d0dce320c012810e82df1a9c46640178fa6005a059cad70f3e2b942ae8a4d102e045c5708ab901660d0437b831d02de073c05c835c8167205c5268ae1157205ec2a986f910ca21a4352849d0002123c059817682f72934570816f03ae02e424e817882df07bc38680ce822f13ec08b411b95b22b745738ae315ca2b5c3cf816110ca0aec0018ae502c2219440b8a4d15ae15743cf8117023609a41af816f01b6076435b411b95ca05844328a8b00b9045e086833f126209bc44a8117023616920bcc81715c22b5c572855d0f3e07bc15480db0af6223c006836b01fa14a4386874104bd05de0f785350d4a0364154410b90d2))) (q (q (ReplayFast.packedGroup 6 0x1e7c1d8802309060aa4511841501b611c433d885d00262b8c56b80050b3e1674229800f00222b6405b8143149a0cd40118a2315ce0ec415480db0cf6068c55a8ab3102e15ec1d5848308e22a7c377879f06120284457851f08960b4c0f681bb0c6213440e985af0326023c01740138026091420e8017001a2b7200ccadb01d212742b483090762105c24182a9048a036c2388add001a20b41dd8170802f1054240824515ae0dac41b8045027202342ba401381a60504020400595ae00446418ad915ce2a7c28d800f1b0a3a7c57185c7053e1ed43df8add1a12000c04b8713000a2b5c0088017053d001656d80e902760ec45598483002604cc00c826f04da0d7c76f803501b62584526881709020aa403d80b90a6a051403a87b91a863564385805b0de2026c23a8005026a089c1d388cd082e05641dd8a231c1a3bbc4c780730d5a397a00bcad715c62b740018ad9001e2b9c1d88ab30266005c0ec84150032091424085008033003c56b801115b204cc5268ae715c62b74001848306be258413787bf0f6a2a7c377879f12fa0264050840114461b5c57a8a8503d216e426a88fd005205ac4d686f50395005e241810306be036c010401195c60ec4007801102662b62008cadd15c2003c5738ae315ae293440b8ad9090609bc13684931572038c0a2888f017205f2007cad715c6003c56e8011014a029c2228003004a2b5c0078ad915c62b9c56e8011014a029c256801700323b7c13186b915ca05547068d850b8e167c68480970e26015c15e8ab3088a000c3df81ff0a362ae428b8e5d1d3e2114014803519ea039c0a388750e52007477789311a8607043bc8533108e119c0db80890f5a17cc0298009009e054c46887d31ce61a32012cadb108a00d2010c0b90551007602f84370202053407c401995ae003c56c8ae315ce2b7400b8ae500222acc05280a7088a2b5c082897d0f7e07fc256855d149a205c014801d09ce0324055859306da0ed200bcae315ce003c56e86b90b8e2b5c008879f1a12025c3898ab3014a029c22280030f7e1ed457281551c1a1bbc2568c8315b20f6428d8ab90a2e157472e8d85149a205c4228029112e00d444783ab19ea2584073814710ea005c5738a9f15c62b5c0828a8b013210041ca4017802e264c00c8d590a52165200ccedf1c42221c2e380970e26015c15e801b1d3e031c010842701120b2c739807c802f2b9c56b8ae307b21bbc2ae879f0ad2068c2c0401180322b5c5738ae515c6003c1ec801708a6004456d80e905f21eec40a80b715b20d4c13183290aba011c0748ae315ce2b5c57283d9153e15743cf8ab5156600c438181d305b217fc08a84f1024e009429f401995ce2b5c5718ae5001e0f6400b8adb0f76205407482f908a62a7c377855d0f3e293455a849d010215d455984db0e0600c4091801912c223a434b8594803329340e982d90bfe225a00bcae3002202dc00b8ad906a60ec4154401795c600443c88ad715ca005c4aa894b15c62b9c0078ab5149a2b7456c8201002202dc1ec8453153e2ae4256802704de09a451180190cc6030409b86d50bf6068403b402795ae1d0200cc33f102e0be40e5857511c204f4193401795c62b9c007801700222b641d88817149a02dc56b8ae507b2114c54f86ef0aba1e7c00c8817149a105454f86ef15ae2b942ae879f0682198c3f880c1026e0aa436a813901b60f5c02c83a7025a009a00cc2f90396127400c857516920c9c06d831b0ae2239c12f4019902e293454f8ad70aba0be40e5849d0aea182406d80d90ae21d84473859480232b8c573800f15ae2b941ec8453053e1ed43df802d15b2004413184ad00320cfc498401995c62b941ba8ad715c6003c2568ad915ce2b74008805f04c60a7c0ff8ae507b2114c54f8ab9149a205c00c801d0182193435685690ca215d434a802a805b2b6c07487bb05f200b40748ae315ce2b5c1ec86ef0f3e127426d8128805b2b9c40a8ae315ae2b9454f855d0f3e043402387030062074a012ca4d093a136c083819f0336226a00ec05f086e04040a580f880232b8c573800f15ba2b5c56c8ae500220cfc40b8a4d053e000c3df87b507b2114c377879f095a24c413788951446068c0944011949a2b8c573800f15ba2b5c14f80030f7e1ed457283d908a61574299802d15ae2b942ae8ae30f3e2b9c40b8a4d001e2b7414f80030f7e1ed41ec84530dde2acc008826f06be22545118961004900466c28ae315ce003c56e80170b8e2b5c14f8d09012e1c4c5728ab90aba2a7c1ec84530f6a1efc0018a4d102e14cc3cf810d156600740088875095a2b646a181351cba145c64186b9006e2b9c40b8a4d012e146c74f80db05ba223c7398e0d093a037c0748cf4806f00646ac8ae315ce003c56e86b9149a342404b80171dbe2b5c57283d908a6320c56c8a9f0dde146c55c85170aba39746c28e9f0f3e0dac6a18671108e031404487ad006e121448a85950a562e84395887b03221b5201bcc6b012e19c442380af1ce60bc4346867f02b900b656d80e915660be424e889709b6053a012c1a30b01007657280c1030603fc17c8897063e2a1c2d84019949a1bbc56b8ae50aba1e7c3a3873113b609541b5810b085e165200bcad715ca0f640ce849d02e9003e57183b1002e098c56c800f067e24c2007cad9002e2b745708ae315ca) (ReplayFast.packedGroup 5 0x9ac01a852908c2100c17c805c800f001c00c800504d612ac526837115ae00340168ae50aba1e7c573881702ce0edc1238575001200ac56c8201000a09ac0168ae506e212ac56b8167076e0064526800d15ce205c3168a210a8e0082004cae1153e069c3778ab50d5a02944228897111e25840088a1d156606942c0400780320014015826b095629341b88ad7001a00b45728ae7102e2b6c014802d15ca2b5c2ae879f15b617847068cf318d6342404b800b15ce001401580071572006476f800d1dde145c72e8e9f1c422b646c28a21057a320c01a801b00122b9c56b8a9f034e0a7c22987470495002600b8d5b0186004c35e88750196076c06680c509ea02243d68e73001e0094340867d0fa61b0438788d10be618640044013803238846848097018633cc283802d15ca2b5c2ae879f15b61784706800b05fa007c6ad8ad915ce2ae45268eef0a2e39740158e9f102e00146c288751906005c44386bd018a018c3d68a21111e25ac013802f0be61aec0b280230fa6234400986b50e7e39cc73e402f95ce2b9455c8eef0a2e39740158e9f1152186401187d311a201a400986b50e7e39cc73e402995c2069c56c80e9093a223c01a80db0f7600042ba816d0e31001e0168ae515ae2b9c40b8a4d02c200a4002802f02ce2b9c0168ae50032293456b800d005612ac40b8ad90402288444780db00420e14026862d000d00a65708a9f020a02ac55a80c90d5a00a424d8ab306d900be0168ae515ce05845458ad70aba1e7c56d811d0c8e219438f402d800a00ac34c8ad880572af4571400395ae2b8c3cf80030575009e56b842d09e204342d28955129618aa00cc005004e18fc00c826506e2197c56e4027800a2b6c0138005142a2b5c56d87af003206342a2825111961532013cae515c601c456e4019807e2ba2009c15702be009a004c1571cfa004c004400f9cba1d14375872108f6051c43a8e0d036e1a343e98e2101ee003c033806900560f6c0ab8d43001202c400c402b9dde1ad40288009009e057c0ad8eff1e02021c50083e30116180a00cc04f0c020062013c04f001318fc00440259cba06dc35e8e5d15ca1a34030809308c5008e213837f00c9007e2ef8729003e021431e8032803b2ba4573898d050a01e200cc0910179005e6418d0919e6141c56d8add02262b7a007ce5d017639f40074013809e1cfc36280bc8017002c04b872080232b8c3da879b0575003e72e80d0800b2b7c0028abd15c50016571800515722ba2002cae715c62b5c007801115b200142cf859d016e2ae42298a4d00322b9c0078ad700222b645718005016e050c40b8a4d0b3e16742298a9f066a)) (q (ReplayFast.packedGroup 3 0x1d0456c89310b3e1e7c004855d15ce1184294812b1742047a004c00315ca007456e8ae3000e036c00c800506e2293456b80010b3a167c1358453001a1e7c0018ae50aba02dc5738817111e1274060834115c21d04294804b00b2100c0e98adb01ea059c38c4007800a00ac000826b0c11000e57180b5000202dc01580050956035a000cae3000200fc574400195ba0014255800706f6002456c8019149a0014015800700d62b6c0168ae5095609ac573881715ae069c37780e9093a0da4001888f006a036c3dd800102d900265708a21001211840014009800e2b64573802d15ca00140358adb06f62b5c2ae84ab0f3e) (ReplayFast.packedGroup 2 0xadd15be000400a8ae28003000c572801d15c62b745738019102e2b5c3cf80050c7e00241bd806b15b629340018ae50aba001c06d8001016e09ac3a080590b3e167456c800b15c22a7c3dd80e9006222f40b1400b95ae18fc00080b700062b94002802b04d6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800088000008000000044004000000000000020084420000410000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800088000008000000044004000000000000020084420000410000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800088000008000000044004000000000000020084420000410000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 58, 77, 82, 86, 91, 101, 158, 170, 174, 207, 231, 235, 251] 0x800088000008000000044004000000000000020084420000410000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j5.mp hpred)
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 41 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j12.mp hpred)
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
    exact (j7.mp hpred)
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
