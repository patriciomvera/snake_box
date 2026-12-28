import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x13f677282)) (leaf 0x1e22c4568a9)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x1f23d4798b5))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ae354698c3)) (.fork (leaf 0x19a2744688b) (leaf 0xd9dac248)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1558fa)) (leaf 0x1c634c61883)) (.fork (leaf 0xe21b435865) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x101147) (leaf 0x1d6394718c3)) (.fork (leaf 0x14227c4b88f) (leaf 0x1338b6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x15d6b3294)) (leaf 0x1822e45a899)) (.fork (leaf 0xda1a432825) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1ae2644b893) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1da344668c5)) (.fork (leaf 0xea1cc2a835) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xc214427811) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x16e2bc548a7) (leaf 0x125643484)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1458da)) (leaf 0x1722d452835)) (.fork (leaf 0xfe17c2781f) (leaf 0x1ee35c5b877))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ea35462895)) (.fork (leaf 0x1a224447889) (leaf 0xe45c1380)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d234464889)) (.fork (leaf 0x108a0f) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1ce31c53867)) (.fork (leaf 0x1c22844f891) (leaf 0x1368bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x16bed029c)) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1ce19c23827) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ba3546689d)) (.fork (leaf 0x17627c4d893) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1de33c6588f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1de3ac6786f)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1346614c0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 40 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 49 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(conC h 3 (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(inc h 53 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x145683286)) (leaf 0x1e62d459893)) (.fork (leaf 0x1ba1742d84d) (leaf 0x10e1f5))) (.fork (.fork (leaf 0x1661cc1b833) (leaf 0x1e635c69853)) (.fork (leaf 0x19e27c4788b) (leaf 0xdfdb824c)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x2b9)) (leaf 0x1ae33c648c7)) (.fork (leaf 0xe21bc3582f) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1d239452865)) (.fork (leaf 0x17e27c4781f) (leaf 0x110e1a432))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x14c8e8)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xee1a433827) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1be36c6585b)) (.fork (leaf 0x1422644a889) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1ee1dc39837) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1622a452889) (leaf 0x12d653278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x15369f28e)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xd619431823) (leaf 0x2023c470881))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1be35c698c7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xea5cd252)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1d636c678cb)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1f23a4738a9)) (.fork (leaf 0x16a2a4528a3) (leaf 0x11de34270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x176ee65ca)) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1d61bc3686b) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x17a2844e895) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1c2344678cd)) (.fork (leaf 0x110a1f) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1de2fc5782f) (leaf 0x139e6c280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 42 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(bitC h 57 1 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 57, 89] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(start h 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(pinD h 51 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 46 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(prev h 56 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(conC h 7 (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x14267d284)) (leaf 0x10e1b1)) (.fork (leaf 0xc21742d855) (leaf 0x1ea3cc5a875))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1e635469893)) (.fork (leaf 0x19a2b44680d) (leaf 0xdcdb224a)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x15787e)) (leaf 0x1aa334648c5)) (.fork (leaf 0xe21b43284d) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1e639c718c3)) (.fork (leaf 0x13e26c4b81f) (leaf 0x10e615266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x160eba296)) (leaf 0x17a2ec5989b)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1ae27c4b817) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1da374668c5)) (.fork (leaf 0x1ea1d432855) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1ce2dc53827) (leaf 0x12964b276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1468dc)) (leaf 0x17e2e45b8b3)) (.fork (leaf 0x10218428821) (leaf 0x2023f47a8dd))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x12e25449883) (leaf 0xe75c7250)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1b6334658c3)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1c22844e821) (leaf 0x1378be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x150870)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xe21a432829) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1422744d81d) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x20220430841) (leaf 0xced96242))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x2023c4778d1)) (.fork (leaf 0x17e2c45782f) (leaf 0x13766727e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 41 6 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(inc h 50 4 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 91 [92, 89, 95] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x148689288)) (leaf 0x1e62ec59893)) (.fork (leaf 0x10c15d) (leaf 0x1fe3dc798d7))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ba3646a895)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0xe25bd24e)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x19231c62889)) (.fork (leaf 0x1de1bc3582f) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1d239c718c7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x113e2043e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x14d86a)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xce18c23827) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x13e2744d88b) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1be3446788f)) (.fork (leaf 0xfa1ec3985b) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1e23bc738af)) (.fork (leaf 0x1622b45288d) (leaf 0x13165b27a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x157ea8290)) (leaf 0x1722dc5a899)) (.fork (leaf 0xe619c31823) (leaf 0x5b036))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x16a2744c895) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ba334658c5)) (.fork (leaf 0xf21d439855) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2342681d01e03806c0900a) (leaf 0x1538f6)) (leaf 0x18e31461883)) (.fork (leaf 0x1d61bc3582b) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x103145) (leaf 0x2023846e8d9)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1e2344668c9)) (.fork (leaf 0x13623445883) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x13be704de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 43 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(bitC h 45 0 5 (by decide)),(up h 123 [121, 127, 107] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(inc h 47 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(filled h 26 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 29, 77] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x14167b284)) (leaf 0x1e22c456891)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1ea3cc728d5))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1b6354698c3)) (.fork (leaf 0x19a2b44888d) (leaf 0xdbdb024a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x15687c)) (leaf 0x1ca334628c3)) (.fork (leaf 0xda1ac3282d) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1be2fc5089f) (leaf 0x10d613266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x15e6b5568)) (leaf 0x1101b9)) (.fork (leaf 0x1ca19422825) (leaf 0x12620c09803))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1b235c64859)) (.fork (leaf 0x16e27c4b893) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ba3446684d)) (.fork (leaf 0xfa1d432855) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13b846)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x14ce92522)) (leaf 0x1ea2d452895)) (.fork (leaf 0x1021842e851) (leaf 0x2023e4748d9))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x16228448889) (leaf 0xe65c5250)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1b633c668cb)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1822844e891) (leaf 0x117e2826c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x14f8ee)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xd219c32849) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x19e31c4784f)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x121892))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1de39c5786f)) (.fork (leaf 0x1de2c4578a7) (leaf 0x13f8ce)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 41 4 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(prev h 49 6 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(prev h 44 6 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(pinD h 54 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x146685286)) (leaf 0x1762dc59833)) (.fork (leaf 0xba1542681d) (leaf 0x1f23dc738d7))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x3a43c86d0d41a630849052)) (.fork (leaf 0x15e27c4780f) (leaf 0xe0dba24c)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x63e)) (leaf 0x1ce33c638c3)) (.fork (leaf 0xde1ac3382f) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ea39462865)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x111e1c436))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1656c3298)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1ce1a433827) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1b22844c889) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1a233c6588f)) (.fork (leaf 0x1021e43b839) (leaf 0x11f80e))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1d22c454889) (leaf 0x12f65727a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1488e0)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xe61ac33863) (leaf 0x7))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x16a2744a893) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1d636c658c3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x11fe38270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1528f4)) (leaf 0x2023045f8b1)) (.fork (leaf 0x1d61b43582b) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0xca15426845) (leaf 0x10d1df)) (.fork (leaf 0x17a2844e81d) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1c2344678c9)) (.fork (leaf 0x15226444809) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x1e638c698b3)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x13ae6e4da)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 42 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(low h 105 [106, 109, 97, 121, 73, 41] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(finish h)⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 51 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(pinD h 47 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(forced h 2 0 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x143856)) (leaf 0x1762d4598a3)) (.fork (leaf 0xfa1742d855) (leaf 0x1fa3d46a8b5))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1b635c69893)) (.fork (leaf 0x15e27c4888f) (leaf 0x12681c)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x18ff1862e)) (leaf 0x1aa33462845)) (.fork (leaf 0xda1942682d) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ca38c52865)) (.fork (leaf 0x17e27c4b88f) (leaf 0x10fe18268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x161ebc576)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xee1bc34867) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1b23544c859)) (.fork (leaf 0x13225c4a889) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xf21dc33837) (leaf 0x11e80c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1da3ac668ad)) (.fork (leaf 0x15229c52889) (leaf 0x13c8c8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x150e9a28c)) (leaf 0x17e2dc53897)) (.fork (leaf 0xce19431843) (leaf 0x2023fc778bf))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1be3646b897)) (.fork (leaf 0x13625c49883) (leaf 0x129822)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1d63346588b)) (.fork (leaf 0x1e61ec39853) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1d239c72869)) (.fork (leaf 0x16629c51883) (leaf 0x11be3026e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x173ee02a0)) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1d21e434865) (leaf 0xea1942a845))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1be36c6789f)) (.fork (leaf 0x13a26c4a81d) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x14624c41803) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x2023c4688b1)) (.fork (leaf 0x17e2bc5388f) (leaf 0x13866927e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(pinD h 42 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 13 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(prev h 63 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(prev h 50 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 45 7 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 55 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x14968b288)) (leaf 0x16a2cc4a835)) (.fork (leaf 0xbe16c2781f) (leaf 0x1fe3dc738d7))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1b235462855)) (.fork (leaf 0x11318f) (leaf 0xe35bf37c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1a232462889)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1822844f89d) (leaf 0x114e22442))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1696cb29a)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1ce1bc33847) (leaf 0xda19416825))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1762744d88b) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1a233c4784f)) (.fork (leaf 0xfe1ec3585b) (leaf 0x120810))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x13365f4bc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x15a6ad292)) (leaf 0x1722dc54839)) (.fork (leaf 0xea19431845) (leaf 0x79072))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1aa2744a815) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ba3346588d)) (.fork (leaf 0xfa1d439835) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1d638c6586b)) (.fork (leaf 0x10f1a5) (leaf 0x13a844))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1548f8)) (leaf 0x1a631c61883)) (.fork (leaf 0x1d61ac3182b) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1e639c728e3)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1e234466891)) (.fork (leaf 0x13a2444688b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1e22c4578ad) (leaf 0x13de74282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(inc h 43 6 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 52 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 48 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(filled h 56 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1428d4)) (leaf 0x1822c456891)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1fa3d4798d5))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1ae35469893)) (.fork (leaf 0x15a2744888d) (leaf 0x12589a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1857032aa)) (leaf 0x19a324628c3)) (.fork (leaf 0xfa1b435865) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x107147) (leaf 0x1e6394718c3)) (.fork (leaf 0x1be2844f897) (leaf 0x10ce12266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x15deb4566)) (leaf 0x1f22e45a899)) (.fork (leaf 0xea1b432845) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1c23646b859)) (.fork (leaf 0x1ae27c4c897) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1a23346284d)) (.fork (leaf 0xf21d432835) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xe214427811) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x126645274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x14c69128a)) (leaf 0x1ea2f45a8a5)) (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x2023e47a8d9))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x16224446889) (leaf 0x1288a0)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1021c428831) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1c22844e899) (leaf 0x11762726c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x16ced229c)) (leaf 0x1822fc5b8af)) (.fork (leaf 0xe21a433865) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x19e32c4784f)) (.fork (leaf 0x1021fc3785f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1de39c678af)) (.fork (leaf 0x17e2c4578a7) (leaf 0x134e624c2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 41 1 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(inc h 60 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(prev h 49 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(inc h 44 5 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩,⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(inc h 53 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x145e84286)) (leaf 0x1762dc59893)) (.fork (leaf 0x1ba1742d81d) (leaf 0x1f23dc798e7))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1e636c69893)) (.fork (leaf 0x19e2bc4788b) (leaf 0xe05b924c)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x2bd)) (leaf 0x1ce35c648c7)) (.fork (leaf 0xfe1bc35867) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1da39452865)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x11161b434))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x164ec2298)) (leaf 0x1822f45d8ad)) (.fork (leaf 0xd219c23827) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x10213d) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1b22644a889) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1021e43b869) (leaf 0xc4581300))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1d22a452889) (leaf 0x13d84a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1546a128e)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xe619431843) (leaf 0x5))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1ae34c63897)) (.fork (leaf 0x16a2644a893) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1d633c6588b)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11a804))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1d239c64869)) (.fork (leaf 0x16a2b4528a3) (leaf 0x11ee36270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1776e75cc)) (leaf 0x1101bf)) (.fork (leaf 0x1d61ec3686b) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1be33c4f85f)) (.fork (leaf 0x17a2844e88d) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1a233c66891)) (.fork (leaf 0x15224444809) (leaf 0x123816))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x13a66d4d8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 42 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(start h 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 51 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 46 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(forced h 1 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(prev h 56 7 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x142e7e284)) (leaf 0x16e2d4598a3)) (.fork (leaf 0xc21742d81d) (leaf 0x1f23d46a8b5))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1b635c698c3)) (.fork (leaf 0x15e2444788b) (leaf 0xdd5b324a)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x18bf102ae)) (leaf 0x1ca354648c5)) (.fork (leaf 0xfa1b43284d) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1e63ac718c3)) (.fork (leaf 0x13e26c4781f) (leaf 0x134838))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1616bb574)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x19222424809))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1b235464859)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1da3746684d)) (.fork (leaf 0xf21dc39867) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x102151) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1101a7) (leaf 0x12a64d276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x14fe9828c)) (leaf 0x17e2e45b8a7)) (.fork (leaf 0xd619c32863) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1be3646b8c7)) (.fork (leaf 0x16625449883) (leaf 0xe7dc8250)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1d636c668cb)) (.fork (leaf 0xf61cc31833) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1d239c728c9)) (.fork (leaf 0x16629451883) (leaf 0x11ae2e26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x172ede2a0)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xf21a432849) (leaf 0x20230440841))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x17a2744d895) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x14622c41803) (leaf 0x122814))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x2023c4748d1)) (.fork (leaf 0x1622bc4782f) (leaf 0x137e6827e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 41 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(inc h 62 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(prev h 50 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(inc h 45 5 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(inc h 55 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x148e8a288)) (leaf 0x1ea2d4598a5)) (.fork (leaf 0xc217c2d81f) (leaf 0x1ee3cc738b7))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x10d18f) (leaf 0xe2dbe37a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b232463889)) (.fork (leaf 0xde19c2782f) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1d239c71867)) (.fork (leaf 0x14227c4e899) (leaf 0x114621440))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x168eca29a)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xee1bc33827) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1b627c4e89b) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1de3446788f)) (.fork (leaf 0xfe1ec3986b) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1622b44682d) (leaf 0x132e5e27c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1498e2)) (leaf 0x1722dc5a839)) (.fork (leaf 0xe61ac31823) (leaf 0x6704e))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1aa2d44c895) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x19a32c6288d)) (.fork (leaf 0xfa1d439865) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1ca2b452825) (leaf 0x122e3e272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x17e6f52a6)) (leaf 0x1c631461883)) (.fork (leaf 0x1d61ec35863) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0xce12423843) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c234466891)) (.fork (leaf 0x19626c45883) (leaf 0x124818))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1822c4578ad) (leaf 0x1418d2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 43 5 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(inc h 52 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(filled h 38 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(inc h 58 7 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x141e7c284)) (leaf 0x1e22c456831)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1ea3cc6a8b5))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1b635469893)) (.fork (leaf 0x15a2744680d) (leaf 0xdc5b124a)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1887092ac)) (leaf 0x1ca354628c3)) (.fork (leaf 0xfa1b43582d) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1d639c718a3)) (.fork (leaf 0x1be2844f81f) (leaf 0x10de14266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x15eeb656a)) (leaf 0x17e2f45d8b3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x18620c21803))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1f23646b859)) (.fork (leaf 0x1ae2dc4b893) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1da3446684d)) (.fork (leaf 0xfa1d42a835) (leaf 0x11d88a))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x128649276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x14d693524)) (leaf 0x1ea2d44a835)) (.fork (leaf 0x1021842c851) (leaf 0x10ea1b))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1a22c448889) (leaf 0xe6dc6250)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x19e3346588b)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xda17426845) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x14227448821) (leaf 0x118e2a26c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x16fed829e)) (leaf 0x17e2ec5b83f)) (.fork (leaf 0x1d21a433865) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1422744d88d) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1be33c4784f)) (.fork (leaf 0x2022043c871) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x114a27)) (.fork (leaf 0x17e2c45788f) (leaf 0x136e6627e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 41 5 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(inc h 61 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(prev h 49 7 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(prev h 44 7 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(conC h 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 54 6 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x144858)) (leaf 0x1e62dc59893)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x1f23dc6b8b7))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1aa34c4a855)) (.fork (leaf 0x19e2bc4780f) (leaf 0x12781e)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ce35c678c7)) (.fork (leaf 0xde1ac2782f) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ca31452865)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x11361f26a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x165ec4298)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xee19c31847) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1a233c6388f)) (.fork (leaf 0x1021e42c839) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1e23bc758af)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13065927a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x156ea6290)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xd619c31823) (leaf 0x4f01e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1aa2d44a893) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ba344668cb)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1de3b47586b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1398c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x17aeee2a4)) (leaf 0x2023045c8b1)) (.fork (leaf 0x1d61ec3786b) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x116a2b)) (.fork (leaf 0x1ba2f44e895) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1c234467891)) (.fork (leaf 0x1922a444809) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x1e634c59873)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x13b66f4dc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(inc h 51 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 47 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(filled h 14 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(inc h 57 7 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x144e82286)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xfa1742d84d) (leaf 0x1ea3545a875))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e635c698c3)) (.fork (leaf 0x19e2bc4888f) (leaf 0xdf5b724c)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x2b5)) (leaf 0x1151c5)) (.fork (leaf 0xe21bc35867) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x17e27c4b81f) (leaf 0x110619430))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1626bd578)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1ce1bc34867) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1722644b889) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfe1dc39837) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1722a453889) (leaf 0x12c651278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1478de)) (leaf 0x16e29c4b837)) (.fork (leaf 0xe61ac32863) (leaf 0x2023f470881))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1b235c63897)) (.fork (leaf 0x1a626c49883) (leaf 0xe95cb252)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b633c658c3)) (.fork (leaf 0x1e61cc31853) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1e23a473869)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x138840))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1518f2)) (leaf 0x17e2dc5783f)) (.fork (leaf 0x1d21a432829) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1be35c6789f)) (.fork (leaf 0x13a26c4681d) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x18628c41803) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x15e29c4782f) (leaf 0x140850)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(inc h 42 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(start h 2 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(prev h 50 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x149e8c288)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0xfe17c2d81f) (leaf 0x1ee39c6b8b7))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ea3646a855)) (.fork (leaf 0x14224447889) (leaf 0xe3dc037e)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1d232462889)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1de39c638a7)) (.fork (leaf 0x14227c4e821) (leaf 0x115623444))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x14e86c)) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1ce1dc33847) (leaf 0xea1941a825))) (.fork (.fork (leaf 0x10613f) (leaf 0x1c23746689d)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x19e32c6384f)) (.fork (leaf 0x102a03) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1fe3bc758af)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x133e604be)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x15b6af292)) (leaf 0x1722dc4c839)) (.fork (leaf 0x1ca19431845) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1b235c6a899)) (.fork (leaf 0x10e195) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1da3346584d)) (.fork (leaf 0xea1cc32835) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xe214427849) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16e2a4538a3) (leaf 0x124e42274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x181efc2a8)) (leaf 0x1a632c61883)) (.fork (leaf 0x1d61ac2582b) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1ce394718a3)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1a233448851)) (.fork (leaf 0x19a2444688b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1822c4578a9) (leaf 0x13e675282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 43 7 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 48 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(inc h 59 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x142854)) (leaf 0x1622b454831)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1fa3d4798e5))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x19a2b44688b) (leaf 0x12581a)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x184f022aa)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe21b43582d) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x104147) (leaf 0x1d6394718a3)) (.fork (leaf 0x17e2844f897) (leaf 0x10c611266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x15deb4294)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xd219422825) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1c23646b899)) (.fork (leaf 0x16e27c4c897) (leaf 0xf25dd256)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1a23346288d)) (.fork (leaf 0xf21d432855) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x125e44274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x14be9028a)) (leaf 0x17a2d452895)) (.fork (leaf 0x1be17c2781f) (leaf 0x2023e47a8e9))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ea3544a855)) (.fork (leaf 0x14224446889) (leaf 0x128820)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d236464889)) (.fork (leaf 0x1021c436869) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0xba14426845) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1822844e899) (leaf 0x116e2626c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x16c6d129c)) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ba3546685d)) (.fork (leaf 0x17627c4d88b) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1de33c6584f)) (.fork (leaf 0x1021fc3b86f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1fe3bc738af)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x134e6227c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 41 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(inc h 60 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(inc h 49 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(inc h 44 4 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(inc h 53 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x145683504)) (leaf 0x1762dc598a3)) (.fork (leaf 0xfa1742d81d) (leaf 0x10f1f5))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1e636c698c3)) (.fork (leaf 0x13e23c4580f) (leaf 0xdfdb836e)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x2bb)) (leaf 0x1ce33c648c7)) (.fork (leaf 0xe21bc2782f) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ea3b472865)) (.fork (leaf 0x1be27c4781f) (leaf 0x11161b268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1646c1298)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1ce1dc34867) (leaf 0xea1541a815))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1722644a889) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfe1dc33837) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0x1da394668ad)) (.fork (leaf 0x1722a452889) (leaf 0x12de54278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x153ea028e)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1c61ac32863) (leaf 0x20238460881))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1be35c69897)) (.fork (leaf 0x13a2644a893) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1b633c6588b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1f23a473869)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x11e635270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1776e72a2)) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xf61b43582b) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1ba2844e895) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1e2344678cd)) (.fork (leaf 0x13224444809) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1de2bc4782f) (leaf 0x13a66d280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(prev h 42 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(bitC h 57 1 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(start h 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(inc h 51 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 46 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(inc h 56 7 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x14267d4f8)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xc21742d84d) (leaf 0x1f23d4728d5))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1e635469853)) (.fork (leaf 0x13e2444788b) (leaf 0xdcdb2362)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1578fe)) (leaf 0x1ca334648c5)) (.fork (leaf 0xe21b43282d) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1e639c718a3)) (.fork (leaf 0x1be27c4d88f) (leaf 0x10e615428))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1616bb296)) (leaf 0x17e2ec5989b)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x15222414809))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1c23646a899)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1da3346284d)) (.fork (leaf 0x1ea1d432835) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x1da3ac728ad)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x129e4c276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x14f69728c)) (leaf 0x1722dc59837)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x2023f47a8bd))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1b235c698c7)) (.fork (leaf 0x13625449883) (leaf 0xe75c738c)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1d6334658c3)) (.fork (leaf 0x1e61dc39853) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1f23a4738e5)) (.fork (leaf 0x14e29451883) (leaf 0x11a62d26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1508f0)) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1d21c434865) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x13a26c4a88d) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x12622c41803) (leaf 0xcf597242))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x2023c4778b1)) (.fork (leaf 0x1de2c45788f) (leaf 0x1376674cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(prev h 41 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(inc h 50 5 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 45 4 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x148689510)) (leaf 0x1ea2e45a8b3)) (.fork (leaf 0xc217c2d84f) (leaf 0x1ee3cc738d7))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ba3646a855)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0xe2dbe24e)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1a232463889)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1d239c718a7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x11462126a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1686c9590)) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1ce19c31847) (leaf 0x1422741081d))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ba36c6689d)) (.fork (leaf 0x17627c4e89b) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1be3446784f)) (.fork (leaf 0xfa1ec3585b) (leaf 0xc758730c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x17a2c45688d) (leaf 0x13e84c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x149862)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xe61ac31843) (leaf 0x5d03a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1aa2744c895) (leaf 0xee5d53a8)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1da334658c5)) (.fork (leaf 0xf21d439835) (leaf 0x11b806))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1de3ac718cb)) (.fork (leaf 0x16a2b452825) (leaf 0x12263d272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10111b) (leaf 0x17def42a6)) (leaf 0x1a631461883)) (.fork (leaf 0xf61ac3182b) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x202384688a1)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1a233464851)) (.fork (leaf 0x13623c45883) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1622bc568a9) (leaf 0x141852)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(prev h 43 4 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(prev h 52 5 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(filled h 28 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 12 0 0 (by decide)),(inc h 58 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x14167b4f4)) (leaf 0x1622b448831)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1ea3cc728b5))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x19a2b44e88d) (leaf 0xdbdb035e)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1568fc)) (leaf 0x19a31461845)) (.fork (leaf 0xfa1b43584d) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1d639c718c3)) (.fork (leaf 0x17e2844f81f) (leaf 0x10d613424))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x15eeb6294)) (leaf 0x1161b9)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1f23646b899)) (.fork (leaf 0x1ae27c4b893) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1da3446688d)) (.fork (leaf 0xfa1d432835) (leaf 0x11d80a))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13b8c6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x14d69328a)) (leaf 0x1ea2d452835)) (.fork (leaf 0x1021842e821) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1a228448889) (leaf 0xe65c5388)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1d633c668cb)) (.fork (leaf 0xf61d439833) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1c22844e891) (leaf 0x11862926c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x16f6d729e)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xd219c32829) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1422744d895) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1de37c6784f)) (.fork (leaf 0x2022043e871) (leaf 0xcd593242))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1622bc5382f) (leaf 0x13666527e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 41 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(inc h 49 7 (by decide))⟩,(bitC h 27 1 4 (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 44 7 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 54 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x146685508)) (leaf 0x1e62dc598a3)) (.fork (leaf 0x1ba1742a81d) (leaf 0x1f23dc738b7))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x10f1d3)) (.fork (leaf 0x19e27c4780f) (leaf 0xe0dba372)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ce35c638c3)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ea39452865)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13583a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1656c3584)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1ce1bc33863) (leaf 0xba16c0e81b))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1c23746d89d)) (.fork (leaf 0x1b22e44c889) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1a233c6584f)) (.fork (leaf 0x1021e434839) (leaf 0x11f88e))) (.fork (.fork (leaf 0xba15429815) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1d22e454889) (leaf 0x12fe5827a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1566a5290)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xd619c31843) (leaf 0x87))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1aa2744a893) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d636c6588b)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xb5563234))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x10e1e9)) (.fork (leaf 0x16a2b4548a5) (leaf 0x139842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x17a6ed2a4)) (leaf 0x2023045f8a1)) (.fork (leaf 0x1d61bc35863) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1151df)) (.fork (leaf 0x17a2744a88d) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1e2344678c9)) (.fork (leaf 0x19226444809) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x1e638c59873)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x13b66f280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(prev h 42 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(prev h 51 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 47 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(forced h 2 1 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(inc h 57 6 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(bitC h 46 1 4 (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x144681286)) (leaf 0x1762d459893)) (.fork (leaf 0xba16c2a81d) (leaf 0x1ea3946a8b5))) (.fork (.fork (leaf 0x1661cc1a833) (leaf 0x1b635c69853)) (.fork (leaf 0x19e27c4888f) (leaf 0xdedb624c)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x2b3)) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0xfa1b42682d) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x13e25c4781f) (leaf 0x110619268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1626bd296)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xde1a433827) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1be3746d85b)) (.fork (leaf 0x1422644b889) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfe1dc39867) (leaf 0x11e88c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1622a453889) (leaf 0x12be50278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x14785e)) (leaf 0x17e2dc53837)) (.fork (leaf 0xce19431823) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x16625c49883) (leaf 0x1298a2)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1d63346584b)) (.fork (leaf 0x1e61ec39833) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1c62cc51883) (leaf 0x11c63126e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x151872)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1d21a432849) (leaf 0xde19c27847))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1ba2744d88d) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x18624c41803) (leaf 0xd159b244))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1386694d0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(inc h 42 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩⟩,⟨⟨(up h 25 [26, 57, 89] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(start h 1 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 50 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x14968b514)) (leaf 0x17a2e45a895)) (.fork (leaf 0x1be17c2d84f) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ea3646a895)) (.fork (leaf 0x12223c46889) (leaf 0xe3dc024e)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b232462889)) (.fork (leaf 0x1de1bc2782f) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1de3a473867)) (.fork (leaf 0x1c22844f89d) (leaf 0x11562326a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1696cb594)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xee19c23827) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x1c23746a89d)) (.fork (leaf 0x1b62744d88b) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x19e32c6388f)) (.fork (leaf 0xf61cc3585b) (leaf 0x120890))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x133e6027c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x15aeae292)) (leaf 0x1f22e45b899)) (.fork (leaf 0xca18c22825) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ba3346584d)) (.fork (leaf 0xea1cc32855) (leaf 0xb956b236))) (.fork (.fork (leaf 0xc214427849) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13a8c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1816fb2a8)) (leaf 0x1c631c61883)) (.fork (leaf 0x1d61ec3582b) (leaf 0x1d239434865))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1ce394718c3)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e234466851)) (.fork (leaf 0x15a2444688b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1622bc56831) (leaf 0x13de744e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(prev h 43 6 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(prev h 52 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 48 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(inc h 59 6 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x140e7a284)) (leaf 0x1822c456831)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1fa3d4798b5))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ae35469853)) (.fork (leaf 0x19a2744888d) (leaf 0xdb5af24a)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x185703604)) (leaf 0x1aa334628c3)) (.fork (leaf 0xda1ac3284d) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x10c147) (leaf 0x1e6394718a3)) (.fork (leaf 0x17e2844f88f) (leaf 0x10ce12422))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x15e6b5294)) (leaf 0x3703e0600b91682a04c038)) (.fork (leaf 0xda19422825) (leaf 0x11620c05803))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1da374688cd)) (.fork (leaf 0xf21d42a835) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x16e2bc538a3) (leaf 0x126e46274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x14ce9228a)) (leaf 0x1ea2f45a835)) (.fork (leaf 0x10615f) (leaf 0x2023e47a8b9))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1a224446889) (leaf 0xe5dc4250)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x19e334658c3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1422744c821) (leaf 0x11762744c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x14f86e)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xf21a433865) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1fa3746689d)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1be33c6384f)) (.fork (leaf 0x1021fc2f83f) (leaf 0x121812))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1de39c6786f)) (.fork (leaf 0x1622bc5388f) (leaf 0x13f84e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 41 3 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(prev h 60 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 49 6 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 44 6 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨(bitC h 46 0 2 (by decide)),(up h 124 [122, 128, 92] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(pinD h 54 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x145e84506)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xfa1742a84d) (leaf 0x1f23dc798d7))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1e634c61853)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xe05b9370)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x2bf)) (leaf 0x1ae33c638c3)) (.fork (leaf 0xde1ac3384f) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ea394628a5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x111e1c268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x164ec2582)) (leaf 0x1822f45d89d)) (.fork (leaf 0x1ce1a433847) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1722844c889) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1de344678cb)) (.fork (leaf 0x1021e43b859) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1da3345686d)) (.fork (leaf 0x1722c454889) (leaf 0x13d8ca)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x148860)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xe619431823) (leaf 0x85))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ee35c69897)) (.fork (leaf 0x1aa2644a893) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1d633c6584b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xb4561234))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1d239c54869)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x11f637270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x152874)) (leaf 0x1141bf)) (.fork (leaf 0x1d61b43584b) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3bc3f8700df1b43384f05e)) (.fork (leaf 0x1ba2844e88d) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1a233c66851)) (.fork (leaf 0x19224444809) (leaf 0x123896))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x13ae6e280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(prev h 42 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 105 [97, 121, 41] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(start h 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 51 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(pinD h 47 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(forced h 1 1 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(pinD h 57 0 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 111 [112, 109, 103, 127, 79, 47] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x142e7e4fa)) (leaf 0x16e2d459893)) (.fork (leaf 0xba16c2a84d) (leaf 0x1fa3d4728d5))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x19e2444788b) (leaf 0xdd5b3364)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x18c7112ae)) (leaf 0x1ca354668c5)) (.fork (leaf 0xfa1b43282d) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1be27c4d81f) (leaf 0x1348b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x161ebc296)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1f23646a899)) (.fork (leaf 0x10d197) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1da3344684d)) (.fork (leaf 0xf21dc39837) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1131a7) (leaf 0x13c848)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x15069928c)) (leaf 0x1722dc53897)) (.fork (leaf 0xe619c32863) (leaf 0x2023fc7b8bf))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1a625449883) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1b63346588b)) (.fork (leaf 0x1e61ec39863) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1d239c728a9)) (.fork (leaf 0x1c629451883) (leaf 0x11b62f26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1736df2a0)) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xf21a432829) (leaf 0xda19426845))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ba2744d895) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x18622c41803) (leaf 0x122894))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x2023c4748b1)) (.fork (leaf 0x1de2c45782f) (leaf 0x137e684ce)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(prev h 41 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 62 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(inc h 50 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(inc h 45 6 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 55 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x148e8a512)) (leaf 0x16a2cc52835)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1ee3cc6b8b7))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1b235462895)) (.fork (leaf 0x11018f) (leaf 0xe35bf24e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1d232463889)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x14227c4e891) (leaf 0x114e2226a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x168eca592)) (leaf 0x17a2d45689d)) (.fork (leaf 0x1ce1dc37867) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1762744d893) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1de3446784f)) (.fork (leaf 0xfe1ec3985b) (leaf 0xc8589310))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1de3ac738af)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x13365f27c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x159eac292)) (leaf 0x1822e45b839)) (.fork (leaf 0xd219431845) (leaf 0x6a054))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x19a32c6284d)) (.fork (leaf 0xfa1d439855) (leaf 0xb8569236))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1de3ac6586b)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x12363f272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x154878)) (leaf 0x19631c61883)) (.fork (leaf 0x1d61ac3184b) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1d639c728e3)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c234466851)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x124898))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1622bc56891) (leaf 0x13d673282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(prev h 43 5 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(prev h 52 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 48 4 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(filled h 41 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x141e7c4f6)) (leaf 0x3603c0600b115c2a048030)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ea3cc6a875))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1e6354698c3)) (.fork (leaf 0x19a2744680d) (leaf 0xdc5b1360)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x188f0a2ac)) (leaf 0x1ca31461845)) (.fork (leaf 0xda1ac2682d) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1d639c71863)) (.fork (leaf 0x13e26c4b88f) (leaf 0x10de14426))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x14b866)) (leaf 0x17e2f45d89b)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12222408809))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1b235c4c859)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1a23344684d)) (.fork (leaf 0xea1942a835) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1ce2bc53827) (leaf 0x128e4a276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x14685c)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1021842c821) (leaf 0x110a1f))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x340580a012223846010) (leaf 0xe6dc638a)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x19e3346584b)) (.fork (leaf 0x1e61d439853) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1822844e821) (leaf 0x13783e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1706d929e)) (leaf 0x17e2ec5789f)) (.fork (leaf 0xe21a432849) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1ba2844e89b) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1de33c4784f)) (.fork (leaf 0x20220438861) (leaf 0xce595242))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x2023c4778e9)) (.fork (leaf 0x1de2fc588af) (leaf 0x136e664ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 41 5 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(inc h 61 7 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 45 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(conC h 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 54 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1448d8)) (leaf 0x1e62ec598a3)) (.fork (leaf 0x10215d) (leaf 0x1fe3dc798e7))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x12789e)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1ce35c63847)) (.fork (leaf 0x1de1bc3584f) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x113e2026a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x165ec4586)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1ce1dc33863) (leaf 0xbe16c0f81b))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x13e2744d893) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1de37c688cf)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xba15422815) (leaf 0x1e23bc738cf)) (.fork (leaf 0x17a2c4568a5) (leaf 0x130e5a27a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1576a7290)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xe619c31843) (leaf 0x5702e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1aa25449815) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1a23346588d)) (.fork (leaf 0xf21d439865) (leaf 0xb6565234))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x12163b272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x153876)) (leaf 0x202304588a1)) (.fork (leaf 0x1d61bc3584b) (leaf 0x20238440861))) (.fork (.fork (leaf 0x102145) (leaf 0x2023846f8d9)) (.fork (leaf 0x17a2744a81d) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1c2344668c9)) (.fork (leaf 0x11e23445883) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x13be70280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(bitC h 45 0 0 (by decide)),(up h 123 [121, 127, 115] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(prev h 51 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(inc h 47 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(filled h 22 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x144e82502)) (leaf 0x1e62d4598a3)) (.fork (leaf 0xba16c2681d) (leaf 0x3e83f07c0f51c83505a074))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e635c69893)) (.fork (leaf 0x15e27c4788b) (leaf 0xdf5b736c)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x2b7)) (leaf 0x1ae324638c3)) (.fork (leaf 0xe21bc3584f) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ea3a472865)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x110e1a268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x14c868)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xee1a433847) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1be36c6985b)) (.fork (leaf 0x1b22644b889) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xee1cc33837) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1d22a453889) (leaf 0x12ce52278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x152e9e28e)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xd619431843) (leaf 0x2023e470881))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1ee3646b897)) (.fork (leaf 0x1a62cc49883) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1d633c658c3)) (.fork (leaf 0x1e61cc29833) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1f23a4738c9)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1388c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x176ee62a2)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xde1b43582b) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1be35c6785f)) (.fork (leaf 0x1ba2744d81d) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1a233c668c9)) (.fork (leaf 0x10ea1b) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x1ee3d479873)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1408d0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 5 (by decide)),(prev h 42 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(start h 3 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(pinD h 51 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 46 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 56 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(conC h 6 (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x149e8c516)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0x1be17c2d81f) (leaf 0x1ee39c6b877))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1b23544a855)) (.fork (leaf 0x16224447889) (leaf 0xe45c124e)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1b234464889)) (.fork (leaf 0x10616f) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1de39c63867)) (.fork (leaf 0x1822844f891) (leaf 0x13683c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x14e8ec)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1ce1dc33827) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1762744d81b) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1be33c6584f)) (.fork (leaf 0x104a07) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1de3ac678af)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x13466127c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x14a8e4)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xea1b434865) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1b235c6a859)) (.fork (leaf 0x13e2644b893) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x19a32c4684d)) (.fork (leaf 0x1ea1d439865) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x15587a)) (leaf 0x1c632c61883)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1e63ac728e3)) (.fork (leaf 0x14227c4d897) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x15a2744688b) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1822c4568a9) (leaf 0x13ee76282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(prev h 43 7 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6542948268834b29a40d28a6e869b31c461b885e869307943b2875c868f31c40c48272868b29c469f8a6e86872f145e381eb83d631ba1a0c9d51a7a276219fcb111626076a196c9e513be077a192c39d073229a4191cc3318f10c7e30489e5133d0c762d08c4118e10c6e1d283a703a10c66638859f017a09aa18bc78916261d7218ac14102860772189cc7104e6330c137431193ae31d2187c39b072e0742186c32905490c2e1b8837703b90c2688c9128853f0a7c7bb4303853e3dd217fc29f1ee50bf614f8f7085e30a7c7b7423d847a3a42177c23d1d1d0bb611e8e8c85cb08f474542e3847a3a22121c2431d050b7e1218e8085ab090c73f42d3848639f2168c2431cf509261248e64859f092473142cd84923982165c2491cbd0b261248e5c858f002c72a42c584aa37fa161c2551bf90b0612a8dfa857f09546fc42bd820e3772126c24d1b990aee1268dca849f093c6df4259849e36f2120cdaf04b209046d042b384b23672158cc6712350abe63482fe833731a40cd40c398d2030a060cc69018102c663280b0855330cc153c92d16850a9620b8404810b02140e842a3826e31b2150cf89125e3e2a14fcf6b00023db214ac86d10de21c443981df052327d44fc8c8484d3079c637425f98d2065c0cd4257976e2ed4637806d18e9094658a8b1703b5092e6ea8dd7015f02bc63b42499cb2079472d42439cee39e40cbc78f18de065c3c88c70847f399c65d8e68847b3a141048e8684771afc639411b9c8a390c6598e18821b38b408d8e2e8017002c71f8e2d1c5e08a4005824504aa38fc0868def1bfe38440058255020e38fc0868e411c4a389c70c8e0d1bfa097c6f642299c0632c4702410d9c5e38b46f28ca71bcd002e134810d04aa38041228df304a2378c1268dd3047a08ec11f8243049208a40059127224a358a005c00b1ae108a61148d7e849309246c442438486365a11fc23f1b4d08ee11d8db6847b092c6e2410d84aa0914083824d049e385470b8e031c0a37fc6f78df11bca379c6ef8dcd1b7e095c120823d1b3e36846cd8d8f021a363212bcdaf1b5236ac090825684d3095412281071c5238ac70c825d1c2237fc6f8825f9bba37546508dd684bb38647018cad1c09096612c8d8b03c2363212cc23d1b1d095e3878c6c84ab37d41038df6848b041c1288de0820f095412b8245048208f46d88db31b56367c6d08d9b1b1e041c6c64257849e370212ac24d1b9d0946128824f0496370a128c24d1ba1093e6dc80031b7509366e381e31b91092e11d82451b6908ee11f823b1b4908fe121823f1b29090e12482431b0d0926124824b224a448c6b0424b801635ba124c2291af9091611d82411b4508ee11f823b1b2508fe121823f1b09090e1218245224644846af4245801635b2121c2291af5090611d823d1b2108ee11f823b1b0508fe11f82412242447c6ae4241801635aa11fc2291af108f611d8d81047a08fc88e911b1ab108fe0058d66847b08a46ba423b847608f488f911d1ab508f60058d68847735dc114cc691ae5002e6328d6480130024681800a844b0024680800a8443002467f800a8437002467e800a842b0024677800a800f002466a800a800b001464a8006841300146498006840f0014648800680070014647800680030004646800283cb0004645800283c70004644800283c30004643800283bf31ac6338c8083bb31a46328c7e83b7319c6358c7c83a331946348c7a8377002c62e80088363311c00541af9886002a0d6c93f000d06ae49e8006835324ec00341a79272001a0d2c935000d068e4998006834324c4003419d91fa000a0ccc8f5000506164798002830723a400541718f4e001a0b6c7a5000d05a63d1800682cf1e8400341658f3e001a0b1c79d000d05863cd800682bf1e64003415d8eae000a0adc753000505263548006827f1a9c00341318d4a001a096c6a3000d04963508006823f1a6c003411d8cae000a08bc6510005045632680068227192c00341118c92001a087c647000d04362f88002820f17bc0014103800e17b400240ff800e17ac00240fd800e17a400240fb800e179c00240f9800e179400240f78006177400040f58006176c00040f38006176400040f18006175c00040e18006175400040dd8b4e002206dc45100110366227800881af112c00440d588920022069c31b0009034618b8004819f0c5400240cd86260012065c3110009031e186800481730c2c00240ad85aa0002053c2d300010296166800081430b24004409f858e002204dc2c50011025e1618008812b06c40024093835e0012048c1ad0009023e0d38004811b0694002408b83460012043c1a1000902160b4800081070594000408182c6000203fc15f000101f606e800480f7036c002407981b2001203bc0d7000901d606a800480d3034c002405d81a2001202bc0cf00090156066800480a7032c002405181220002027c08b00010136043800480930214002403b8102001201cc07f000900de03e8004806b01ec002403380f20012018c03b000100be0198000805b00c4000402b805e0002014c02d0001009e002802b000d00960028029000d008e0028027000d00860028025000d006e0028023000d005e0028021000d005600080170005004e00080150005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x64021802f03c202c40d283f315be0ec405a83450dda1b5c6398896868b2e641d58c770b1e0bac1ea83e5076902d60018b99016a0fe463941a5887231d2058cc6d07fe31b405f812918e602c4639800d06c200e4016802903c206945cc8344834b31bc0f881eb0a62065c29481a481632e644a580b087ff10e463a43fb877233641dd43f995be2e641d58003115e1ee43dd816707ba0d7c49081df0cc60d121eec13107b902d656f86ed087a31cc55980b50f750fde637852d03d50fce5cc894b07de2efc5bf43ef98de07c40f5819719822f040c243e98fea1fe464243e7a13e133485043d9a1ce164487440b58ff21fd455e8ac9158e31dc20283e9073a02d45378a8b190a23445e58c5a876331bc0f881eb0a62065c29482a90762355c50f892d14d10eae4cd8d41133108865458c8482c343dc11090f882bf057c0b087b680330064639435b9732252c1f94019803231b445786b3112d0c1e5cc894b16fd06960f0800d07b1066650f83ee816b1fe43f983e9034a077a058c1e1001a0d841288b7c803f22bc35986f2803300fc0578041006e00ec01c8045005a00bc014802b03c200640cc8c75003e10e41b583a306ce24bc5dc835b18e60f9c457813711a6227200fc199007e02bc01d8045005e00a400f8199087231d200fc36b0746007c1e88c72803f00fc0578021002e00bc0158011001a0eac05880b50166007c18343e798e622bc46786b311310d6e637835b057231cc457889c86b707c40cb83e717322dfc4a98c7306b62e0a1f5cb0918662d0a1f3cac91566102c6768c79161230cc5a141998082010c00c8b99007e02bc01c8045005a00bc014802b03c2252c1f583f707ce06621fbc3eb007e0114017802b015e31cc1e883ab18ed06664a58b9918de0eb415c8c73115e0f441ae889916fa1adc128815d18f2076c676819908162b244cd43f396122e121f5c01912962e6401c802d005204a41d683e7977e2dfa1d6c94b173207ac5e08b7e86b722bc1ae86f302ba1adc0ed418596120aa200cc037007600bc014802b00320fac01f8045008602bc1ad8019032e00e40168037005600a405f802f03c206141ad8019017e04a456f8029005a00e40cb81f1015e010402285bb087231cc63c8b9907cd06161d68ca518e2061446e83d6875b0eb40f843eb98ea10e41b3852d18de1e346388ca507590f5e63988af1139061663885bb18f231bc15c8c73115e0f443c58d290f0a226c0c28864875b31cc45783d686b7006401f80af006e00ec022802f005200ac1d68c7506b60eb421c8c7486b70d6c1b38ca50a5a31c43c68c6e875b006405f803f015e00dc0228017005e00a4015800d075a00ac01f8045015e00bc1f5812907e631ca1d6cc7917320eb4015802f007e0f840cb80af008200e4022802d0052078409481f1069a31ca1d6c35b194a0eb41e88c72869b2b7c45786f308721ee40ad86b7069a1eea1f0cab307c10eae20183ab080d0fce1e88403080e33a463b43f182b61ee21f5c03f015e00dc022802f005200ac1ad8029005a00e400c819703e202fc05783eb18e50d6e63988af06b50fbe50e81da87d72b7c020804508722e641f3c1e1001a22bc1b087b90f76056c1a6c7c90f8e0f9c0ed41f183e231ba0b4c13f02d2077a157c9e113c6321200cc01918e503161b583a3016724bc157401d95922acc2034019803a0fac63888c7007e02bc05f8017001a03040628019016602c4651834d18f20e642dd8c71118e0d3463c845d069a31e4638856b1882217a1f5c0af115e007401b802b005202fc0f0800d194a0f5c21c8c75064a0fac2dd8c7906c22e642dd8c79068a31d21f5cb9907d602bc0f0800d06c20d121f5cc7908d2167c1df414982920cb40ef81a913310fa66138c3119090f9e4a3892713a10f8e2488cd909250efe63c8213077d0f865648c77073210121eec1a903bd0d7e5388d4d14d50d165df894b04a22e1a192c03f008a01040158029005e00dc45783d7087231d421f81e1001a066c5e28b99064a16ec1ec8c78864b31d449683d1115e0c9437986f10d6e31d45e283b118f224b43dd87f306be0d144a381db02ba2d0c1098c3f07890d1663c8c75125a276c1968149068a29ac1d48c3f042615821ecc36107610f5e15188cf0d6622621abcc7513a635044e8419b80820d7200ecc6f017e00fc0578045002e00bc015800d003a329415c812918e622bc1ac83ad18f20d3200ecc6f015e00e400d8017005a00a4007800d03e207ac294839f0336067c00e80c906ad0f46457835882e31edc4ce817106590f3644e8c72873f14b463a85290a6202fc0f0800d04c6094c1e685bb073e31ca1e6c52d18ea14a44968531007e00dc022802f005200ac0f08c73115e0d641ad843f064a1bcc35b83b1078b31e41af83bf8afa15a21d8c33f055106760ce81da830b1adc19f81db17de251c0c28a2708162b2437889a1027e0cb21d6c0af0b76100c1cc80b1018202cc2de80c4874b31c461a885e874731d41b58cdb06cd0dae1b58c74874310e463a40bf817e1a4c638439f98f20aa419f8361943e1adc330435f88ba118c1548c7886bb22bc1aa4325959231dc192840486b70d6415184070d662b24379435995661af4379435798e21a4c06043558c162e643dc435398ea077c196892113b10d462468495012213240ee434f98de)) (q (ReplayFast.packedGroup 6 0x38940868e3a857b0af470682c702363882161c2c702360b0c7128e3d0016395a240ce931d3908fe7578ead090208fc74f4481849a39c416f82ef059f3a4c74d424d859e12041608e3d049a0b0c71344819ca60b0471b8e2d1c5e39447228cb51c850b061268e231c420974127c2411c11093612082bd1c1d0906160848109060934127847f0481120e1258dda8903113c6f5447f890211fc6368da90c5636aa240cc75090211fc6368dab0c5236a2240cc6f1b5601cc6d4447f9b5201bc6d540079eba001c7af447b9f2e00147cc44799f4a11e47d283371f4d11e663a894f1f4d10fe23c8c6d20b610fc82e4479a0b62b8c82e4477a17a2e6c85f446fa212089488542c5a222002488942c3857a384c162844f048a37ba15ec2c308de092c15e446f889e37b2231c45506a1114e0c581f503dd114663781f900be07aa227cde50076379a226ce431c8a1d343a381de874b31c43c688c70749112e0518098889321c4437832c888f2e0c6a28b7c84e709cc638444580a6015c118443b80fa01dc118443198ea0c2c0ee8061074510be63c8c3316122fba216cb011606076a215c06706c5047e636872b023e10a639b81de884f083c10881d0884b328c11a442184ee05e411b441f84220262038c95f12ca076a037c07100de31ba20ac50908be1232209c4c9099607721ffc47508e607421fdc5030a1a320a1fcc9f313fa077a08fcc6d0e56047c393426b84d609bc04683f384f207721f7d09f16b242821eccb9112a62df21ebc17b07c5079e3f28c6e80e301c43168c74827b1d3c3a88c84826f20244028c84811731bc63a83450a5a0fdc1b181e70172010e04581dc806f31cc44b402b98e622bc09e40298d6a2aa2006c00d18e622bc3598896801f0f6463b400d805600a401b800f027600346368137194a31c402183d687cb31cc464889a87bb22bc44b43d1951e2a240ef43c592a62c545be413d98e61acc4678898801f003c09e43bf8b1e0ed21adccbf03d904f609e88af18e50ad65da835a827b31cc3598896801f00ac0148037001e0efc6378c6d027a0f140158029006e003c636813d056a31cc457889c878b31c446e83d6877f31b409e82b918e622bc44e43b183322fba1d6cb0d1616076a1cfc95313350d9e196899c86c30d9c63a434d9d963b82182cf1504fa3c5a12fc68310c904ee09d8c6c8293227c639413f81620524378412d827e04b4378425b98de07c466081ea82e32d1c69e8b4a82d30abc4ce415f8ece1d720aec789168504ae868821b21a504a63b381da818711742b540bfa13e42845b28b6703bd00664968c33003102d64578c72808b04f4636404391b22374151404198da329409b403f880e33a4201403b817e1a446364039a0024052017d067042a41a2016cbbf170d0076879825e801b003c020803b007200b4017802903c200346398b9918de22bc1ae801d115e2e6463783ad12962dfc5e081ed04b631c4466889c803b31d41b3853b16fe2e0c4a9815d03b61adc44b40118afa1592006c00d18f216ec014802f0076003c6378345001a31e40208043007e00dc022802b00062e6400880c318e631e45cc801d0342049463b80b5129226741968b99115e04c2061c01d18f231b409b80bf057232946398c71115e31dc05a86bd12921bd44ce812513be077c0af80c310d103264348c70818b11742b140c3933a277c0b48170816b0e64201401198e60f44201839918ed00360158029005e00ec01b800f18de0d340068011001a00ac017800f005200ec01b8c6f069a2b741a2401197322b7463a83670a762c245c1400d8056003c0148037069a1a44094800d005600a40168039006e003c05a834c801b003c01d802f0052008400b8011001a030c06280c90a820c12094c1e1005600a4017802d007200ec01b800f069a1a44095836102520fbc63a436198de0ec41a2434d98de31b409b82b918e622bc1e6434598ea14b41b34325942e2884201416182c243f212fc16121f5094e1fd8c76801f003c63988af0d66225a0d2c7890691068645786b30de9067e0d081a31331066e457813082cf27044da899c82631eec0b387b8816304c40584129973231bc01c802d005207ac29d8b09170502d61f78c73115e1acc46b88a08163067c0ef4019833229a2007c04100860114017802b000631b405f8019016a003c058819b177e0e82007c01918da04a405f8039005a00a463781f103d63304007826304a6069463781f103d633040cb8c7907ee14c463a85bb078906965dc819a816331e42dd8c7907c231cc5cc88af0f721eec0b381a515be0eac1ee80b0834b10e463a419f87ba06b44cc40b198f224b422e80b083372e645bf894b074103062c08566816b31b405a843918e902d600c8c6d025202fc060819f008a010c015802f007e31e402085bb07c22e6400181e1033611a46398adf115e0d3437887b90f76059c0a480b1124205a405a8c71118e21a20cdc02b005e16ec1f08b9918e624b456f8041008600fc022800303c222bc1a6832503361bc43dd8c7102ce30f40a48a6a833f2e644a58bbf16fd03066368129017e00e4016802918de07c40f58cc1001e0eb40cb839e816b31e42cf83be816331e45388a6b07520c742b08ccf0ad5003e00d8017001e0034060825f019215040cf401980720104016802b0052011463680bf0252) (ReplayFast.packedGroup 6 0x11fc2aa8ee288ff0b8c23f8ecc85c70b241718eb8859304ac1648ea48b8b110c57345bd95fa07943c487690eb9057e0f28b0702bd15fe5768aea88ef2bb448e446f989e22221cacc4d16d50b462de8394848309042bf4259848238cc12c84771c9504ae12082d108de38d2007c12b001d15d609585748ae715cc2ba45c3a13a42ba2e0d09b215d16fe84e90ac8b6b426c85645afa0fa42322d6d07d211516ae82583028b5340a481f45a7a05640f22d2d001202d168e7ec8fee8b433f6c7f745999fb63fc2176c2ed1f850a7e79d829e8b233cf414f45899e263c9a2c2cf131e51002e0058ed88b07002c76b457f9c660b42120c57f0482382a2bfce071c3d0b1688082c485df43fc16242dfa2024412167d0ff2209039e0738ec08567039c75f400b81ce002c761424d85663a9a073c57f059e0bbc16f80e7049a39ca2bfc2b31d5515e61598ea8858b440c1624161a1ea0582007d0e5001d15d6871800e895b437c256412ba17604aa2b9d0b90255113e85b844e887f42d42274303a0b20c0a17fd05705fd00be82a802f087e4182017c02f20d915c680d856ba00e15a67fb85679fc212667e5847b85423ed2176cf8705d90b967c282e485ab3e0c16a44799efe0b4a150c00708f211ec7be82a11f1911ee23d8f9a88f311e47d4429f9e9a0a7a165cf4b05950afe7a482be85e33d1415d40078aca0bc40038f4309323d4a003c0071ec1159679685639e321586781855f9dda157676f85559d9211fe75a82e385923a82168ce4904b10b2623b847f05c60b447358e47059111fe7498e9488ef38c4237ce071c35092e6cd824a8613366412542c586120b14237910e858b0b1488b4309861211dc237910c88ef0b1488a412b8256433c23b90c4825704ac86c444f889e433423b90c2889f04ac86b4303860610fc8324303805e41c217fc2ff087e418a17fc02f20dd0bf617e843f20bd0bf6017906a85db0bb417e82a11f290bf623d8fa285db11e47d842e585ca0bb41508f9285db11ec7d042e588f23eba16ac2d505ca0a847c842e588f63e7a16ac4791f590b4e16982d505423e3a16ac47b1f390b4e23c8faa853f0a7c16984991eb50b4e0038f6885970c0c16584991eb10b2e0038f66857f0bfc15f84991ead0afe0038f6485770bf415d84991ea90aee0038f6285670acc17680e71cde0b52159ce931d31096612c82e505a60b2c73642599d263a5a125c2bf089e092c15d8259056611fa221cae318da110c56f8c74874325544ad894b0742100a135c26b18e1107e0f180bd083d05ae0f281bf031e05aa112c22518a910ce6058c1108661252212cb930eea1efa15ecc0b0579108613b8179084a1082061cc790af6030a2a9c1e502bd0f5e26583d68013002462d431783ca0c5a0d9c2090996062c0fa817b0365153e63c856919da1592020c0410275069658981a48a97226463940df840e037a2a4c56b18f1151e4338c708a8b218c638454390ca31c22a0c86118e10ed61da8c7680030004481453f800a251229ec9d118e914de11285c08a67226c6394531912e31ca297c2070d590b5e00082d6842b085457a4341868231d2295c9db18e914964ec8c748a43275463a451d83ca05aa1d9c3b318ed0ede1db8c7687730ee463b43bd877a31da1ddc3bb18ed02660f18098807b078401e41ed83da31ba28dc2090365086e10d854683d307a463740898006022228ac1e50eb909b61368c7084df09bc638427184e231c21b2c36518e914461128c5486db0db463a450f86c631d2285cbf318f1140e5fb8c788a03002462d44f997de31e2279c89d18e513c65fa8c7889c72fc463c4135826a31b2099c13318d913862b18c7889bf1cb463644d983c61982255c73118d90b3644f8c7285832264639424f912a31ca114c0090b91039e16680e71c9a046c7218e451c9e1cf47178e331c3a093c701823b1c09039e25582c11c5e38b411482c11c5a12ac073824f1c3e381c15f844f04960aec12c847f0566366464b8d9a8453386470e8229049d039e70180e71c09135e81683d1205d134e44b8c72806f31cc457803686630cc419c81d089a303bc07681d0899331bc0df818f04d108066378189040207a20d0c60b0341130e76287fb1d8d12f623081d0827304e463644b78092077225acbb7095f2e0c6a18b7a88ff11fc6d642c1858238da007c00f21d912b600790ea89570b0471c424b84963762227c44f1bd112968638bb921910de67ee83791fbd112e0f1839b0895128678a88751e2d127e187841b0815126e00281dc89333d441228f4e89133c8c7928f151e2e3c246698f00890f3f744f38fde890b217c6384483919e2252240c52f178e31d2219c2e918ed10c6037862b18d90e265c9844683df07bc6374369848a231c4648c6f18da14d40368268858f064c0c88c71118e31ba161cc071802321215ecc1118ee0ba424642b998ea0c8421c843084bb0ba42c7848c84ab1044219840c849314b40dc84fe848b31cc12282b911a631ba122c8d718d9090e1e48c76847f0da463a423d83c217da08cc94b1722268a086cc710f0a21bc43141079fba0e247ef400b847e120411e8243049a39d412482c3057a002c083824504aa39547218e571c0609740868e051c8a1b2c6eb410d9bba37c40868e051c0639147218de51bce046437f8c6c821b37fc6f68dfd1c26))) (q (q (ReplayFast.packedGroup 6 0xf3c81747059c8a390c0a7866f18d91be603486f88e072324636470198e622cc29843879fba0e1c7ef43839fbe3f741c186ff890e31d237ecfdd19ce3f7a1c3c9e7070e31d22e4c5c905f91be603c82308ddf105c63b46ed98e6093c68e84f28dd3150c69285448dc72edc5868b828dc31a342fd42a7976a0a9a19bc337129e31d236dc0d103b919b6305866c8473163c055823888a7114c63743f384ee0fca1b4cc790b3e084c2a742c7858e0da2231c58f05ce118a244cf2509123bfc78446d984b218b40ef46a5867e1a9235fc4db03ba2d9435f46d78d26421a36ac52d04d11206240852718662d32368c3dd18e51b063608c728d9f232424246cb80da0d12364cb4d1a4e2d1a358cc6f0d621b1e63a8c6f00c614b41b0804d07ed1b0e030804086d70d841b58481125e2d0a360c8a90a610e961d28c6e8d7f000c0ef40019256000235dc05f0cf11a6e639869b09e509b66388271194a09b235acc6f03da32640f746b180da022a357cb99170d1ab65e282a88d57031c0ee46a9855a09a2353caf90d4b30cc5fd46a386b631c2350c0a907710156151805502651a7e2dd830c886331d42438fe6885330d427c41878e6a10a20a3c145028e320a0b7c16f030e1472062cc790af60312039c073086231d234ec50704b9191603c8069045918862be86448bdb1b0c31085ec8d37091446382708d3316041da469784760b3232bcabd158e3212321cc730d7a134a252c4a50c85182635982cc8b57129430443098cae16aa17ec3090cae0bf2017c657005d15e631b857885e3131c17842d5898e0b52172c4c705c90bb626382ec856718dc159424d8c6e0932164c24b0c6e0b22073c63701cd0a8631b84c704960a82003c24b0c6e131c00345558c6e092c2aa455d8c6e092c2ae42bb849618dc26382bb1ff1126612586370931157e12586370abe3cba171c63704960b8a095c637049604aa08dc6370496046a2b9c4a50ae5003e252800e8aeb12942ba444f894a113a21fc4a5087d16be18485ae8b5b0c242d642ff8cae0bfa181c657209a0c0a34ac30920f11a4e184907a8d231adc35c81da8a232b1c28842eb85d631da345c6b70d7209420c9c1930a391a260ee841305ce123a241c48318e51a161828f228cff31b407d8619023d19f603381d08cf714a40c882688cf307a466381f08cef3c541478f168ceb31dc055858f076519ce63c8c3709f119be722873d1c8519b645b87b888ff092c31b82e3069a11fc2618eb28cd70dcc1ba8c828ccf2b4c554466586160bdc1b64661832a07ba32fc3791fa219767d98fba8cb73f9c7f483791f6615a232ac161095a007432a465397222e122c1c44315a600fa005c6370b06196c75886590ca6002a32dc2b30015196631d8e9e861341cc58790748497092c3078308898f131c63b4657a0a22b248274655a20e0b12329c24d01cd17f62fe8c70808f019c023803c8ca31ce439d8c848c9f31b439a868309bd016e006805b007913fe29484fe8c9b2e645c3464b8c162e640984225972a08920d6c2e10359069e4ce81a7133506b617c82d6834706b40d18a6c8c9315bc2b6460d865a18340ef464786fe0772322c59f0ad9002661880088c8742642e186090c8342a485583e7211e424a12fcec504163b1a12ccf1510f23c5a120cc71065a112412f411b8482046c12c463f9f763f4231ecec510063b1a31dcec503fa3b1a31cc68b03b518de73481811ccd18ce43e81de8c633bac779462d9e2a21f478b462b82fe124a0b1c54302c61212004cbbb0011189e5cc8b7c8c470cd419781d08a4331d42908d3b0621131e7bc82eb1ef5131626384c48c3f1d7c28a461790da185a2f9cc7110de17ca30ec51503b5185e4398c848c2b409481c4613887231b217dc2fb05ad184620d84048c1b244c4cf424384860772304c573087e058425682cf003a0bba262c4c51905180e2048ce1080917fe5cc899c82330cb40ef8913023117f643886870a8517ee33484d8822b18244ce81150f7517e65cc8b7e8bef31b439a868509bd17d62c084e082271424124410f8c162e8c4cd40eb8226043c37a40c9819231c2074c0e901d60742137c26d197e09ba2f9c7850a8d17c610c82170ba508f6300823c8bdf22cc29945ed8c0608f22f5c45b08b207420b9c173032214722f4c173036a1472295c1df065a248c29545e795f62bf40ed45e591522282064c68310e2032469485428bc72d545ab81de8bc30914299435b98de0d6c0f544bd97262e1a22fc45f097914660bf851905d20974678848a8bbf0b7416b45dd98f215f410b84e08bb70b8416b45d9831e14722ebc1f503f207722eac0ab07690a6e14d83e48ba70cec19e81d08ba32c1458381da8b9f2c1449380008b9b31cc45484f28b97420484842fda0ee414c17e45c9a062410a2e3d009204515c6804901c8ad73f8c7fc4007800e3f322b4cfb71f9911e67db8fd285e30bc423c45679e363cba2aac5551e0915967778f048ac73bbc785447f88fe3b82164c2c91d7915867518ebc89330b2475b447b9d463ada169c2d30ae240ca169c2d30ad6407a169c2d30ad2402a169c2bb0ace3fea15dc2a109323f92150c00708f63f3a003c2a105760b4c0038f8085430a847dc42bb8ac20aec2b28f468ac3157c2b18f308abf15742b08f1c8abb15542af8f068aab15542ae8ef08aab) (ReplayFast.packedGroup 6 0x195215fcf33057d027604e80988cab425c854843f0ca905660ac8c8280232c3c58480108ca72bdc329480189b613740ee47f38c0e26723decaf7176a194a3b6c7f30eda1ef225ecaff09791ffe3c587168fe32c2434947ed8ec21dfc28a45d9843a17622b5c78516ce2d12003c007054215ac3e8c3791f65108e21185368f9b15a42b547a598f20e643d2450191a214023d4c0bb03b912b661a84ac8d5f05dc28e469392961aba32dc60b173204c2327c92d0e75192635986bd0fd918de5c8894b170d18667e48c751f7a3f4432d44ab95c2140207ec0ff01fa061c2558d0d0c9d17d678a828b1e2d038e0c380e30c32172e68b84aa8adf30f4153454998f20e642fa44c7840e077a0c6c18d0a350d8e1b181de80b3165c324400d801a0162256c7f103b5129663c856f0b2a152217ed08f2126172a00ec4ad00390b4e3e884a484971f343d48edd0d260bf4263824b0c6e0b4c821447f9dba1ea423f456b8f9a15aa2d2c7cd0b4900e63e6803885931ea416440078f523b7400345558f523b742aa455d8f523b742ae44998f5212622afc7a91dba157a171c7a905c5046e3d4811a869b3b741a6400b9dba002c7748efc82c31f440b0401d8fa200723fec7cd1ff91fe676e8ee68fef3b7477247f58f9a3ffa016cb9115fe252c016436398ea248c1b18d0d06211fc61d6878b16851fbe0cb82a680b3016401e43598de60d6411d84028fdb31b421c84028fd71014657840c8f071e0c5ab87a08e7730f439d47e980961e523f3c17f0afa12323f2c4d108050aee35e88a085433b743e687a9054215ac3e982ba8cab1f442ba86548fc70c1477f47e197262df23eccb0909691f5e5c88aff16f90256069809503b91b6e03d80490db51f560bf87868fa73f1c37e8fc88fa343bc61f90f08f9b3fcc63b839d1fe9122678784888d971b2c63a46f798f22c2428146138dee341c37d428f84761acc309803e85170a3c14581dc8bb305d42ec468598e23c0478686848f9731e42bd839909c1031663c85bb073203123cbd0350f2d1f2612282c08f8f1b5c84b4237884208da3e0c56705e108de1f981dd015208da3dbc2e909151ed62be82348f67102c67284088f6310e4072840a8ddf288450b86ef081505ae0bb816a8f5f2acc564840c8f5b1ea46368e2d0cde0b8a3d5c3f304e504ae09587a99c0608ec70247a78a763f523d2c57b08ba031466885488c57142431547a392a625640ed412b8256046c3378e2e8f432d2469f8b4a8f3f06fc0e0831a8f3b077417383508f3731cc45584d28f330afc78f8f328f2f00bc8414077876a01dc1de42bf8d260afa178c69305e10b2e34982ca8b231a4c2c8429f8d260a7a150c6930541001e349800685771a4c15d45c38b1e05fc2458cf1091916ae0e881750bd6104c1f144a5a11e1ca484b84a50b86420c2d5907f07de42a23cac0ef00ca00f22bbc5770a6d0e960c5818d07491e4e63c8a1709f11e4635988ab11411e3e0be84cb092518c67918489094218c23c3c58f045d1e06762880b1d8d1dee5a18d4f1689172e85290a707de41fc2e54753a13e42845b387528c8f3f747ef81070c8d1de63e08d090f7d1dde00281de8eeb08d411888bd015e1bca048c09109291dce2f18925169909ee13d827519051dbe05d871284db31c413b818d04d90db663a836d193608fa3b5cfdd07f23f7a3b4cc750a6a01b4287475d8f1614523adcc79144213e23acc5930af6140a3abcc71185621cc2a246939e8222f479f40e78d26039c3aa8eba81cf039c76947559d8a3b1c7598ccb1d611d4e84f86bf214114ae2958bb518e91d4635c823c8e9f174430e4097845e025c118474b8d6631b2236c20f08da064a3a4c0ab052e1d161178ccd0459033606683b485eb0bd416b41bd92aa2bdc5db8b91170d011e0de80468e8731bc0dc82688e2331d403684390a1d07ee0fd81f719051c262218ad30819037e0ee83f301521c24386871101bd1d0621c8623007d1cbe190872e8e7f232435988a08e7b28841864221977e2e1a039ca83044101be039806f18d91cee3c68bb716851ce612b82688e632ff4642472f882e1032396c909021d1c6609287188e5708d465182368b5f3c541458f168b1331dc1dd8ca3077916162c485851e2a3c5c7868f0119a63bfa092c6f5024a1bca181c23b0a610b5618185ae857f0afc16a42b385663b4a349c0e71da916be34985ae8e531a4c84442e585ca3f0229dc2e51f7d14ae5db853b18dd0dae1d1836a86c714ac63a417182e231d45a58b47179224bc1b1408b8d8e022a33fcbb7161219320d6c32f072e06b22eacc770b1e1752304cc73119e1822071c0f90cfd011e07180468cf706fc33d472788b206b22e7ca1d0b9d05ce0da81728e47164c60f46bf89ba1afa33cc67918dd002656d800885630bac15845618af215820d3cb99034d181630285e28e4330dc278471f80d6143a38dc60713410bfe82382fe8e33069c0ef47178ed21452154cb09176a0aa238ac48f092a1dcc5cd87b88e0f119423381d08b5b10e4207438798da04e464c813a86130c242d6438387060e1c64146298e0e31da039c0730c5231ba389cc6d0272326c022471180a6015c1194695a06a00be34a9045005d1c3e457853084df009400b8c7107e602ec137414f829e1cf4636470d80ee01f4119470980d201e41194707a05a)) (q (ReplayFast.packedGroup 6 0x9445cc822085a30e4c168830080c340dc017404d86da0d84030806703ba0bcc0e84043809a010a1c5c27704f20e2c1c6839103b90dee1bd827a917731bc2eb81dd03161ad20fac1f5031207ba240cc330d9212045a38c6f032e06e42eb86b4912f31bc0dc852d112d22e614982348c3b1e2430e441582fe105245acc6f0a5a01b426444cb9aaa2df214ac4cb13de0a52318cef30d0a3c3c318407580fa01d41db48b38ff6080c63748b18476100a456cc6d03a213440338054831b104c0ee83f30319228e19b87d6913f134420f47298c162e8c3e145ad883616b238dc9e50e350bc678082f0817b31b405e8728910710f421a81fa8f2b07442e9879490e71154209862a8d03117c44144d98d02136212fcec51d8e130c637825f10e5227601d871d026510a663c8428913731e450b842e8a7b31d44a58bb50a7900a65598a1700511e4e63c8c330f25226610587ba912f07e4031835a844b22d460182248a7b31d44968add0a7922561cc875a82a331b420984c500be0aac0a882a291270ccc1474617802e006c01082b88bef110c21c85f68997185c4f8829482fb05f4265848e90cb094434942c593ee219214ec5050b660a7416244d582fa08b2267c60b0f75051e26784d5028d122e047808709150246048848c911b22343654891867e1d72414cc6d00da20a4151488f86c2223605c850e82d3252c0b448898d7a0f723edc2450fb5052e6388c6d055a084c13780bb0b2e04d40a58c8286e30adc114436f85ee0dc41b7437f87e60e0413d41f38372175c0f942ef81d21012083c81105de0dfc08385f50f81132615684c8910b065c3bd4569925e24b4388416f82de0bdc0ee4131826215a20b5c20f02d5220e0e8842702d52206457887490ff0e140ee487789a20152390cc790e4101ae43081d100d60d3a43ac6910a6121ce10181dc90df1344205486d905204ca435c8af0d66152a13fc27f0cd521a6156834e90c307044304093811e024c35a47db832e1f6c134428d8a2a154c0c0849285130a3414481dc82e7085c0b948678cb2204a432c9fb1909218e0c581f28edf080c0c581e8886f10dc20346af837e085c0c886ae828331b40a0876e8eff1dfc30f43a798da07040df81d109a20e9a3f2c4390fc921860df81d090bf252c5c88af7170d13c62788d5709c521762988d1f09e5216e45586bd0a6120f64ac88228efb2d346948b488ec714ec41e474f8efa1d8c3a7481b8d66206a42bc68f0a85214e63c8c350ded21467f585a489431f04250838e8aab0e3c2aa84a10f81213e32382070ed51fd663a8fc906f2207a2c5c30f0fe90aee46382ba88471a443cd42c58b16108a0b0c16105890aee45582ba81f318943a840e381f2038a12cc259089916b607285ac8ca319443b5431d98660c74060484b89a216b22b4c3f913310bbe7e48c751f7a15a47e88fb306f22042167c2cf05dd190e63988ab0c85211e2a48cf70181211619085ac9087046c23d483d9faa20ee7f587f88ffb40642b847f5882e1faa060c39901811fb67d985688fc730f4496877a8e7f409c81c456988f220443fe84871f9215a21b4c4570afa0da21c7ceeb0aba1f043f182f08633087c18c438b84f60e3c1c5426b817609aa18ccc71055a0c6207ec0fd18d91646457873e85db2c343f642df8b220bb214fc29f05d905860b082de859f058416745a58fea169241cc7f520251fe63fa901085670acc3fc40e781ce1fe23fbced10fed1c5624a8714902f205c639482b903231ca324c23b0c91206e40d8c728fe32ed43f8428f8d7a0a3a231c0250042118a3ffc4550372142427f45d9905631ca233c4670bb1116657e87fe835b11640d645ed929a17b233dc67b18dd1b0e57e878b0aa518be0378c6b0c5d025603e8094828731b40a186c2906b0e6420d86028fd3134441a87408d9f31c434786ce863731e4109831b0b9513862be84e085af0bcc16b43a7817a04ca195c32b074d107e051841e8adf1e2c2b7409d81da02dc04e42d3a1ba0b4a2afc1b7036a0742178c55f05e10e9e0db87e886370e9c18d45019872140218dc31b0e0e1762346c68d075920de1cc8824906b02f422542d3a04e0b4a1c5c38b07e50b4e81c82ff05aa0b4c01790351067406481040e398da03ec07142a587320a92418c9a11a862662417cc710f1615122e5c57d08431c1c27040df8842160406f411f98da061c2e5811e8fcf1c1c3f3434d869a158a397c3990e5d00a64aa8ad7005120b62798d1f0a611ff67f487fc90571acc464881a905309142794827918e1bb2412c417081514465ca88bb0a21055672281551c85125624a8cb9091d056645586910a61055e0ab815890470eb425746518412191a309c6510c25124624882f09043113400345d9836a1762394c2ad0265136e26d84948acf1ca484b44918d06159a245c49119ea122a37ecb670d7d10c63fe86fd0861207e7e888108e07207c0728702903f08ec127481d84a212ba165cf370595206e45585329033232437647b582fe1ed240bc8c70dd920562168b8290273b3c3fb48119fce1ff21c5c38b04f5203e10b821903a1203610c86228f7b252c3de480b846232dc11946d9869a3bd2341c34d0ac903f634180fc86ff3f741bf8fde8c3318643fe40058bea001436c4809842631c4403cc73100b231c3764803800a113232ac6d721ba) (q (ReplayFast.packedGroup 6 0xbcc23684d0813722f457f8c77082e1b245db8b590ef6065c34d851d0a36134404d82dd0cd603742c440998dde10e40168c74812b10e4097812718ea0c4c3f7827280f331c463782ad10d2049c1894045808a31bc6398804808b42c4022892f18e624b40398c6d11921bb2039cc75066614b4388404b8eca19b2022cc771a9a285c5108a1d216205b463985870d421bb402580450da222bc440823b0d1601cc63986d10d1608ec0258a1718ee353451090b1082e1a7c281859305d20ed2039c35d0c96182c0c087670726115403982eb091a139c23140739732232463690b100e62b241d5899b027e13ec1d04073973242c43d98253088610e463a894b063e267c1e8856f0659011650e8a211a9a285c0b68a1f18e6161c637804b05b201cc066809521621bb40dc813f18ee252c0228b6f04a218044cd82eb0b8501166398a1f143a1a8437688c90b0e31bc0b690b100e606e4294824508a631b422882d91a9a285c09f894b058e2884025809518ee42c422a8c730eb21e744a586ed119231b412285c302fe0bac170871b09a2011420c8411013231b403c828500ae1d7c21e8138813322bc11e816918da015403281d1016e026410c81390a06053c426860b0de108f622a862b02fe31b4294822d05261d7c2dc843d094608a2022cc772162115463987590f3a081c37688c918da091412987b300f601741e78443087201144578a6b00de14c442c83530c3e1a420b4c3d307aa1ffa0b3cc6d087201b402a4095a162115463986ed18de06e409f8529048a114c4648c6d08a231dc564825312960b1c04a8759076a1e74170820700f601741e784d1115e1ecc38980450a62110c037869114d6149442c861f0659025663986ed048a11443458531117a22ac0bf858f07c6025411640cd98ee0ba42e14073a162285c0b68c730b0e287c50e86ed18de06e409f82d9119231b402588bf119635345108aff00e62b240b38ac915fe42c463986ed18de06e409f82450a5223246368451117e232c19b833b067a18dc1638bab09a2074432b8bfd0a06033405b880f0131033606688ba82cf1fac2dd850317fa1b72039caff2162161c6378c73143e2874376824502da2324636804b117e232c50b8c771a9a28845c8822512960b1c039841706520cac2c585bb0a06164c5fe83b5055e0bac30589a480e731cc376894b15fe18dc5d58225172222fc4658d4d02ce05a408c868700e608f45d580730d0e0d7c56789af190a267443d86e50dd614ba11ec53114d601cc3438acf135e32144ce887b0d9a1b4c297413f98ea0ccc09f41678d7208f4300816685b314248584169943e28743a78198827f21dc63a404b943e287435090b102da161c50b8c771a9a288409f81690a12012a09fcc730dda2324636824521621b44440823b0d16079465180a30152174c231835509f6224c1868405116231d456484430d26252c5cc813e858f079433d81db0d2201bc11e4169815231da025c0a3216231bc29481b918e61bb412288c918da114445d804b04a22bfc0f085aa809742c46378529037231cc3768245119231b422888bb117e232c65188730096079433d82c703b61a440378c7512ca08f2025cb912162174c0dc804b1592105c112846b082e2b2485885d30a5216ec27a83d50a060b645fe81d10f2a01943078169111911ae27f846908d6140c3ca87e517fa183c36f404ba162174c0dc87eb0b7613d428182d918062ff40e8879510de012c3078c750dba05a236fc16918e91b7631b8bab0cad118e11d90b109ca2e6c449830d080a22c463a8ac908861a4c4a5813e86ab22bc231876706a9118e63790b108c611543c781dd00be096c5cc860b04b91a8650b8c771a9a28840558c730e0642c463b841b0f661a84298885d18da10e436e8c748b5716ac22a833b05b11b7663b841b0d161b7c36e8c7707260ed417582e917320eaa3afc455098a0f8a29bc5b30a6d1a864578c72819b31dc858846315fe0e4c06683b88b0f31cc41342f5815208c208cc32d12961fcc08c42d985b20bd21e5cc770b0e0f2c35047518ece065c39481fd0d6904fe63a835d115e182c08a875f02ce0d4c09f856f8d0e29aa256c18107c509760fc8898835f25643a8416d943a05b463980e1110105b65848a1718ee35340cc856f0f1631d428a8b4704ba2c246a681990f162d1c8588a1d143e12b428a816d030215bc5d98ba916da234c39d8c7711b616ec27a84e509f61bdc2c98b1d035e124c5b28c7318ea0ccc637882b0dda31b412288bf00da10e432b88d691b731cc63a889307b9097620b90b10666288412e87eb105631b212ec181216216ec27a84e50dee2c7412e48d985c2123a46bcc6f068a022c10381df07f21fca469d0b112b22ddc256481b903631ca13dc21304f608d2466cc7311562172437c43910dd00ce0f7803304d1132e2658b7e918b1f6c386ccc503d1020611d86bd081501f605480770772029403e870d09a2020411647b188361ec243bcc6f048a23241638c6d087201b404582f310ed230e0cb82688df71bec63c47ab95fe1f82390c7ab18e11bee3908d530ce5142e605850a8aab24bc4de850e8727164c2c0850287231bec37a80af15920ed21c6c2450dd905765868bb702b90db65428a8d19090c06484800084b3155412c87c085e731d429382f90a1d092e12590048443) (ReplayFast.packedGroup 6 0xeee1eb80d2876f1ae435b85d0876310d420887b2868327941a043af98e21e2c3ae883f0a8d0eae2c9854d0a050e4e33281dc87172c245da8b7a86d72c245da8b7a86d330cc27c435f83c21512017c02f0ffa40da1aac45701a7077420980d286a72ed463a4149918e0522128c2510c4d0d3e1cc85ac867331bc294866080b7016c0e8432598f20664217431f837213fa17ac58f05e905f63c78cd702f90c4e2708c7885670c143168c70816f038405b424d85663b14073824d1d3e3324763407d80fa31da110c94b04410c36070861c80d701ac637430184261882052c0a518d90bce070889085b321843ca4107820e31d2163c88118e50af62e58c788573108c63942af90d231ba0fac1f518dd0a4e19988a2850b2bec1804225958e0892139c86b18e509b642d8c7284d711c435740c1818231e2121c84718f108f65e18500846723243c84231900a31ca115cc790a06353427142278dd231c2111c3370aa90786122889c82d711840b5419b90ba31ca023c339008d06366038510830b0da463c407f80fe40b2078c0f101ee31e461983b082e3008400b825e8047009c011825e82d331cc455885c82bb164c15e8c7719e21eda056cbb50c6d02165da885e806302b40188084827f198c26c413584da185c638826b057102ee2958b8280d313c463c404598ee0ba41df403d943a288450b8d4d143e01146388069007a02ec09a823b0da104d66398b9918ee182c1ae88af0f7604d43fd802b18da107c0c08c732162083c36886ed1102174c35c868b048a1f143e78767072621943268c75074210e427a84e509f60a3424680cf05c2109c052800d00ce06344008170826b220409a8b17072504d60158c6d083e060463990b10dda22043e287cf01c2079458b876710ca19342e98c75074210e427a84e509f61ecc146848d019e0ebc170823103a200341f940bb8b9a00f40348a1f01761e8c33f40bb97322c5c3b283490f8a1efc4548c72807b00f46368069013731cc46786ec807b00f411d86d0809b163c1708414807b01a45db90b1142e026c63a843906660c942dd84fb09da139427a8c7714421ecc564804d008a01a46398a1d143e31c46a680bb12b21e8c5b88b7903ca140c3768245119e23044688135044a2ff420f80b7007a28746a68a1f144231d421c8333064a16ec28180b718ee31c420f81e500ce1c9c0e8403d85e60d840e8803d0c1e0b145948998826b164c3d181e521622de463a84390666107c315817f091a0b8417381d1014a003403388010826155424040bb98e6287405d81e5110102ee5108c77008a31c404d8c75216210e4199832509ea107c2768b09170e02ec497850f0bb619f205dca2118ee0114638841f2162026c63a8c7300d20ccc37688cf048a10e419284fb09ca13d46a68b6f17220e4c315817f091a0b840e880a503c200340cc841302b902de3c4861d163a2d2a053c4cd0959026e034809b143e252c0708220814b10e4456409b80d2287450f81db0c4a06bc639408b86661ec2034cb09216231bc09f81b9016e14b4199804518e23534510816918da0ab403684c9087207d43a1819701360dac039808b02ce02ec2688135014a029c03486db07760f7c089416f88ba044a0b6c0a3076d05a663988af10b9053e5cc860b033504fe5cc8a1d18e6182c457804518e231bc04c90b1016e0ccc6a6813f09f6220458b83f110ba0c0c636816700da10e443482a7011504fe63988af216202dc1998a210c9214c209ccb99009504be037834e8243106420881fa81a70b9c24a40cd93160cb44c38124816f1fc463a409ba162065c0ca818516ea0a9a04cc24509e5025613b81b280ff40bc314824280f303fc07d8bb70ee501360268c6d18e61acc01b404d942e42c41948a2118ee105c3f58c7309ea16ec6a680cd15fe037450b90b10652288463b84170fd631cc27d84ed09ca13d40228c711a9a2bfc174858f0b120ed403b804d117a089c11582230132125c63780790126034c15686ef0102077404d854b0d8e0254153404d942e31dc20b858f14422bfc50e90b106521fac63984fb09da13d42dd804518e2353402686ed0a0609145918b2b010e01fc3768c73115e22040af860b016d03766058502819b31dc858869d030205fc1ae40b78f8a1f0a043c8af0c161ee203fcc77082e31bc228832b03ea109c16e85df0b1201dc355404d943e287450b90b10652288463b84170fd601146a680b7216231cc27685b30b720ca463b8c7107da03b403f838b010e09dc13c8c7506c2013403781e5035e076a03fcaff019a0fb485884fb09da13d463880a9194608d403f80dd15fe42c40cb82a7005a026a06ec0dd055a00b463740dd8152328c11a807f04e604840168268819b08cc1c940b78dde10e463a808795fe2ed431b407f81da42c41948c7500fe021c11d8c73048a22bc2a5408784e6021c09082f30c2e143c0b784d0810f31d411d8c7304e6048413483610a1e2edc185892f07d605e445784250f8a152a03fcc7500fe021c185804c813731c463782ad10d20484189409598e20ab40cb87db024209ca03ccc7118de0ab48588439012a01e463a87ef04d1026645e8aff142e42c41948a2118ee105c3f5804518e2353404c8d4d012a1bbc1814099813242c427d84ed09ea16cc2dc83ed005a42c41948c750a1e0d84497830b0136))))) (q (q (q (ReplayFast.packedGroup 6 0x204c3fb8755108503de178851c816f03dc05b42c985e20b222a6cfed0ff114ee7f688388a233fb42d244ff9fd620e2172c2e51fad137629d84fe857f3c8415f424d849a3be2073c0e71ded13260738ef88017039c005447f88fe158a25bc47f0ac9128623f8ef4825704ac2b0448f825615e208dc11b0ac10e4e1c98c7485af0b5c63c430d81ee0c321d2c3a518e5118e46088a5114102ce58980b2883f2edc25b440792aa16aa1fbc51118dd0f6e1fb8c6e862b0c5463c427784ee31c21a3cbb7068d037606e8c7882ef083c0bb40ad95ee02b2180c4570601085610a8c78826303b4098418f841e063a006c0ef001903e64a680f8875f252433343a58d721b021b6ca1f0dc10d7e45987ba869f2e644aa8b7c85e3046c2bc42d195fe0e22162cc711e020c14264429581e61d941794253833219ca10acb090851070e63988c91035056e01a81dc82a31574178413d824a053c0d381de82630e6c20f40d998da10e405e40b38f121ab2046cc71105e20fc3ae400180021fc463a4001869e1adc35c86b30d7a3474619823b094204c425085bb0d7a16c42db854d0aae15643598c6d08721adc35c833f1a3a30cc11d800103b613cc122808d18ee16b425a84af031a31bc2958bb51766095c414886d02ce070c0f080b318de1c5c23181970e1902ce22984b701660cfc28a84af18da10e412b81e1048a12d4637816717522ecc0c68c7703ca0cdc1ed862316fa02f40278b9b18e21d5c417835f04a60f8c45f813d0cae321443882950d4a03641b681510dfa085453084ce81670ebc2b4852f0e220d8406b84c100922d1c0ee84dd02f6062446c851318e21d5c05988bf058a0b42046c6b318da10e42508d1d0d720004279823b18661adc2dd855b0aae1534122840718de01b40f081671052076c19f84af0a562ed4046833717322df2046c17f18de15a429783610bae01240f581e903ba065c1d2808d011e14545a387b51642071424941318b7615342ab8c6d08720cfc1ae84b5095e0ad43058b9904a20604637852b04ae1eec19b87a310520e340b38133075e14bc1b0815b0ece00ec564834b0092077410181e90312023c2a2848f025a0bac09844b784ae14ac63781e9198a0d1a229cc6f048a065c4624407867e12d2000c4a10b7608ec35986b71a3a1ae419f85570a9a000425a8c6e8123231c376400198da10e44148001143a0a12000cc6d00da10e41c6805501ee114c0488a1d01ee0bac3d1800081230f142578b9b0a560244203852f096e0d822d6c321106d1286250828f18ed128635b86b9067e0cdc1998626880f0cdc1998626869f1fc463a84070b7608ec1a786c5106a31da1a7c4070b761fc463a833318da0d3c63b44418f12057a203c40718ea2ed4584894b16f508a615b84410451101e5848407066e189a203c6b318da08ec35e8439075e106c63b41c383021d7428a8c71032e0ab40e142f189420bc21d7c40b0ab2101a05ecc6d00da02f203fc5af00fd0d7e638878b075e20fc1af45ab866e252c3d88c74881316c420c8408888b1be422283868b432b2454e8408819f033c246443798de14d40ca858b055a01b4386419d866616e421b411d823a0672092c60b024910c63fa8431102106863d781a08b331e8c2ff4035806a0124020459398de07ec0dc86b48b1b288463c456d8b0216ec234856c8b1731bc036853509c1161e639828f115614c22b7cc79143e1bea285cc330a15155619d889f0ba514de2c68299083214da1fbc06d07ed152e63986bd0e1d09f643c827d18e109a638682688a8f11d423984d086b73f2463a84ff0b461f4429d40b98a562edc5da825706b6143c63783610172175a1bec37d06f514e661b88568a5f1c4405c8360888f2bfc22342f998ea10e417c452598ea01cc199843900da02e41a2451d98de3ac42618354873f2e44484839e850b254c142451b9592180a288c1b90da914062c9858110a511c65db8b8682e711c40b942ef88360bba27fc5990b421f4c7ea447b825611ea278c68f15ba1cca271c5b10b6e320a24acc3f0929138663781950d510d5675d8812862b2be43c940cb8db60c5406583b28043009401380210af60d5226dc33309b32c2425a44cf968e35545a241a78c16069a266cc73119214ca08ac95517320452264cf0d1e45131e5cc84ce800b055400244ad98ea3f1c243881e822b2acc305865b022a1c62240c333090112ae3d187d687af1e041eb44978a5614b45c143418c360d021b4c36918f10be663a82f90ed112560cb82670d9d058e63888c90d1e058a0c7c18f0bd1120619b8652845314e4114446d92aa2e44265446b987223545d984aa88c71c5c2de88c2877f0efc63c43478a561ce213bc277068d11865db878288a701c41c54425806607720f8cb9903e10b6e382863d1006097a16bc33f06d1064e16d82d682ef05dc0c94423911231ca0bdc57b1002108c1f1817b03b9108e17384da882b31b419985bb087228844588c73115e134a202c3dd18e50abe4aa87d6838707a40e18268838331bc0e08065055d0fb663988ab0a610fae0c0817f0f710d8e22b84c5092509063588c7483e3255426540c998ea03242f9824106c507be63781ef193a07c21ebc63d098e097a1e9cb09176e2e0a1dfcaff077d01fe26b800300fd0f4643a8c72879f17f4196400d867a00321dfcc0b0455) (ReplayFast.packedGroup 6 0x31ba0a4c14918e50b6e08d82da86e316dc1b840ab815631da1bec54318dd0dee1be837a869b0c841a6415d98160572186c0f306190c9e1cb83268943129c63c40f581ea31b2048c09118e511fe250847e89e3143429b417788b605da179c0f305e5128609584a08683232435984f0863f14242e9831e819331d456e834118e230f40644137a05a40bc26b8a8d026d0b2616488128af32edc5c14561976a31b4156843900da1582256cfb309590f3e6388c3d0af20f3a2a9c55308a613ca18ccc71032a0c62101c18b04061ad206ec5bb01b9002646580088a770c8441244f18c361cdc2784395865e0cd41ca44258b6e08a62ce82288127024c21240c99192032208ac6bd022914be7d98c751f8e121c3b144ad9f7612b223ccac9082e251c3964459815201121afc48f1d7616f424c852f08b10136026835e84ff09fc185441d8c7a1e0423c440d883a16c420644ff96020f62146c4ff051a14ea2e2ce450e9a390a128c1af04a1016e311805a8b873c5c13e8f14804b009c01282f8820703fc081876a8037005c00d82f88a1731e457c850a8b7b219c09544798eee097a133cfb30fda11e429d426184c2099c0dd45ad86420a3a2d5c06f032e1f740f645a59566146a1c3c94b070d15fe455808d09e515e66388c3d0be515965cf87ba870f0dac63c414d829a0e1a0b2c92d176a2d340b282a68a5f128432c86d888df221433c416f866616ec0b744599e1211ba1cacc6d09a203640e8435f82621a0214acc79067e0a5404c434b8d721adc216424986660922134cbb5104503de63684390c4603b407b41ab957a27844ce40f780a204ca047c6bd01ed0236046894b1732023c35c86b7176a0eb45c3408f915614c2046c08d18f21f7c455806f0aca14c42dd882d0d721adc3178635072a15e404783ad04d1023e12288ab105a158c63a8c6d08720a8c29886bd19da102c56481e102ce16ec35b86b9075a12bc295841f17521584388852f06c2114c2b48c710eae0d7c024834b187a07740868227168e023c43883f908b206aa2b2c8ab0ac6023463c8c750fbe09142b283330afe1acc324879f04ad15fe455853088b322ac29886b70d720eb42dd845907b205620d5cb690356182c418457982722e643d184ca84af31d419982568acb15942bc86b70d720eb4134457998ea0a3c63b4565915614c22b1c23b0a610236006808c8ac331b4295841f111e0d840c4815a811b158463888c918da30dc63a806f0ac608ec35c868b087207840008253011a08aa2b1c8ab0a611586455819b18ea31dc58488ab18da158445580010a61158644d80f1087214c411d8691017a07943a044e390aa14521a9c32906a510f621c85ac864f0c9c2ef40a18142138a1b8c59b087a0dc22abc4cf032e107a2a6c1e10bf5113631e844c85633eec15842db8db20b6c2504543832a14d40dd451f8e0a0be228ec77106b914461998268898722c4298438b83720e2a158c2e50561037663c8af901b90ef663b82e90af60ef225ccafd0aa50ed663b82e90af60ed21afc4b9098206ea1a9c33706420d4c5bd4349928e0d2207bca1706bd03d607b8eb118de38b470c866f093203d225bc399082e21120adc05502b512466388f01060a1242253c5bb0f4902960528c7288ef20ec32f854c88df0c143cc44319dd606c2215c4310fd9100e3c7879c815702ac34c408983f2018c044431398f2100c2ee880d0625079e03781e687a731e4407824281c303cc07085e706190ebe3ae81da86df0bac38a41a9835231da1b3c7f118e90d96092836686bf2acc1d7434f8f9a2a3c328434d8a6a01b421c836e869324242e7433198e21ea439042278a86089c229854485f3191c37f42f198f2287433942b590a20a3428842b190761534146c7d31fa108fe11f8ce106c90a2e63684390285086e28f821a81eb130c36c401581e603d4163401398ea0054009862305f109a619b8626825704ac40987f70eaa11ea0ddc26918dd029600084d2806b165c2ce866a801b00d43f8800d0dda091427d8ce5014a06ec4578c728377066c0dd830284af31b421c81ba814b1fc463a843918da31cc457819a801b30cc01a8c730fe2139427a84fb09da2c242dd8bb70cfe256419283ab03ca0c5c3c48441051a31dc0c0848d05c21bb463a8245119e231c6368c71087204c40e880a50662003440084a70f4106ee6368c7518de059c12041b1869a1e6415f830505e106a620d85d4816b31b4716866f093102660cc8368806b0ad463a8035087231b4215404b8d06196425b40358a3a30cc63b8b0917322e0c5d98b7d066e0f141e98c6f056a31d41c2834f0aae182c01a8c71112a102c5648417009631cc01b842b0dda0b1c45788290d86000463688bf0efe1e2c11582570ad214bc1b081e10092151414581b1025a221c1fc888b08de20c423b857f18460ac40d4872314d606ec2e2404b97322c241e283d318de2e0c15a8c75070a012a01acb0917320f4c6378b7d066e14743058b83056a31d41c280b5013210ac636816704ae14bc1b0803503ba06240f4841f06bd012e5cc8b09119a1bb41638c6d0692012c12b84528abb080c0f445578836102c44a451d84761012215cc730d6600da1c2c52b0a5a2e0a1bfc58f0e91079e03681e686f70dec1c283f286f70dec1bf433198ea0cc421581d085e33bfc341411b8236)) (q (ReplayFast.packedGroup 6 0xc4a0a8cc7518e616ec449801a822b22bc08a414998e62324127412d9dd63a7c0958ef308fe0b8c0964133a0fe15d4184908f081e403430a902102c104b63cc86771dd606c43cc82b30839046e13a88b8801f003c63981078d66101206fc8110856009408183d7071d01fe7d98fc918ea3bac2e4902d205e18a41e48a8f04be194403f824a81af22bc28884c2817b0a6428b809f883215da03acfc9057e18fc083404585f20e0c14188b8803722bc298401198f203b4077880f0579003e22d8c7918da004403a85bb003601d422d8c790b7631cc457823b07be00446768045015e2e64305800f0995006e63a8c7918ee07c421e400f92f61bca002d07f1c32123c77582a1053e039c717811b0c620b2c1ad803918ea3bcc77f8f091f921e9c21f85a7061231c4636847b000a006c0d88619201e003a008c09f02fe074c22d8c7900ea16ec67685b70b6231cc63a8c6d087215f4104806d0c162e64265833700860ab41098011041231e423382131732132c19b860b115e15f411d80ed01de134438381930a9e165c63b821302fe15f410482e10fce0e4428981d903ae055c06f808904f5004620581330ac22b2441e84af0d6e0524008408987020222021c5bb1732132c4a98959066e182c4578ced18ea31b421c806d18e230f41bc85310d6e08ec040869109e616fc4148823075a059c564878b0efe0784295841f0a8a0d844478043025a01240ee81eb07f2072441882eb0915027e22d8c7900ea16ec6398c7518da10e4104806d115e2e6426384cb066e25644a98151055a027c07784050d6e1a4441186e30a560d84447815b0312055204fc45b18f20544109820918da0ab403a85bb18e62e64265895312b20cdc45784c706ba060430581d319da16dc2d88c75087215f4036809f115e0c0a04fc40b008202f40998ac901ae1c1c2a7859704c6091c3ba82350d6e1a4404f88230dc6320c295820d03d1055645981e882a33f247d9845b18f201d47958e19091e3bac0738e2f1d3e046c31882cb0f4e0a8414f835b0b7631cc5cc84cb12a6256419b8ef30c1622bc0e99041216233b463a8c6d08720824036908f20fe31c477f8c3d06f214c47848eb30d6e08ec040869109e616fc4118ac907e207840b3852b0a8a223c096825f02aa1d4c80c801b000a09640a885cb0c32403a0e9c45b18f201d42dd81f08293091c3ba407588b601d46398c6d18f231d40a488af047614c20a4c4b718ed01d663a8075066e0ccc2888d550bf101d66398c7518da116c63c8209029205bc0f88074829331cc63a8c6d0872052463988af047614c20a4cc77115e045401f407582fe31e463b83990c1622bc21c857d041201b432487af06b200fc09280af01da03bc18d82bd0e0e31c440782cd187a052417082fb11b2091424681c903a6075c0f581ef045a14ac0cb80750ad61afc267445b98e631d45848511001a31dc147840480af10e429d4053848a17bc322813b00ae014c1164413847610121bccc73118e1bb2150c0e7001508261048c6f18e612d45858b0d0d2222bc2984209841231e42dd82a0851b0de4639416185fe1a543e390830b8219040b04209801a0a820a8ce2f1dd63ecc7dd8fd104ce0a341c781511022391472182090e8e1daa1c9cc770b1e05f430b82e900ee0e4a00dce2f003631b2208c3ad096905467d98fbb1fa20542207d08f20fe40b48178629151e1d4c802857287d3104420742a184420a8463b8c73112600da0a8c1510fd9054e1b1849302a6104a00dc00500350546408851f02a1006e7758e190f9a006c08182090b5e208217ac3e90aca3212150c2f518ee31bc63c88090a922c3c25a401b9dd61f34012801b05f217d4150443f907611dc012801b0bea1e621bcc015115e131c20286ed0d721f3c40e42a18e0a0a8217ac7d918dd02d670c80b484f3163c28c425990a20ad41bc865c800b3bac70c847b0d06001211ecadb047903ee13c82f4800b096407d800488532be4214442197262e0a152c32905490f9e059832486030e64180422187ce088463b84a118e2201c637422198de31d463980f9002a08820aac1b10f3212640aa85f480ff170c03f40059dd61f04002815087cf31bc63a894b177e2e645bf43c78d6e0eb2126c24d0d090f0622d85350bd6188c38f4369916e131a1aacc79142e2c241b441ff861606240ff81e882c3150c0b0400f8e7e171c17f800e85030d54095427f850209fa1a7c57b0841003e3cb800e859f143434a83e681e70f041e38c8280c33ecc3f6900d2042161417f82d50b6a143416780f3087e42a42b3869500c240bc314834f0ae10f9e2b383e6801f41fc00745bf848a13ca145cc6d01ca0a2a2d4c5d710c607721b7c36f133d05862df8160801f16a4320843f01e6003c0b043558cb20d522e5c57520420c242c285ca8593046c32c82c88b9716d417f865487cf42a41f382ce80332b7431c80188b7b06540f44573a01a15ca1f3c43f01e502fe26b80bf0c2a172a00ec01d059d003e00785c10b7a0f9c84745738aea408418485730b9716d417f85430f8e058485485bf887e00722dec6d70b7d16a636b90988b0b409c81d4575a04a16a22b9d0252075002e00585848a87436c2b94537a1b615d200ed0db0039143686e857281e7437400e40b781e602da1d7c3ad075d129e1298c788133026463c42038406) (q (ReplayFast.packedGroup 6 0x202c05480b9110a07ca027cc73000231bc027800315ee2e44637847112a625642308c3300f206f45db84db09b20e64000822508721ebc04d85310dda105445388d10d4e2ff405b81db027e077c303829116522662027c48318d90046639801118da232435988af0a65004663b800318e610e41cc80ed066e004411d85a10d861cb4348401180b6035c0018af701ea12d403680d3018203b4240852b04c20cbc19a83370732160461e817f069e00440f1809f009e169401d880b045e22f430586c3034e16640e381cf01d61ad40f58065032e09142a040ed81a60e6400180f508da10e401f80ed01de0af207ac05b02de035a06dc5490a8e00fa06bc43901a6000c6398c6f176e231c3c681e718de2edc2408af7096a1cec327892f0a1e13ac2a48c7681a731cc000840481a3065c1fb40b185560f6a032c27d0c6500160dc847308ea13c41cc81310aaa134415683ff000a01940fd834308dd02860508c6e80c7018c63740a18a5a01b41fb82b70b25027e076844a80c707e403181ec813b0ccc12a83fb04910226636866f1c5a386477982c901e9016e001805b18e60d743b385bb003613fc348405b8112016c1218c7680b70224305800318e604541ae876718ee0e642a4809d0d6608ec3488c6d12120e7c02d83e118ea13dc3de409d811231cc63b83990b02028479580b1013a000c639811518ee0e6405080b10f7a31d45648af70a221faa04ec0030f7a3f247d98e9f1c321eb471680171f763f442478eeb01ce04ac31882cb200a0ac4636866f21620a8416f84dd00722af4563811518ee152482088af098e053c1f7908f1746182c23581372032185404e847d20420e448068735013d02c663b8089018902860448c7300060d743b38c77018230fc45784c7029e2e8c30586f50de6049408885e303be04f40588913033e25643d1811d0a7e045c0d1409f9d3e037c4088eb30eda1daa04ec2ff0b4e0b542da82ce80472bfc45785110c9214c2003ce9f1f66001c3e680230c7a213a044c003011231cc3d5835d12a6256400a8128812f1d9c1e840958ece0bca044c08918e61acc202401980320fc425c4089811231b46398367115e16ec199843918ee0e642614089822a31ca02ec505013d016e1d0851b021d015663986b30035012e70c8e2d016a012a029ca1f09f1005e70c8016809314e46384017825a1c147758e191d3e04ac77981b1002e03fc20e40179dd6386474f812b1de604b422681b0801f1acc46480fc8007000c6398bb5080a1a4c35c83c6800b10d41f44003801e082463a853500a6018c0018c7704f2185c636827318e600ac12288c9115e31c40ca81e90416131a001c00f009231e463b839918e6082463a81ad00a614d400d854b0d6608ec636843906e21024001817300aa05fc22b80170b1e028c10c8787012e075c0ea815301120d8a001c209001e31dc0248c7918e60614638801b0d6631b40aa90b10a9641047958fb300a605c400190051d3e053c26b88171d66001202ac55f00b50126639800f18ee31d40d6820900a6018c29a860b115e2e6412e805500ba01242c8802b04e631c412285bc80f723243764049973222bc63a806318da10e4268882900920e8c1998511078a2c5c440405d83ca06440df81b5078a0a3434887c903d10156031853500aa01742c8802b0d4501760318c6d09a20e3402d81eb01b2028202ac19102ee02840f6405380a631cc359803680a731dc2c78c75041231b4036805305d2105c21c805501520ecc03d805d0276104a02ac209001e31dc0298c7518da0c8429a8711069a163c0ee84b302f9014e1c68c7518da10e4639805318f208240368c770b1e003c29a809d0226015406980d1012a0772069cc7518da01b421c80550a6a0d7414688af0302131c06b8b0f0a22223c3b481dd0962157204ac18b012a036a068cc770b1e31d429a802705ee0b9c069823f078203441cd816c822708ec20240db814206ea04ecc7518da10e4009806d0b1e1154199809d0666115408a8873022610040b3409d813a03b426880ef0d02028433d409d80aa027401f40a1812231c204ec4e50805014e639809d18ee003c22b820918ea31b40a88173002610e41cc84d100a60c4c05082450dd902860b98c6d0026134463a84390042115c036858f0a6a059c05083bb0b520d840e2855f01ee028c3ea405382e631b463a801309a210e4036802102fe163c35e805307fa0e8c0508245049d014e0b98c6d09a210e4036853504860f4c40481b700a622ea050cc6d0872008422b806d0b1e059c15180d30776036c0d98513051202820a8cc73013a31dc00784570b1e082463a835d115e2e6430581810f760614638801b0476205c2df80d798da01b429a81670ede1a2204ecc77001e115c636820918ea14d40b08209001e31dc0a88c7308ae31b42c78c7501ae05fc010809d0ab615640ab80a908760ee41ea83df0889055e036853509b2056a04ecc750a6a31b4036802102e6115c2c781570d7a08ec3a0839904320c6404e809102b5055e63a853518da01b4010817302fe115c2c78439002613441808c710122014c0ad40d798ea31b408a8439001a0e6406b815682c30c8420b843907320e4a029c05302cd056e06985d703160e340f441578d16006a0a8cc7702a105561358c7518e6115c009816f08720e6426885bb022a) (ReplayFast.packedGroup 6 0x664588833f00d21a443348c071802118c3798abd05e9002e6398029000a001c001800b0d6e1ae414a400b803a31bc75980291e56001c820800b000e31bc011802518ee31c40e0804c8017423c83f8c75090e3f1c70c848f050213240058fb3053e168c12682cb0f4e214463986b9000a31e435b90050a5e003c18482d7007a0cfc04c8c711e021acc717877f005a12b41af8e451c8617143a39019017d00b663c82d7007a401480c81328053001c0018c73115614c2012c007000631cc002801d18ea101445583cd0c1631e4455868b12962e6434984c7045606ac5d58bbb03060b0a011cc6d000e000c63988ab0335007663b800518f231cc0094019972211c200acc79181608ac1db879a800f005463a800518f200b4003401598ee0054002800d18f100566398893006d004e00688930809002663788af18f21b44348875102bd001e0028c790012001c009801500321fc463a401998de14b40368030802f31bc296806d0061005663c8c71002a1fc463a401598de0ab40dc8c7918662be4199852d00da225c1ed856918ee0fdc0e781cd032e2d0c5da8525077e08da009cc7318da1acc2024007800a31cc04b801318ea31dc0038c71116a31cc0028c79001a1fa41cb8022802700143f88c78800f3acc70c8e9f08f600241f7908f2032123c63782810992002c7d98f2b053e31cc457860b2082001463c8c6d1c5a19bc16d8489059613740098c751f920efc3d38c77200a3bac00b802500723eec0078fd101be403401482ff05aa16d40448c711e020c1402587c1000e15c4017807f0ace421417e90a9089e14dc006801c80272e8c1a485ed0031002663780050a52020c009806b0106004c639800518f20d2400a800918e101ae63a806d086e31c4018cc7915fe0bc4018400998f230dc5d188af0c16089457f894b0d2600241e6850303562eac45f8730802b31bc0dc8529055a138419c806f03fa22bc0d7801502521ca2018caff0061004e0418c6f18e6001400980050fe231e2009cc75002601b421c809b18ee22bc359806b07ca31c204dc09718e20ab41d3858a812f31e457f82f1011d01ae63782ad026222d4035408f915e025c1ae408998e61acc45784cc810731b463986b308090096158883b0862009408183d680f32874142405998ea2ed41e7892d0621001602c800518e622ac052407598ea03345b68b710a410196584816480c722ac35c81af011a0b0202cc059018a31da030c6b30c25016602c8c75176a0c1a02dc3950ac1016602c833318ee16ec002858680b331cc002805b00b231bc25a8b0d1616056202dc1391732132c4a9815880b3001402c805b08ce15fc1ca81af00c208ec35b856110450186455853080b722ac0cd405998e2018400280590272016a030c80718dd016e5cc82c712a6132a02cc00500b231b4002805b0d6e1ae41d6823b00da31c421c8c3d115613cc25781e10a56089c42083af12a6189a02dc005115614c202cc5d918e1013e1188b910a3a006c1d286b7085a0e14024c3d9006101164ac8b7c800b00142dd804518ea1ef4001404580062bdc022402f8b8e00ba022c00500062e442dd857918de016c0228c730d66006a022cc6d00da01144a98385006101160018b9116f900c663988af0aa60b1a014c8330b09003e80c8574800b31dc002830118ee003c002824300062e44223805b000631cc002800f18e200a463688188053090c0148c6f02e60e6400984d107421f5a014c09118e1003e6388c73000a0e640018b9100b615b461f802918ea252c007805b18e600140148221037214a40b98243000631d4047802d073215b42ca859b187e13c46388581172200c419d85d309a2028c22583b1101600ec1c681fb0b26096c0cb81270a8a1ecc13e887d15920462018c05b18e6001401487ff0441003e636800f0d661a3c56e83411192058c30684df0dce0462014c469073215b42ca859b09e2090c2c08527066600a40488c70805331bc0b981b9005200c404787eb013a0484058403198de0ccc21c807300261b2c25d884b01aa0282014cc6f0372224c61f8c7118da1b3c01484951192058c024829b013a018c0fb82870b561cac405811f02f202a424d4005800a000c0568c74802331d45da8af70c6d001663b804f1f6638642478eeb0542039c00882c505be31c41828f0100060fbc847805b0b0203042ce8597203201e431d8f2b059613740028c6d011219bc78487991f760b9415a803100b605bc03c4031a1621ef47e480311d6602d4025849100ea099c2ba846d208205fc05e80fb008a1f3480782d3205a4014030403195ee2e442bc40058022016c6388079009e152400182ad026200c421c80c10b2e167418e85490b020ccc29680db00ca15a40de8004806300c4236805880631204311803101060d1a03cc01118e2013c1cc831d00062bdc6398c6f037a2edc230807909020a3c02c8c6d119e061c07181df0bee068202cc399087204c401f80ef069d013e63b8c730136013c619801118e2000c57b805b055a01b402c87bd005a0344153405980b6013c0088c7104521604619800300ca1364619858104520194157806d045204c41568439073216040bf80bd08ce046c07d87e90c4611940c9825500b2320c291820110fe0d8204dcc6d020d019603682ad08720ccc0dc852d09e20d14292856906f6)))) (q (q (ReplayFast.packedGroup 6 0x7c05783b480530ddc63882ad06160cc41378197187e2d1a012cc71055a31d4109859f069a04d2011c02100062bdc25a8c6e804309b40108c7918e631dc0028b091866225445585630046252c1b5402398ea015c0b48c6c804331dc639800507da1acc35c86b7047631b421e8c75176a208a00ecc710616062413f8270803729ac54783bc80332edc57b8420802f2e444aa8b7c802b16ec00a4013803631ca008c05318f1002e21c872e801331cc00d834b0711001e2d68005800a001c1098c7300220024455800b18ea31e400980f90032134c0cc86b705ad004e6398009001631d4008800718de31e41c38c331156252c176814f00ca0c941c58013025e06ba008cc770022001c002801709b2084c63c4017802e16ec1cc8005000e33440618017001231cc455800109a5005e0058c750fe231e2008c007000a00441098c78802331dc63980110002002445585308023002c63a8387001a001c008833b000a0cf4213401198e60024637857f001631d4639892d001222ac5848bb506ae160c11d894b00ea2e1a003cc77001631d40038bb5060d001e00e85bb000e31c44034007801631d44a580070c1631bc010801718e600242bf801d08ba15ec6388c3d001631d44968399176a0d740a780590a7a14841ab8181065a091463684490886081c33886870a8a065c00884ef09ce0f8c24682e709fa024a008c00918e622ac3d78358800f31bc010801718e600242bf801d001631d45da894b0192148463683cf048a31c42248c6f0afe30f40d780230a1211746388c3d125a22ac10386870a8a20bc0cb801102f6001c58586910a61008e19681650d1a043200bcc73001215fc00e800b18ea24b4639839918e200145da894b0fc60d5c3c2878b0be21c245c880168043002c63a894b000a00240058c73003a0e64011845d094a030c25f859b09460094010857b0c1631bc29488ab18ea2ed41ae814f173203240c0836906de31b41f183cf065a13a41228207040600cc344402198de14a422e8c750a121ffc0dc8bb50042252c1f1833b019205d4636831f09a21ad402885d7039601742c98883029900966398c6f001214743ff801d0be20012011c009003a31cc00088ab0a6100760048c7118e6007435b86b9052900766398009115614c200cc761062d004663781f90d75002e005800918e600443cd86b90d6e1042008c00b001231cc011800518de31cc00480110016006403682130039008e09c8b99080a1a444a984ca803b22ac009806318f20c9458481e5060605a425780f70ac100666398c6d001222ac0cd4013855a1d2c2f0401198e6002c004801918de0044639800b001231c4012801318de0024639800b18e2070c636806d009d006609c8b9902b2254c2654013801231c40e180630036010c35b82688023002463b800500260064008821f043a09b43a0823b0f35004600c801318e6004400488ab18ee001463888c705761a5c21c803f066a0cbc40740198016004426c8c78802731cc008800911561824636401198e631dc0088005080a0a3c19a832f101d00460048c77001631cc637802518e231e42bf842f035e06642c3816903ca0e52005c00b0b7631dc63988930809002e63b8c7318f2004a004c00300160014004821318e21b0c27f82c68017002c0088002802f2b2430588af08f21a441b2400b98ee002463985bb112622bc2984009800600240428c748013002c048800b000631bc0048019087201b400e801718f22be461b8b9100f21bdc2b7804509560ebc5be878b070a2c741118b46803b31cc005809700050066639800b00f631b2004cc6f18f2000c00c802300da00746378c790016000c63986fb0032008c50e853503720022011c00b18e631b446486ec803331cc00180970017002c0018c7915fe08ac619801900a61e8c59580e08017002c63a80850005002e0058c71000a083c1088c730006188c637806d055a31e457f8b9118ee08ac011837d18661bb41c284530ad22c7c5a34023802613fc047400b98da31cc3598404800f155c3be4005801631d40028007070d002e002800718f213640028c73000e002c0128c6f000a31e4003800b031a31cc4558c71005210e403682ad004615fc6198b09035e1bdc25780990ac6300420f8ba9176607940cb85151092018402d4029801631b463988ab033500966378c79115608cc636843900da009463c8c6f046631b40118c37115608ac2df856310da12bc01d852b0376065c1328545090a20fc04681af09c6094a012c68b162e2c541b681db035e02344504023915604e45cc83c50ac61a4401185e5143e1532011c1390bca1e8c04682508017001463c800709b2002c63a8007000a31e40018b91088d002e0028c7918e6002c637800700062bfc5c880450ade129c11588150a560094036838d004606ec0cb8b2b0a2900964158c6c80471d9c1ae401d98de2e4457f84970091002e6388c6f000e001463c800315fe31cc5c88045080a08ec35986b700162054149856080171eac4a9808e800f31cc00386bd0016000c3cd400f885231e2005c005062a001e0058c73000a001c001801d001e009463c8c3318ee31d44968509178a03e422a879b0d6e0cfc04c878900460c32012cc7918ea03e41f34023814e2d3a007c00b003a31d46398005000e000c07c823d18f222ac30581a50132) (ReplayFast.packedGroup 5 0x10ba008c00100210036000800c805b000401640238002008a019c0010eb500c6000858c804b000401240218002008200fc14307e50006000801998ee00645cc80070996101c02a8c6c803331dc1cc8031085d005e63b8397003100062dd845d002e000463b40178a96085c2dd85f1002e31dc20d8399003e0bba011c02301e1005e00b800680630ea42c6400f801e31e2005c00b18f100be1548c78801b003463c402d888231e2014c7f118f1000600087ca804b069463c4023962231e2010caf918f1007e17080aa800331cc00088af0a6100760bf837e802f16ec00b401b8a1205fc067862a801f108c00d8c6d08721b4411d801d066600fc2dd800f003631b400e84390da208ec199803f0b76022c510842e801f001400186ef001d007600d800718da00743d88b090a21007651083990429006e3598148803331dc17081a88007004c001401798e631dc2028007000a08ec35e82a4802731dc00b823b0c86001c0028417003631e46198013003e31b400e850708aa0ba400c85b90b6631cc35b86b9067e026444a8503075601dc1d8815d08660d440c084a9093a13141868c6f00be0aac10281e88033007c636801b0031007e00b86b318e5004e0028007003631e4619801704760ca40098c7518e61adc35c833f09f2026437780b3088631bc2bf801f00262ed463a401f802631d44968356803b006c63c8c33002e08ec3218007000a142c06e873c8037005c11d8643000e00142dd82a4802f005c63940198c86001420b800706521fac1ce842e802f22ac298401398e631dc00380130b76224c1ee401398e6004c0b48c6c802731dc63c88ab1866001458483550eb6158c02b400b95fe18da004c0710979001e0108003000a001c57b8352800f002c0108003000a001c63c8c77082e0e646398009002631d421c8080800f001c010800315ee025463988af0a620f4400082f0801731b463986b3000e232445782c0800f0084003800315ee005a003c00b18f200346398c770032001c20240198042002c63c800305a231d2005c02100062bdc0118c710426007c1c48c75000a0c840368439172631dc05d836106ea0dcc21e80ef07321034212800b02620ab400c85810e0e153c01a801d18ee00842c0800500062bdc011801f001631c41098131071231d421e80ef0e0e153c61f82e9064201b421c8b9318e602ec1b0888f055a1f84111823b115e0b040128399082e048c38587250e3a09dc1c8801b0c0a00a200ec14b03fd002e63882ad0732084c5c982d118ea0c840368439084a002c2068551092e09bc00e8360803f00840018c6d18ee0e64002841715ee31cc3f0860b12f6)) (q (ReplayFast.packedGroup 4 0x182c00580070012009c0a382e703020fac06586750ef22e6c07987fb0435003e0018001007231b421c80e518de22d406c806d008231dc082808b072e0b62005c02500460ae2004c7450005001e001800118da10e4072828b003e13540ee4005803200142c78c76800b000c01c800118da10e41998047000a001c0728c77026200fc22f8015000600040bf829718da10e4072801b003e08e463b4007800600e40008c6d01ca083c24f8c76800b31dc000801d000700a46398c7118ea003c63b400198e6000c010803d002200045c98005176a00243b38086800b001c01b8c6d005a00ec1c684fb000a31dc20b832918ea095c21c83f508b20902000c007007613ec002803718da004c0168c6f18ee105c1948003004200f40008c710a0200cc1c6802f00062ed4005402f98ea01cc12b843904760904380807c800300b46378005006e31b41958007007613ec27a84ed0b7216cc63b841702620ab40c781f508a2074418782dd064e162406381dd07960f0c2c981fb032e13041ed8c75000200ba01dc007006e31b4002832918ee105c01d87eb006200d2021c023058d00b66398003115e00b42698691004500de63986b3006d00f600083228077000444d40398002226a014c0010051003e000800e8017000400540098002002463c40358002) (q (ReplayFast.packedGroup 2 0x31ba000c001006200d2000c0390002000c00c8c7702d6001c0748333001a1842003c0170001001600282450dd9001601c8001000631b4072843900320ccc0048003000231b407280050282001a004c04100ce31dc24f81e50085001e01c8001003231b4072810b033a05140848101001e0a744578c770b1e) (ReplayFast.packedGroup 0 0x2918ea31cc00280010056))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400088000902000000424002000000000000020084000000420000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400088000902000000424002000000000000020084000000420000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400088000902000000424002000000000000020084000000420000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 58, 86, 91, 101, 157, 170, 173, 178, 205, 212, 215, 231, 235, 250] 0x400088000902000000424002000000000000020084000000420000000000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 106 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j6.mp hpred)
