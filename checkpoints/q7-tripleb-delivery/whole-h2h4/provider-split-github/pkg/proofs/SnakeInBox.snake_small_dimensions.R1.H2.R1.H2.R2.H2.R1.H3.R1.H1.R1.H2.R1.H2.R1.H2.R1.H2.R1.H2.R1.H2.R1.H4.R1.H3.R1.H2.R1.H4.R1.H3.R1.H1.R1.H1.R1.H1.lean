import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x165ec4586)) (leaf 0x1d62b4558a3)) (.fork (leaf 0xaa14c22815) (leaf 0x420740c815))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1e635c69853)) (.fork (leaf 0x1021e43b869) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x17e2ec5983b)) (.fork (leaf 0xee1bc34867) (leaf 0xc758730c))) (.fork (.fork (leaf 0x10a13f) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1b22644b889) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1762d4598a3)) (.fork (leaf 0x1ba1742a84d) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1fa3746a89d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1a232463889)) (.fork (leaf 0xfe1bc35867) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1ea3545a875)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x148689510)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x17aeee2a4)) (leaf 0x1de2bc5588f)) (.fork (leaf 0xba16c2984b) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1021fc3783f) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1d61b435863) (leaf 0x124818))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1f63dc79873)) (.fork (leaf 0x17a2744d81d) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x16e2cc53897)) (.fork (leaf 0xe61ac33863) (leaf 0x11b806))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1ea394718a5)) (.fork (leaf 0x16626c49883) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1de37c6784f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x20238460881)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1576a7290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 51 7 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 57 7 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨(up h 45 [46, 41, 37] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x16fed829e)) (leaf 0x1da2f45682d)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1be3646b8c7)) (.fork (leaf 0xf61cc3585b) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xd219c32849) (leaf 0xcf597242))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x17627c4d893) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ea2e45a835)) (.fork (leaf 0x1021842f859) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1be33c4f85f)) (.fork (leaf 0x15e27c4780f) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d636c6584b)) (.fork (leaf 0xee1d439853) (leaf 0x129822))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1822844f821) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1887092ac)) (leaf 0x1822c4578ad)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1be36c6585b)) (.fork (leaf 0x18628c41803) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xfa1b43584d) (leaf 0x12681c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1822e45b8b5)) (.fork (leaf 0xda1a432845) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1da3ac7186b)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xea1942a835) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622a453889) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 54 6 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 90 [92, 122, 26] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(inc h 61 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x14e86c)) (leaf 0x1d62bc5588b)) (.fork (leaf 0x1aa1d42c855) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1b23544a855)) (.fork (leaf 0xfa1ec3983b) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1da3ac728ad)) (.fork (leaf 0x13e2744d88b) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e62dc598a3)) (.fork (leaf 0x1be17c2d84f) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x19e2444788b) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1b633c658c3)) (.fork (leaf 0x1de1bc3384f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1c22844f89d) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x181efc2a8)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0x1b617c2d84b) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1c23646a899)) (.fork (leaf 0x2022043c841) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x202304588a1)) (.fork (leaf 0x1d61ec3582b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1e638c59873)) (.fork (leaf 0x1ba2844e81d) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ee2dc53837)) (.fork (leaf 0xda19431825) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1da39462865)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1c2344678c9)) (.fork (leaf 0x1ea1d439865) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xc214427811) (leaf 0x6704e)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15b6af55c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 59 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1518f2)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0x1b21e42c855) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x102a03) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1d21e434867) (leaf 0x123816))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x2023c4688b1)) (.fork (leaf 0x11219b) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1ee2e45b8b3)) (.fork (leaf 0xe619c32863) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1e6394718c3)) (.fork (leaf 0x16228448889) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1be33c6584f)) (.fork (leaf 0x1e61cc31853) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x2023f47d8dd)) (.fork (leaf 0x10e1a1) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x2b5)) (leaf 0x1822c4568a9)) (.fork (leaf 0xfa1742d84d) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x13623445883) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ae324638c3)) (.fork (leaf 0xfa1b42682d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1be2844f81f) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1722dc54839)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1f63ac7186b)) (.fork (leaf 0x16e27c4b893) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1e6354698c3)) (.fork (leaf 0xee1cc33837) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x15222414809)) (.fork (leaf 0x1d22e454889) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(pinD h 56 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(bitC h 12 1 2 (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 91 [92, 89, 123] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(start h 2 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x168eca29a)) (leaf 0x1762bc558a3)) (.fork (leaf 0x1aa1742c855) (leaf 0xea1541a815))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ba3646a855)) (.fork (leaf 0x1021e42c839) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1762cc4d83b)) (.fork (leaf 0xee1bc33863) (leaf 0x120890))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1b22844c889) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e62d459893)) (.fork (leaf 0xc217c2d81f) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1c237c6b89f)) (.fork (leaf 0x15a2744888d) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b232462889)) (.fork (leaf 0xde1ac2782f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14968b514)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x17e6f52a6)) (leaf 0x1de2bc5382f)) (.fork (leaf 0xbe16c2984b) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1b235c64859)) (.fork (leaf 0x2022043f841) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1d61bc3584b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1ee2dc59837)) (.fork (leaf 0xe619c31823) (leaf 0xb956b236))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1da3a4728c5)) (.fork (leaf 0x16a2644a893) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfa1d439865) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x87)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x159eac292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 52 6 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 58 7 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩,⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 91 [89, 123, 27] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x172ede2a0)) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0x1b21842c855) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x720d412815) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xf61ac2d83b) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xe21a433829) (leaf 0xd159b244))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023c4778ed)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1021842c821) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x202384688a1)) (.fork (leaf 0x16224447889) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x10112b) (leaf 0x1de3446788f)) (.fork (leaf 0x1e61dc39853) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x14227448821) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x18bf102ae)) (leaf 0x1822c4578a9)) (.fork (leaf 0xc21742d84d) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1b634c4d85b)) (.fork (leaf 0x15226444809) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ca354648c5)) (.fork (leaf 0xfa1b43284d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1722dc5a839)) (.fork (leaf 0x1ca1d436865) (leaf 0x11e88c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1ae2644b893) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ae35469853)) (.fork (leaf 0xf21dc39837) (leaf 0x12e82c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x14620c11803)) (.fork (leaf 0x1722a452889) (leaf 0x1616bb574)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 55 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 0 (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 62 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x16ced229c)) (leaf 0x1da2c4568a5)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xea1941a825))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfe1ec3985b) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xcd593242))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1b62744d893) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e62ec59893)) (.fork (leaf 0x1be17c2781f) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1be35c6785f)) (.fork (leaf 0x15e27c4788b) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1d633c6588b)) (.fork (leaf 0x108a0f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x14227c4c821) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1857032aa)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1be3746d85b)) (.fork (leaf 0x14622c41803) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x19631c61883)) (.fork (leaf 0xe21b43584d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ba2744681d) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xca18c22825) (leaf 0x11d80a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1c234467851)) (.fork (leaf 0xf21d42a835) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2102202402803004)) (.fork (leaf 0x16e2bc548a7) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 53 7 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 60 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1776e75cc)) (leaf 0x17e2c45782f)) (.fork (leaf 0x104159) (leaf 0x20230440841))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021fc3b86f) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1d21a432849) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x13a26c4a81d) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1722dc53837)) (.fork (leaf 0xd619431843) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1e63ac71863)) (.fork (leaf 0x12e25449883) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1de33c6388f)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x2023fc78881)) (.fork (leaf 0x1c629c51883) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x2bd)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x1ba1742d81d) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x19623c45883) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0xe21bc3584f) (leaf 0x12789e))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1be27c4d81f) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x17e2f45d83b)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x11f88e))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1b635c69893)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x103153) (leaf 0x13a2340e80d)) (.fork (leaf 0x15e2b45588b) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(prev h 56 7 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨(bitC h 43 0 1 (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 91 [92, 83, 27] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(start h 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 1 (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1686c929a)) (leaf 0x1d62ec568ab)) (.fork (leaf 0x1aa1d42a853) (leaf 0xba1540e815))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1e636c69893)) (.fork (leaf 0x1021e43b839) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xee1a433827) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1b22644a889) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xfa1742681d) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x15a2444688b) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d232463889)) (.fork (leaf 0xde1ac3382f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1f23dc798b7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x148e8a512)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1538f6)) (leaf 0x1de2bc5388f)) (.fork (leaf 0x1b61742d853) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1c23646b859)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1d61bc35863) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1422744a88d) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x16e2cc53837)) (.fork (leaf 0xd619c31823) (leaf 0xb8569236))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1ca38c62865)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xf21d439865) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x85)) (.fork (leaf 0x16a2b4528a3) (leaf 0x149862)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 52 5 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(pinD h 58 1 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x150870)) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0xc21642a849) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ee3646b897)) (.fork (leaf 0xf61cc2d83b) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1822f45689d)) (.fork (leaf 0x1d21a433865) (leaf 0x122894))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1de3ac678af)) (.fork (leaf 0x17627c4d88b) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ea2f45a835)) (.fork (leaf 0x1021842f821) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x2023846e8d1)) (.fork (leaf 0x12223c46889) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1a233c6588f)) (.fork (leaf 0x1e61d439853) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1422744c821) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x15787e)) (leaf 0x1e22c4578ad)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1be36c4d85b)) (.fork (leaf 0x15224444809) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ca324628c3)) (.fork (leaf 0xe21b43284d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1722dc5a899)) (.fork (leaf 0xea1a432845) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f63b47586b)) (.fork (leaf 0x13e2644b893) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ea1d432835) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xb615429843) (leaf 0x11620c05803)) (.fork (leaf 0x1d22a453889) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 55 0 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x16bed029c)) (leaf 0x1d62ec558a3)) (.fork (leaf 0x1aa15422815) (leaf 0xda19416825))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfa1ec3583b) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1822f45d8ad)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x121812))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e62dc59893)) (.fork (leaf 0x1be17c2d81f) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19e27c4888f) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1d636c678cb)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1822844f899) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1558fa)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0x1b616c2984b) (leaf 0x20238440861))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1f23646a899)) (.fork (leaf 0x20220430841) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x18e31461883)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x17a2744a81d) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xea19431845) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ca31452865)) (.fork (leaf 0x16a2744c895) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1a233c64851)) (.fork (leaf 0xf21d432855) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xc214426849) (leaf 0x6b056)) (.fork (leaf 0x15e2a4538a3) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 53 5 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(pinD h 60 1 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x176ee65ca)) (leaf 0x1622bc5382f)) (.fork (leaf 0x2b03603c0590ac15024018) (leaf 0x17a2ec1e83b))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021f43d86d) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1822fc5b89f)) (.fork (leaf 0xf21a432849) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x107145) (leaf 0x1f63d4798e3)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x17e2e45b897)) (.fork (leaf 0xce19431823) (leaf 0xb4561234))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1a22c448889) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x19e32c4784f)) (.fork (leaf 0x1e61cc29833) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16629451883) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x2b9)) (leaf 0x1822c456891)) (.fork (leaf 0x1ba1742d84d) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1c23746d89d)) (.fork (leaf 0x13623c45883) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ae33c638c3)) (.fork (leaf 0x10216d) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x13e26c4781f) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1f22e45b839)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1d638c6586b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0x1b635c698c3)) (.fork (leaf 0xfe1dc33837) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(prev h 56 6 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩,⟨(low h 44 [43, 42, 36, 60, 12, 108] (by decide)),(cycle h [29, 30, 93, 94] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 91 [92, 95, 75] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(start h 4 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1696cb29a)) (leaf 0x1762bc5588b)) (.fork (leaf 0x1aa1642a845) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ea3646a895)) (.fork (leaf 0xfa1ec3986b) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1762ac4d83b)) (.fork (leaf 0xce18c23827) (leaf 0xca58d240))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1762dc59893)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x104139) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x13e2444788b) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1d234464889)) (.fork (leaf 0xfe1bc3382f) (leaf 0x1288a0))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x14227c4e891) (leaf 0x149e8c516)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1548f8)) (leaf 0x17e2bc4782f)) (.fork (leaf 0x1b617c2d853) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1f23646b859)) (.fork (leaf 0x2022043e841) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x2023045e8a1)) (.fork (leaf 0x1d61ec35863) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1e638c698b3)) (.fork (leaf 0x1ba2f45089d) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ee2fc5b837)) (.fork (leaf 0xd219431845) (leaf 0xba56d236))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x16a2744a893) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xea1cc32855) (leaf 0x12c828))) (.fork (.fork (leaf 0xc214427849) (leaf 0x4f01e)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15aeae292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 52 7 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x173ee02a0)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0x1b21642a849) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1f61ec3583b) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x17a2b44e83d)) (.fork (leaf 0xf21a433849) (leaf 0xd259d338))) (.fork (.fork (leaf 0xca15424845) (leaf 0x2023c4768d1)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1722dc598a7)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1d6394718c3)) (.fork (leaf 0x14224446889) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x19e32c6384f)) (.fork (leaf 0x1e61ec39863) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x10ea1b)) (.fork (leaf 0x1c22844e821) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x18ff1862e)) (leaf 0x1622bc54831)) (.fork (leaf 0xba16c2a84d) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1922a444809) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x10f1c5)) (.fork (leaf 0xda1942682d) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1be2844f89b) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1822e45b839)) (.fork (leaf 0x1ca1d432845) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfe1dc39867) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x12222408809)) (.fork (leaf 0x1722c454889) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 55 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 91 [92, 89, 83] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(prev h 63 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x14f8ee)) (leaf 0x17a2b45282d)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x720d419825) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfe1ec3583b) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x17a2ec5689d)) (.fork (leaf 0xe21a433865) (leaf 0xce595242))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1e23bc758af)) (.fork (leaf 0x1b62744d88b) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0x10415f) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1be35c4f85f)) (.fork (leaf 0x19e2bc4788b) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1d636c658c3)) (.fork (leaf 0x1021c437851) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1c22844f891) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x15687c)) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1f63746d85b)) (.fork (leaf 0x14624c41803) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1c631c61883)) (.fork (leaf 0xda1ac3284d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1ca19431825) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1de3b47586b)) (.fork (leaf 0x1aa2744a815) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e234467851)) (.fork (leaf 0xfa1d432835) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x2402803004003004)) (.fork (leaf 0x16e2bc53827) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 90 [92, 82, 122] (by decide))⟩,⟨(bitC h 46 0 1 (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(pinD h 61 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1528f4)) (leaf 0x1622bc4782f)) (.fork (leaf 0xf617c2e85b) (leaf 0xda19426845))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021fc3b83f) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1d61bc3686b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ea3cc71873)) (.fork (leaf 0x13a26c4681d) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x17e2dc59897)) (.fork (leaf 0xe619431843) (leaf 0xb6565234))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1d239471865)) (.fork (leaf 0x13625c49883) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x19e31c4784f)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x2023e460881)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x63e)) (leaf 0x16e2d459893)) (.fork (leaf 0xfa1742a84d) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1fa3746d89d)) (.fork (leaf 0x19626c45883) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1101c7)) (.fork (leaf 0xe21bc3382f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x17a2ec4d83b)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x10413f) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1422644b889) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1e635c698c3)) (.fork (leaf 0x10c177) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xbe13c0f80f)) (.fork (leaf 0x15e2b45582b) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 91 [89, 95, 75] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(finish h)⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x14d86a)) (leaf 0x1762b45588b)) (.fork (leaf 0x1aa15429845) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1e636c698c3)) (.fork (leaf 0x1021e43b859) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xee1a433847) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1422644a889) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1762d459893)) (.fork (leaf 0xfa1742a81d) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ba3544e85d)) (.fork (leaf 0x13a2444688b) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b232463889)) (.fork (leaf 0xde1ac3384f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x153876)) (leaf 0x17e2bc5382f)) (.fork (leaf 0xf61742d853) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1c23646b899)) (.fork (leaf 0x1021fc2f83f) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1d61b43582b) (leaf 0x124898))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1ba2744d81d) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ee2dc598a7)) (.fork (leaf 0xd619c31843) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1a626c49883) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1be33c4784f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x157ea8290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 52 0 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 91 [89, 83, 123] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1706d929e)) (leaf 0x1da2b44682d)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xf61cc3583b) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1822f45a8ad)) (.fork (leaf 0xd219c32829) (leaf 0x122814))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1b627c4d893) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x17a2d44a835)) (.fork (leaf 0x1021842f851) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x2023846e8d9)) (.fork (leaf 0x19e2bc4780f) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1a233c658c7)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1298a2))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1f63cc758db)) (.fork (leaf 0x1c22844f821) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x188f0a2ac)) (leaf 0x1622bc56891)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1f637c6d85b)) (.fork (leaf 0x13224444809) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1aa324628c3)) (.fork (leaf 0xda1ac2682d) (leaf 0x12689c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xda1a432825) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f63b4758cb)) (.fork (leaf 0x111195) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ae354698c3)) (.fork (leaf 0x1ea1d432855) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722a453889) (leaf 0x14b8e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 54 7 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 90 [94, 74, 26] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 61 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x14e8ec)) (leaf 0x1d62bc5582b)) (.fork (leaf 0x1aa1742a815) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ea3746a895)) (.fork (leaf 0xfa1ec3585b) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1822f45d8b5)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x17627c4e89b) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x16e2cc51833)) (.fork (leaf 0xfe17c2d81f) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1be36c6789f)) (.fork (leaf 0x15e27c4888f) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1d633c658c3)) (.fork (leaf 0x1de1bc3382f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x112a23)) (.fork (leaf 0x14227c4e821) (leaf 0x14be9051e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x15587a)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1b235464859)) (.fork (leaf 0x20220438841) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1d61ac2582b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13a2544681d) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1ca1b432863) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ea39452865)) (.fork (leaf 0x1aa25449815) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1e2344678c9)) (.fork (leaf 0xea1cc2a835) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xe214427811) (leaf 0x6a054)) (.fork (leaf 0x1ca2b452825) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 89 [91, 81, 25] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(pinD h 60 0 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x176ee62a2)) (leaf 0x1de2c4578a7)) (.fork (leaf 0x1b21642a819) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x104a07) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x1822fc5b8af)) (.fork (leaf 0xe21a432849) (leaf 0x123896))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1422744d81d) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1722dc59837)) (.fork (leaf 0xce19431843) (leaf 0x11a804))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1e6394718a3)) (.fork (leaf 0x1a228448889) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1de33c6584f)) (.fork (leaf 0x1e61cc31833) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x2023f47a8dd)) (.fork (leaf 0x14e29451883) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x2b7)) (leaf 0x1e22c4568a9)) (.fork (leaf 0xba16c2681d) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1c23746d8d5)) (.fork (leaf 0x19623445883) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ae33c648c7)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1be27c4d88f) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1722dc4c839)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xc4581300))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1d638c658ab)) (.fork (leaf 0x1ae27c4b893) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1e635469893)) (.fork (leaf 0x1ee1dc39867) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x19222424809)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 56 6 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 91 [92, 89, 27] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(start h 3 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x168eca592)) (leaf 0x1d62bc558a3)) (.fork (leaf 0xb215422815) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x1660d419823) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f62ec5983b)) (.fork (leaf 0xee19c31847) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1b22e44c889) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1762dc598a3)) (.fork (leaf 0xc217c2781f) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x102139) (leaf 0x1c237c6789f)) (.fork (leaf 0x15a2744680d) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b234464889)) (.fork (leaf 0xfe1bc3384f) (leaf 0x128820))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x14227c4e899) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x154878)) (leaf 0x1de2fc5788f)) (.fork (leaf 0xf617c2d853) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1f23646b899)) (.fork (leaf 0x2022043e879) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1d61bc3582b) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f63cc59873)) (.fork (leaf 0x1422744681d) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x17e2dc4b837)) (.fork (leaf 0x1c61cc33863) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1aa2644a893) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfa1d439835) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x4e01c)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15a6ad292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 52 6 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 89] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 91 [95, 75, 27] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1736df2a0)) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0xf21642a849) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1f61ec3585b) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1d21c434867) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023c4778d1)) (.fork (leaf 0x1b62ec4d893) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x17e2e45b8b3)) (.fork (leaf 0x10218428821) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1a224447889) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x19e32c6388f)) (.fork (leaf 0x1e61dc39833) (leaf 0xeadce252))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1822844e821) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x18c7112ae)) (leaf 0x1e22c4578a9)) (.fork (leaf 0xc21742d81d) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f636c6585b)) (.fork (leaf 0x19226444809) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xfa1b43282d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x14227c4d897) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1ca1b432825) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1de3ac7186b)) (.fork (leaf 0x16e27c4c897) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1b6354698c3)) (.fork (leaf 0xf21dc33837) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x18620c21803)) (.fork (leaf 0x1d22a452889) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 55 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 91 [92, 89, 95] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 62 7 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x14f86e)) (leaf 0x1da2c45682d)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0xde19c17827))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1762744d88b) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19e27c4788b) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1d633c6584b)) (.fork (leaf 0x1021c437869) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1822844f891) (leaf 0x14ce92522)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x185703604)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ba36c6585b)) (.fork (leaf 0x18622c41803) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1a631c61883)) (.fork (leaf 0xfa1b435865) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1ca19431845) (leaf 0x11d88a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1aa2d44e895) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e234467891)) (.fork (leaf 0xfa1d432855) (leaf 0x12d82a))) (.fork (.fork (leaf 0xc214426811) (leaf 0x610a212422843084)) (.fork (leaf 0x16e2bc538a3) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 90 [92, 94, 122] (by decide))⟩,⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(prev h 60 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x152874)) (leaf 0x1de2c45788f)) (.fork (leaf 0x108159) (leaf 0xba15426845))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021fc3b85f) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1d21a432829) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1ba2744d88d) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x17e2dc598a7)) (.fork (leaf 0xd619431823) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1d2394718a5)) (.fork (leaf 0x16625449883) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1de33c6384f)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x2023fc60881)) (.fork (leaf 0x1662ac51883) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x2bf)) (leaf 0x16e2d4598a3)) (.fork (leaf 0xc21742a81d) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x15626c45883) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x10d1c7)) (.fork (leaf 0xe21bc3384f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x17a2ec5983b)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xc658523e))) (.fork (.fork (leaf 0x10113f) (leaf 0x1f63ac5586b)) (.fork (leaf 0x13225c4a889) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1b635c69853)) (.fork (leaf 0x104177) (leaf 0x12f82e))) (.fork (.fork (leaf 0xb215429815) (leaf 0xda1341680d)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨(bitC h 43 0 3 (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 91 [89, 95, 83] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(start h 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 0 (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1686c9590)) (leaf 0x1d62b45588b)) (.fork (leaf 0x1aa15429815) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1021e434859) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1762cc5583b)) (.fork (leaf 0xd219c23827) (leaf 0x120810))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1722844c889) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1e62d4598a3)) (.fork (leaf 0xc217c2d84f) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x15a2744688b) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1a232462889)) (.fork (leaf 0x1de1bc35867) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x17def42a6)) (leaf 0x15e29c4782f)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f23646b8c9)) (.fork (leaf 0x2022043f879) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1d61ec3786b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1422744a81d) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x16e2cc4b837)) (.fork (leaf 0xe619c31843) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x13a2644a893) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf21d439835) (leaf 0xf15db256))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1498e2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 52 5 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 58 6 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1508f0)) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0xc21642a819) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ae34c63897)) (.fork (leaf 0x1f61ec3985b) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x17a2d45689d)) (.fork (leaf 0xe21a433849) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1de33c5786f)) (.fork (leaf 0x1b627c4d88b) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ea2d452835)) (.fork (leaf 0x1021842c851) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x2023846c8a1)) (.fork (leaf 0x14224447889) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1a233c6384f)) (.fork (leaf 0xee1cc31853) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1822844e891) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1578fe)) (leaf 0x1622bc56831)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1b634c6585b)) (.fork (leaf 0x19224444809) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ca354628c3)) (.fork (leaf 0xe21b42682d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xea1a432825) (leaf 0x11e80c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1da3ac6586b)) (.fork (leaf 0x16e2644b893) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ae35469893)) (.fork (leaf 0xf21dc39867) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x12620c09803)) (.fork (leaf 0x1622a452889) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(pinD h 55 1 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 90 [82, 122, 26] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x16c6d129c)) (leaf 0x1d62ec5588b)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x15a29416825))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1822f45d89d)) (.fork (leaf 0x398370680ce18823026) (leaf 0x121892))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1762744d893) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1e62ec598a3)) (.fork (leaf 0xfe17c2781f) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1be35c6789f)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1b633c6588b)) (.fork (leaf 0x10116f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1c22844f899) (leaf 0x14c691520)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x184f022aa)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0x1b61ec2d853) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1b23544c859)) (.fork (leaf 0x12622c41803) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1c631461883)) (.fork (leaf 0xe21b435865) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ba2744a81d) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1ca1d432863) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1aa2744c895) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1c234467891)) (.fork (leaf 0xf21d432835) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xe214426849) (leaf 0x79072)) (.fork (leaf 0x16e2a4538a3) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 53 6 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(inc h 60 6 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1776e72a2)) (leaf 0x1de2fc588af)) (.fork (leaf 0x2b03603c0600b21582a048) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1822fc5789f)) (.fork (leaf 0xf21a432829) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1f63d479873)) (.fork (leaf 0x17a2744d895) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0xe61ac32863) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1e63ac718a3)) (.fork (leaf 0x340580a012223846010) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1be33c6384f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16629c51883) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x2bb)) (leaf 0x1e22c456891)) (.fork (leaf 0xfa1742d81d) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x15623c45883) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ae33c63847)) (.fork (leaf 0xe21bc35867) (leaf 0x12781e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1f23d4728d5)) (.fork (leaf 0x17e27c4d81f) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1f22e45a899)) (.fork (leaf 0x390360680ca18822024) (leaf 0x11f80e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1d638c5586b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ee1dc33837) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0xba1340e80d)) (.fork (leaf 0x1762bc568ab) (leaf 0x1646c1298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 56 7 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨(low h 44 [43, 42, 48, 36, 60, 108] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(start h 5 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1696cb594)) (leaf 0x1d62ec578ab)) (.fork (leaf 0xea1642a815) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ea3646a855)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xde19c23827) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x13e2744d893) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xbe16c2781f) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x15e2444788b) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xde19c2782f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1822844f89d) (leaf 0x1458da)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1816fb2a8)) (leaf 0x1de2fc5782f)) (.fork (leaf 0xf617c2d84b) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1b235c4c859)) (.fork (leaf 0x2022043c861) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x2023045c8b1)) (.fork (leaf 0x1d61ac3182b) (leaf 0x12581a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1e638c69873)) (.fork (leaf 0x17a2844e81d) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x16e29c4b837)) (.fork (leaf 0xea1b432863) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1ea3b472865)) (.fork (leaf 0x1aa2744a893) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xea1cc32835) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xe214427849) (leaf 0x6604c)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15b6af292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 52 7 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 59 6 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x151872)) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0xf21642a819) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xf21a433829) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xca15426845) (leaf 0x2023c4768b1)) (.fork (leaf 0x3342e84f09c1362484501a) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1722dc59897)) (.fork (leaf 0xd619c32863) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1d6394718a3)) (.fork (leaf 0x16224446889) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1be33c6588f)) (.fork (leaf 0x1e61ec39853) (leaf 0x12a824))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x110a1f)) (.fork (leaf 0x340380600a113826048020) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x2b3)) (leaf 0x1622bc48831)) (.fork (leaf 0xba16c2a81d) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1f636c4d85b)) (.fork (leaf 0x11e23445883) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x19e324638c3)) (.fork (leaf 0x1da1b43284d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1be2844f88f) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1ca19422825) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1b635469893)) (.fork (leaf 0xfe1dc39837) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1322240c809)) (.fork (leaf 0x1d22c454889) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 56 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 93, 13] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 91 [92, 89, 75] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(start h 1 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x16f6d729e)) (leaf 0x17a2b44682d)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xf21a433865) (leaf 0xced96242))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1e23bc678af)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1ea2e45a895)) (.fork (leaf 0x10aa13) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1fe37c6789f)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1d636c6588b)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1fe3ec758db)) (.fork (leaf 0x14227c48821) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1568fc)) (leaf 0x1622bc568a9)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x18624c41803) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1a632c61883)) (.fork (leaf 0xda1ac3282d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xb613425843) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xea1b434865) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1a233c48851)) (.fork (leaf 0xfa1d42a835) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xe214426811) (leaf 0x640a813024043084)) (.fork (leaf 0x15229c52889) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 54 5 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 90 [92, 74, 122] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17a6ed2a4)) (leaf 0x1de2c45782f)) (.fork (leaf 0x1b617c2e85b) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021fc3785f) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x17e2ec5789f)) (.fork (leaf 0xda1ac3182b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x17e2dc59837)) (.fork (leaf 0xe619431823) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1da39471865)) (.fork (leaf 0x16625c49883) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1de37c6788f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12b826))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x2023c460881)) (.fork (leaf 0x15a2a4528a3) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0xba1542681d) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1c23746a89d)) (.fork (leaf 0x1962ac45883) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x19231c62889)) (.fork (leaf 0xe21bc2782f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f62f45d83b)) (.fork (leaf 0xd219c31847) (leaf 0xc758723e))) (.fork (.fork (leaf 0x10813f) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1722644b889) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1e635c69893)) (.fork (leaf 0x1021e43b875) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xba15429845) (leaf 0xde13c1780f)) (.fork (leaf 0x1762b4558a3) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 57 6 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd864968353840a0aba1a8c85118fa214a1a7c75f18e61d7209cc13903010d364138c7d10490d2e5c18b8917c50d2627b8c3f09f10d1e5eb81ff068d0b861708bd2868f173c2df4345940a225438c86c48687280c0be433f97a20cd462083b8866b0ef45e84333911e2f5a18fc1b70c150c6637c8bd4862f0d741ab817a8133026436f8bd2862b13cc27d807d0a4205fa189ca2902ea28ba188cb8d11a50c360cc88870f8a1ef2185cbcb0586022406f430985860814159430783f20ada182cbcb012a0b0c06f430397aa28bc5c884b10b850bde3b18bca85eb17c42db42ef94720bba179c47308ba0bc61f883f302f50b861708a1b05df28f40c042eb95ba2152173c5f10be62362171c9e313ce05f2170cbd3142e05e450d42df87d20f940bd42cf979611fc04580da85970d8c11a42c787de0fb40bd42bd87860f240bf42aba0da41f2116c22d1d7d0a9e1168ebc854b08b475d42a3845a3ae2150c22d1d6d070e0e18dd8853f070c6eb429d8386375214dc1c31ba50a5e0e18dd083cb07946e5429583ca3722149c1e51b8d0a460f28dc4851f07946e141eb83d636b213bc1eb1b55097e0f58da884bb07ac6d3425b83d6369212bc00b1b39082e1058d4a84ab082c6a442518416351a125c20b1a89078e0f18d2a83df07bc68d424983de34620f8c1f11a19076e0f88d0a839b33f40e681db19dd08ee0e68cea84732f244bc4237978a25aa04ecbc30139017e5e3805e80872f0c021423588da1172119c729174e2442118c85f0f9620b2117c79b0f3a2f8a03bc07702f508b675980011d6908ae0458080844b2ad455b817c844707044174221979e0e340298394843f20b4632882a83eb348c692809b8dba026c5e941eb9b4206646d141e59b7e1f746e041dd9b5e305c6d841d59bb61ff46ee41c39b9a06846e741bf9b1a362c6b08c0f1ac5002e0058d871aed002e10f8221041635340fb8d3f03ea34bc0f78d2103d6070c0ea81dd03ca06fc005907b20f232c2005c00b197d06fe0df8ccc83cb079466b41dd83ba33920eac1d519e9070e0e18d0483d707ac68942219a9e357a10fc20b03ee078c6b98d751ac2358c6a78d5b1a9634f46958d23180e34920e6c1cd19b2063c66d41cd839a3372105cd41033e350a0fbc1e303ea34b20f1c1f70416078c0ed81cd19fe340467c8ced19de33a466e810519b5082e0f88d0e83ef07bc68e41f583ea07c40f58d1083eb07bc68f41f19a0e000c68441ef9a2a065468b41eb8386078c68141c383aa070c67941d583ba075467141dd83ca077466a41e583ca07ac83c9077195d07ae0058cbc83cb06fc66541e38386076c67841c383aa070c67041d583ba075466941dd83ba078c83b90751959078e0058cba83bb06fc66441db8386073466f41c383aa070c66841d583aa076c83a90731955076e0058cb883ab06fc66341cd8386333c0e681d520e241bc65341d5801632d20e6c1bf1985070e0e181cd20e641c465441cd801632da0e1ccc5037f2f1c660400b978632ca004c00918c6002a0dcc00918c2002a0dbc00918be002a0d9c00918ba002a0d4c00918aa002a003c0091872002a002c00517e6001a0d0c00517e2001a0cfc00517de001a001c00517da001a000c00117d6000a0ccc00117d2000a0cac00117ce000a0c7c00117ca000a0c0cbc9178a2f7a0bfcbc717862f720becbc517922f6a0bdcbc3178e2f620bcc989000d05de4c2800682eb260c003417392fe001a0b8c95d000505be4ad800282db2564001416b92aa000a0b1c94d0015057e3f8800682b71fb400341498fce001a0a3c7e5000d05163f1800682831f84003413f8fbe001a09ec7b3000504ee385800682731c2400341378e02001a09ac6fd000d04be35f8002823f1af4001411d8d66001a08dc6b1000d04663568006822f1aac00341158d52001a089c6a7000d04463528006821f19fc001410d8cee000a085c675000504263398002820f19c400141058cde000a081c0070cda0012080c0070cd6001207fc0070cd2001207ec0070cce001207dc0070cca001207cc0070cc6001207bc0030cc2000207ac0030cbe0002079c0030cba0002078c0030cb60002077c0030cb20002076c0030cae0002075c0090ca2002a074c0090c9e002a073c6430011036631e800881af18ec00440d58c120022069c607001103463028008819f180400440cd8bfe0022065c4a9001103262538008818b129400440c386a60012060c351000902fe1a78004817b0d2c00240bb8692001205cc347000902de18c8000816b0c5c00040b3862a0002056c3130001029e1888000814b0c1c00440a18302001203fc17d000901f60bd800480f705e4002407982e6001203bc13f000101d609b800080e70314002407181860012037c0c1000901b605f800480d702f4002406981760012033c0b90009019605b800480c702d4002405d8166001202dc07b0001015e039800480ab01c4002405380de0012027c06b000901360348004808f019c002403980ca0012016c063000900ae0168000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x10d60cc84348693148c1a4431b80020c94259831a874b06640cb81650285002600483a48b8306542024345832a0d1217cc54705f10c1e16183068b7f0abc61082b28b772f5c2df8c530b750c4e5eb85c1186216ea0cfc31317a9031e0cf80c68caf16fc5eb45b78b6e2f5a32ac5c117ad194e0038952883310645e94637800225820d9c1b3166506de0db8b96837306e431b40df81be2f2a328c75f1795193e0cf870c8c9b28745e9464b94622f52324ca2b17a9191e5198bd48c8b28645e940ab86322f1c05540a986322f1c054464380020c6a320ca1b17a518fe00186b68c7b06640a14417882e2f4a20ec41d17a510862108bd28c7706843f94639832a0202071c0e31795036e06d8bca81bb03745e540e181c22f2a1c6c38d179d00be0c7802e87170e2c5e74355800a0d520c1c1a10305167e0d9859e8c6b06643de430f800e0c3a1dbc3b717a10e561ca8bce87270e4c5e7438f871e2f3a315c1b917690efe1df8bd0876b0ed45e8461d945e2f5230dca2917a918665ab8bd68c2b2d6c5eb460d80122eda305cb5317ad18265ae8bd68c0f2d645eb460596aa2f5a2dcc5b917ad180e3c18bcc8c03065436245ff8f0e2f322fec77d179917ce3c28bcc8bc71dfc5e6425f8f022f32128c0090c8901060208bce83e3097c1288d951b2e06fc6bb8d7d1ace353c0f8425184a2178c2f982511a9e07c46b48d51049614bc0fa824903b6151411d8ce717f233a22f9c2511ac6359c6a781f08bc735846b38d4f03e1177e7bc847b1ef502765e5809b0139176670688671c1d17465288a5517c516f602a817e8a8b151467d43c1878241022d2c3c1207d09461288d8283eb07d4693452f8a5e34d22d1c35917a114b6101852c8b43406c2c8901c8b3b090c60c82468b37162c2bd8be08b2f055405082448b2b3c9c1e58f288a5b06541f4852c8b2739744748e5e8b1b3de451f8f7a81772f3c1c680bb071d07ce43781f3030200140bf45819d32151c74b457f9cd639746198e5e87230e445e7457d979e0e545fb83908aeb0bc42e1457396e22dd45e9832f09e515be2308c4508b5159e19785e109e5154651d8a3717c50bd617a8bd68a9f0cac29084f68a9b2f2c0718bf701bd152e5ac89e517a50c4637b83108a932004403817c8a8f25245e6449185920aba10dc21b043205ea216c491179a0eee37b877c84af064c15741f7885a28fc5e941eb8d4207961dd8bd083c7205440b817c83bb063c34041c39022202c0be400b83ba151c0e181e503de36f40f5800b1a9e078c6ab8257037e35aa005c257037e07dc6b78d850016367a2a3c1d51bcd07766fc8df70a8e07746f4454783de36e414a829f04ef07546f241ef84ee151c1288d8503de07dc6b845479b3609446c08d7684a307bc6b68d4f03e307346a941ef839a078c6ac41cd84a2151c2a481ef03e215140e6454983ea34a22a3c52f1a6d15165e68cf90d4233da29fcea5000e3a9a29dcedf000a3b8229ccbcf1dda0d9c7774537979a3eb42098fae8a6b4044249901287830f0481e85d120750f061e08bd684ab41740dc905e84174194004906683ef078c6ae820b0a5e07dc69d41e384aa14d40fa81e28a6b14bc69c41f59a4607d45e580971a4914ce5e88ed306823b42143ce5d050e397a1a1cbd707120d0c5a9452f9a620c64699452d811a0202295c6870ebd14a65eb8b5b16ba280c1c4452797ae2dbc43f8b5a8a1f1a24417450d80020d7c192831a8a132aac5888b028a0f1c4434386808a0b1c3c388817c8a032f4c36b8711143205ac0be43e39fe614ac7fa43d987c60f640bf44ff97ae2d4c64c8b5a89cf2bfc6418b0689bb16f45eb44d9927e1df225dcaad155e05f209acbcd0f0204d425cc78d030107f60fd81fd02f512b65e78395044213ec27980c100fa05fa255c5590ac22f82254c7651795129e6048244894b09b40a8824689471484291817e89432f441df8413179912765e98a1b191e287209acbcd0f0204d43be449b942e2f4a24cc26f02fd125e04a80da892b09046018244892715bc5e7434982a60d22247c52302a613da245c52302a613e21a1ca0506850f0681d903d07822dcc5e9448991de23ac5f1448390b2319c42b447b949e29240c044598bc21062018c031179d11465168bd487730ee45e8444f9c2638a2224ce5d04e6397a223ca3318de28b2222ca1f17a5110e5198c71146111062eb824488731e3c4388952886b1f1c3de4431a04a06cc8134429985e0aba1b0c91d06c1107e22f8c4f08b5106e7a58f5e83533ee40d48fba882b411c20a43b38766414220ac3b3209d0ffe1ff8bd288272a745ea434789620d1a206c40d0f05103e1588c2b055910366338784829320a40a48826881720145d28b04880f2f442c183ba880b1c3c36244038f9a0602200c5d30b790d1e5eb85f1068d0ffe20e8c3f083d0fee42f87bf105d0f865818ca516010f76430886517c50f3e7f985251fe90f0681d85e320790ef65258be28767412c0db904c875f314c231439d873a2f321d5cbcd107620dc1ce43a99132225c0be437593fe0dd21d3cbcd0e7e1d343c143a5973a2eda1a5cbd510ca217c1a5831303010e8e5ea89f706222e3418988d9028a06021cec77d18e61dfa1cdc13b03010e2644a889102f90d3e1a78bca870f1f6c0be43798ff62c221bac9fd02f90da646e8c8b11a9)) (q (ReplayFast.packedGroup 6 0x1cc6398882a8ef709dc14f47799c6a38f23bbc157047d1dd62e785c28ee339744798e5e828b23640a288d28ed30dc41b5817a8ecf0804101817a8ecb3d3c7ab47639fc60f3c3568feb1ff61c2a3b0cec106623b0a3afc6ef0c3a04ec46c411d8a3e04723aec647026e186a3abcb8d0dee0c440a288d88c33181c65286188133026436d80da8e9b36346c58747824a04ac0bf473f8c6a05f239ecf711f0d020e04186388e773e1c7cc473980b20622088c1190222178a39bc2ef0c391cd6237845c8e672c345898be28e6331dc414472f9fb61c667f58ffa8e1b07dc0bf470b8d6614dc1d9867504ee105414f411d8a3a2f8208bc117023a178a384c8e503011c1e1768be08e0b1184624845c8e071fd43fc817c8e0338f472846ff8da2180209ccbd5179a1bdc30e819f0272180a37ec7d911c6236a12fc5ff18de097a37dcbcd0f161bb430146f98ba616e2375c6f30c0115e62bc85548dcf0afc16d82b28dcb24743704671842619c2371c9190dc31fdc48846df901a20240be46dd85ca0ae236ac8030ffe05f2369c4b5096605ea365c17b03fa1b2a265cab909962f5a366c14b02ca18f2365c14b030a18f2364c38f187a0e4a17bcbcb0dae1e2c17b46c792321b1640289108d870b0c0fc82b88137026c5e5449797960b4424b46c182ae15b4197856718ae13c20c4c033031200ba35fcbd30ba6023420c4217842e08540bd46bd97960b4404480da8d772f3c01b86b48d731324263817a8d6f025420c46b5979e0cbc2b6838c8cf717342e1467185ca0b240c382b88cdf2f5c5b68aab0c0919b639086008cd72ac4559817c8cd32f3c53d848117a50cc61988bce8ccf0a1411e466587962f3a0aec17f0946057428b42a39f923e9415146639efe3e42330cf531edd197e7a98f688c673cb47a146319e023c5a29fcf011e3914e629f85388bf7398c73b45999cc639f22c0c28f1c9914ee71c8e4c8a6b38e4729425b84b638a20eac1d51c0914ce6f68e04887307546ff42a19bda37fa148c2490ce23e02124c2490cde3daa124c2490cda3d52124c2490cd63d12124c2490b023cba124c2490a763c62124c43904920a441508ec8887314cc7814249887209243348e8e88730d2c3338e7886970b1c3328e64858f0a3c3318e4e851f0a3c3308e3a852f2184431834a851f096c32f8e2a84b708ac14b8e14845707541478e0083e7065400982c70455075612d81d51bdd001e4928007087107b643681ed03e510164ff86cd032a22243798404893f2ebc4be4431975a1ec2099c49f026502c624f80b0808b127c02241ad8b3206b2030c59900c10bf631985fa855718cc17e428d8c660a32145c631051507360e6867a83eb07346be81f50a6a364a12dc1cd04b60aac6bf43c188620f02339c673078119de21886768d6719cc33b46b19fde4002357cff11ffd1ab67f78ffe8d573f3c7f046a99f9e3f7a353cf9d054d1a967bb8f8c8d473dd47c6469f9eee3e2a34ecf751f151a6e7a58f608d2f3c8c79c46959e4a3cea348c29d1e1908b6741822c8d1f3a14116468b9cb639ba341ce591cdd1a0672d8e708cff38c4722400b8016388233ec00b1c3d19ee6be825a839b19ec0e68d548cf735446b4420ba0aa082a14fd05304150a5682a905884ef414c82c41ef83de382211dc1ef1c0d002e0f7800b1c1507c611d8df083df19ec13b829f052a07c40f78dba8cf708ec6fa4679847637ca105d05704150ece82483b2878340e41e04677a06e0f022d2d0350b4919d681985a48863403c2184673a01a10c22a2d00b0a8914de80485448a5f401429742a79f560a9a152cfa9054906a67d381a90a6e3eca0d4c1a91f7d19c67b3866f9ea219b67a0866b9e56160678a853b8a663bfa14ececf05390a6e766829a85273b2c14945399d8e0a42299c2a10a7214ec76285331da914ee29d8ee28a7314e4778422d9d2a08b212ece9304b9092e748824a8a7f3a3412442a18cd20a8429f8e8b0b023a6a29fc53f1d5119a673a86679cc2199672586639c6e1986713865f9c220a5e6fe828f83aa37aa12dcd9103e9075629a81d5052e0a3c6d98d8f04b507560ea8dde8a6b35ec155cd511ac9076e67481da84ab339c0ed420b8556082c12a90628417082c83542ab855614d412a90608a6b082c83444318862408c29a9018886310c481645458a8a408429a90168a8b10c4815452f8a5e407c29a90148a5f10c481442a7854e14dc7db42a783523f0a152c2a50a6e3ed2152c1a91f810a8e15185371f610a8e0d48fbc853b0a7415185331db90a8e29d8eea853b14e477c429b85360a742998eda853b14ec774429b8a723bda149c293053614cc76c429b8a763b9a149c5391de90a4614882930a663b5a149c53b1dc90a4629c8ef2845b08b414885811d450a4629f8eb084bb0a9c12e85811d41097629f8eae84970a9412585811d3d092e29f8eac84930a8c12485811d39092629f8eaa847708ec14e81f11b6e0a4a11dc1d51bc507d60fa829b052209746da41f583aa37820edc24b0a5e07d412481db0476151232ec68b00822f2a32dcfa308ea3e82209c4131799152e2e785e50bc2152a32cc2c102ae09122b9c1950d961b120ccc1950da61b12040c195011202020a1c199096a05340a1450f90c6143a253cb110fa620b2252cb6f0ae505461368151094e1292283c18f0a0d) (q (ReplayFast.packedGroup 6 0x10445ea86f712ae25324b0caab16da18224afc9e516e2257643f87be92af2f544f28b8d0c39254e4f28956929719741c6484d93ca2f5a3e4c7c90c691c7640683948c3318645eb411f92ba21344af884d0c4a252c4a98bd513c2047c38e8304823f258408f8b8d0c3925865d18bd513c208944a7494b840a252a4afcbcb0e2a2f324aecbd717aa27845c6861d0dee2f324adcb7d0c5525665f0811d0aca13ea4abc225129d255610987b092a708144a8494f96e2253a4a8c2c30485253e43f88ce929716e462d84dc909b252c53c884d179d252e5ea89e114e22e8c5eb862f040a252a25ec4bd097e05ea4a6c94b0c4a2f5a189cb91171a0c4c2588bd692972f5c2dc8c5b09b9252625d84e68cb7196c354492192422f542c68bd280bb017403282428a9b2f2c047854c92833e0c49ec8a51f2a06a20f3ce0d03ce383a49bc06d00e6090a499c06900de090a3d6c8630f5924c649d8910925f2f3c4d08395101a2f42491c88d111605f2490cf7908663dea00fc021003e1d345e588231799247e5bd862a922f1bdc5ea473b9ee21cec15249158976259c31b46638cc60a8a489ca7914e1243e46c8c7b11ad243629181610f050d9e0c6819102f504a61b38bce824704740918129094502fe05f817e920b08fc0358244920739242c98e511ccd1cbe29b88a30e5d077e01c80dc838b077c0e240099296002224cc26d0931240642f87d910b123fe58e8b230aa123de5eb85f103fe16ea47ac7c1028a04e21f6c9f513f205f2191c3ed06460d5c3db48ef806a0e322bfce6d0afe3924728440d881a2f32476c02f02f51fe60fa8771030114c62988be08a0f1fe42834391979e0e4461d838e919b233418f48e791463f6a470c1670f05236e36b81808e5b1cb4395817c91a3223c467cb8d16bd026e49d88d2812f025c04d48cd947e2f52465c14f047d23265e9896716da1112463cbcf065e12b2462c2d1047d0f4e1e98be0918700ec1c748c1807605fa45fc7f7105922f623783eb0e0922ee5eb85f717aa27dc303457981b601a406e45578aae15e225cc78b097122e65e7832f0aba0e3203dc23f00f6090a45bcbcf06520e52061c0c302fd22d63e88b11104d22c649f86e28fe301bc034823c86830d045e847bb837e35da3d1c5cf0f611cd616f87348ec7174c20c470b97a61eec32244398b4237ec5e587a31ac610e42ec844e84ab09543b146a784aa1c2a339c2550ce5196e32d86a685471fc432d82a28a5f095429741a98cb606a233cc5a10cf114e63b0853885271d84149434b8b42076c1a58e7c85371d8414d46918ec21a4211dc5a1047507c62d081f083ab076c2d081d483df16840f745818b42076c2c042c78b42076c163424983b61d842d08248915f076c2d08438914f076c2d0834b1ced096e2d081db04b508ae2d081db045506fe2d081db037d0a3e2d081db051e394a33fc00b0cfd1ace12a86b2878309541e0467784aa19da2a2c2550a8914de12a85368d571fc435546a98fe21aa2152c65b05490a9e32d8f9f054d22963f88fca91471fc47e6489f8e2e1c6c0be489b8e2e1c6c112489982ce18f243ac91b10e9225e0cb819b02f5224e5e58473009d22260bf84a3065613d2443c1a3034a05ea43bcb0b161e2f8a433cbcd01fa1a4c09a450f8a1e1a24431886690eb24fc407891090df27c44f9817c817b02f40bf486d905e219e63c882890af2f2c2398853806a036a428cbcf006a1b22427ce5d050a397a426cbcb05861532425cbcf079200ec1c948498c5e2e942df484386be0d940bd484197a602542f0841690772f5c4478b8d0c1520de3778450906b0b0c2df4833831a1242411cd8d0f26362a165c6290595206e335817d12ce2b5a40cc9690301205e0ed85a104561764227480d878a0f1c5f04781857a0cec1df40e19796037460180e08d1b1e045ea41dd8d1a1a140ee4809811e09bc1234497979600fc23f8496900f3c4c5e88f351e6e200e2ca8f1b10033bec78247ff9e623ccc2ca8efb0c611fce2e7820509291fb646a8c8511a519f616186250b7d002e2d0867d0fe637ec0f087ed00151fce11d800a83c307846f447f19f8a132c7e345a19b5e05646d842558b422f420edc1db0cba095232dc65b179d1fbe2408bca8fdb07c40f747eb8e461bc4300406380c6017406f47e983261f9e2c185548097160c2884033832200ca018c04b006200ba3f2c17902e6192a3f1c17d03861f86393869903b91f7e23784668fab1c8c393817c8fa72e8c5558b5e8c8f05e40b986468cab2e345c88654822b2f5c4fb87be806700cc0174107822a046c2f14105820e04142fe47c18c06044c2fe47bf97ae2e3430c47bd8f1e1e445f147bb98da1112024c031009200ba3dcc5850aa9170637885c0864f0c9c3dbc33d0c8512063db8481179d1ede5418bd28f6b00dc017439d979a1bdc1ce47978b8a170a3cac7970f2a2f8a3d9c85f0fb2216a3d8c5f10b85020e05180828f5b217c0c047ab97aa2e3437b861a8f530f3c7fd47a78bba06e22edcfe71ff107d672e88f11cbd07362b485db037106fe0e681bf03e91e961b2835f0ecd1e8e12a804103b51e86798879d9e0a3c6a027c0df009e036a0f0ce0d03c2383a3c3c73310511d7e3af8bd4888f111c5ea47858bee17c430c47838a2a310428c4781947a1bb430e477f9fae3f9a3bec8f30301) (ReplayFast.packedGroup 6 0x6a20edca311a9e28a445182a30ec2076c2d082911f2110e66a78a290871205e5148d4f102d095651982548d4f28cc3534633946218ca1a5cd4f14520d2a34dca310d35106e518841a83ab353c0ea45819a9e28a42c042c79a9e28a41634249946228a46a788a3049122be6a788ae914f353c51488a684b7353c514825a8457353c11541bf9a9e06fa227ca29089d0a3e5148d4f051d19fe514867e801728a40058e311c8d0ece51983b2882b28cc20a4a8394623d1a53fca291c5d29ee5148e2c94eb28c47a44a738bca173c3024a6b82ae173c27e471d931a1c72384c8e30e11297e0a6863c8e3f2ea438f891094af11247244a559cd238d429d49c994a22722529cb11100a2bfa528cb6d012a2f4a527c27d17c116662cc824a9493124c57f438b98860e2a18ecbcf02fe0af418e83928d8f053c4e540bf927621e4363407180e2015405f4a43857a0ff2520cbcf0ada0e2a51ac4cb0a2128ce821881b208928c679e8a311e7a2f544f48f3e94632f4c1f58f3e8aff395c2bf4a2f868205c411c4a2d8fba206c3c146df8dbe24fc4884a2b850a0a040bf4a299c46081c7124a2788e61172512c41308b513de27d8c1909ed288e24c859c872300f41e483908e5f3e1c3974a1f91ce3faa50cc47f143117ee2fd8538943b0cbc2e684fa94370cbc1ca4a1980760e5a50bc32f09e118de0be83ed0c6d28561fa845a8f77353c3dd4a1390ce3c7a397c9770e5d220e440888302f909ee15e827b1019282e04b80950c8928165828c951605280e312898a874b1ae41d24a01902a18d24fdc48708d6117a2a7c32b0a9e306427d498d88d226321eccf2707b23ca24fac24b1cce39ea4f8c93d1fad276e4ed860a93d707e415b49df829a13ca036c41900da10824eec167028506a645181a90b421d840ed82911f2d092e451824a8a73228c29c425d91460972347c8a30d1d08b6451822c93b7321c30449d996c21ef24ebc80f127e21524eaca6f08b9274e17282ac919f27dc46749d18e26246c48847c9955e1f224e7c1550a4613e24e6c58d1ec91de6735857f0b261de2066c0cf019a13e24e5c5e1047d27262f28b6f047d271e2e581b8938b1eb410f458790b6216435085870769236e46d8bd293871a1c0be49c1800a06024dfcba7137b221445849bb92661532328c24504820b5c04b8650937301f427d48db91b60b824c7cbd31472263a4dbc85f10551f1e07780f30fea1f1c3ed866a936b09c41358be08c77005c00882f08ae71ba42b9453d8f96238c42f863a8953164429e8b0485ef2f2c2548c6505ed228e74482d71d0d07be45181ef0e7e380a0f7c1ef1c351cfe7068e0f184e37ea335c66b0e7d1e663cc879f030126ce11f8c29047926c637b88f4935f2f2c1618578935b1bdc3e043398672190a45ac919116926ae390872502f926a636786008c932f5430d8c970c91269e0bf8499012624de499893700ba031a214c21b097a18f2158c4290561190632089a588ea2f3a232c35908c91b760fc86dc934724ec38986029343151c17288d88d8b2e9449d87130d89078e5d281e31276266e389891091933e0c7c2858d1eca197a1deca43077905d642f87cd105905ae0b58bd311922db40ba88db0935266654889978826117a350c6a1179926565e689350f1e17fa4c9c095047d26465008bd4931f25a4385498d88e22f824c5c2c3055d119623684648d9321bc36444a997961b5c3c584a8930f39741408e5e930b26744cf838892df2db4483468b8112221a340c68b0d02397472f8e55186639224a7c99f15fd24b61618915840a0ae2483cbd70c0a322c30448bb8e421c9411246ab829e0e92354cd771a9e06fa153c2a70d550a4e15386a88497092c149423b8476386a451c1ef1c391aae45186aa914b228c7ee429d83523dfc7cb429b85361d8414e8f0e90eb0a6c785486785363c220d4c1a911490a967cd82a484471974111481b97222f522c8c59117a10b5e16b892d17951ede5b6881a838712ec0e146cd802a25ba364c0f512290dae3898874864f0dac1f283268d6f27944a7467197a6178435b400996460022299c5f1117514c607d88668a0f189433844c791061b44336447d830a1b32208cbcb08de0c120f9c00d03e50db61b687b68647131c19144098d32141a1f1cff31fea0f8c29841cd88fa07321fec6c9179d0d1610387fd120e0ab211bc331046d047e33c853280e71b3c37a834480cf0ff42048bd5023e104c0338bcd15222f44231836b06e21d9a033c987023e2f54204841100da01cc03383fd082618e44c58bcd15222f4423189850ed1262e312895e925f2f3c4c1892e930f047c5ea840907fa261a4c4c99f133a05f24c3c98715222f324c3c70517a126160a78240930715a42b28be093032e3430344c5898613140bd497f910a18124becb6d17ad25e638f86e59272223c372444388862f523dbc4c30f6d25de7cc82a492eb17dc3044973833625ae02c802e929b0b1415d8be0823f047c204841108660ff45ea896b129a1bdc5e6494d92ae25320e1c17d03861f6c43d87c892d72f54103820517ae27945c689570dea258c094896b08b9258e5eb8c95133e1e96112860a823f1024208843300da01cc03883fd023e258c4b587a492df1ae43db495f92be2f5a3d2c45d0f4a2f3a4b5cbd518622f5c4ab86f71799258e5e683fd0866)))) (q (q (ReplayFast.packedGroup 6 0x2e060888107105524de0478936828f051c0af88d496fb1bcc30d4b7996061f0a5bac11f0bb22be25b9c93b07752d761a0861a96b709b40aa849496b327945ea46278c4e2e945eb4b399cce09724e0c8f1138228aa3ebc4cb15f91f0e4338b388cd71f5c3e1866a8f9f03ec3e788a896af00fc23980dc96ab1bdc46c4b53974a254a5a7cf350d352b0e6b08bcb179a35dc56188230ee317ec2c983da8b030f6c2c085930bf507b63b8884f03d911ae235811c969b173c10285b8961f1bdc30e4aa997a23c4c2ca8b0e951f104c4ab49459272203c5a4460d951e2e3c4a2860c8ff31fe400188a2852b1774554420b852a082a5a4c91b0e3d2d1649c88790df92d0e2c985988a6303ec2984b3f9f060a924f5c2e513d5240e43a8f1e91c73e1415246fd8fb2238c37e419383261f1a454c8790e1222a214fc5e516da16e213bc277053d1bf646e8c710df921ae4818ac690d336343cc8d8a8df321a44358be28c9f1b64377864e88031be462d8400967b316c2dc418983120bca59dc1bf05412ce678f8b219e6a26fa53fcf630cbd29ee1f883f3163d29d617882f488030f9c20049a99fb23f9c7fe8537078209dc4d4829e94ab00fc23980da949f174c04a824294032abc44587c30fae28024e8c87913a126a620a852f079e3fe247bce351c7a14d452a46cf971e1b3a29cc4b10b9e23da1edce35058e17ec52b853887ab179c2e385ba84f726d41ed83d484f309ec13c880c8e2f1c5c4d44a039cba397c1438a4e83db07b470647d3971a1f4a167c323059e05ea467cba3130a233a4f7c69310a90ebe53c83ae8853005c0098428874b086400983a48d9303c407b86c88d8b247436247c7840a280a355c0f711221f1a347c4b504021aaa14dc68f053508b6116829a8d231a3c34843b3845a1a4214ac3b3052909de1d982768d3729d434d49d594ea3d724dfca751eb508ee11d8a7e83df07bc53f425d9d0209720b7ce1914f505ae0b7816a8fc726243f146098c122f5a1c8c391179d268e31789d48da31ca44df46cd93462f32307c0110d99062e257818b0abe1ee22b8c9ef0da10b6630782d885a715c416947c990f61f22254c4930951088e0ac8222864f12cc1934239868208e2397cf710e5d1d366c68d8b16421d3259bc4130c392a061f3846f0e09026e37b809a923f173c2dc46439f0e3d8c7b84337866e190a37fc93b0f811bd637a86fe914f2a0448f4539914e14e223ac93910f224421d7c475075e2a121eac3d509312cd67b18f6c8a632f3407e853086970f9c11a424b8696092a599c5cf097a16e24f5c2c113d51bb623782df0e0917fe376864e826b2f3425c85ff02691dde2e787769663113c29a446587ce1192304cb9916d21822597c6930bc519d629b852f0ce91e5e53c87150f2d2a0e7998a82964b2f5c1128b2484ab239c12a472b8e56262254ac80f15292cb62c98e66965711b4231448f8ada11cc01f8359091e0af41cb4acd90861ed23d0c7a115992bce6c68d8b15e61d32594c99f133a070a593c4fb182a13d216cc56b0b9211dc16c81b8898f1bc42634b2597ae2e944bf4b21800a1e6258fc367055d2c6e01e8a40962f22947f5450d897a1432319cefd179e2f4478985950c652c561ac8bd0961f3c6c57a43e189260f8252aca550892399a093c12702452c2624984f6960f2ad41c485c104492c0e73f825c85a7183c23882d294d712c42518a6a95f72f3c01f8aa695f3385c53d49dd9602328457e496f831a277245bc3c3116d1fae5eb8aab12dd07b60f68e0e8da31b443f54af783d2203257acf3115052bce0d0879887ab0f544da4af18542113a574c209041a05ea573cf571ed91fae43e87ea86ab0f0c1aa42418482304c1214ae5889e38fa571cbcd1aee208c1474ae1889e14ea2d2c52f082b169420a4ad19e0e3c6a567cf31159b2a0c7ab47ff8ffe2a0a565c8a3000a1fe252ace3f1c92240c7288a5495932db45af4ac79cf6092a562c44f1c7e3942561cd6117962f346bb88230b012afe55f8bce938f17745f0405f8d42017a138c1f90bae09c432c47a7979e1c744c687a68e3b2f3c1ac871c85a70b4c4e34ac18f422a0a55fc39517f60e4a55ec4bd0ee91c662e781570ada12f427946a78d5a239c38c86a69573217c3e6882a95671bcc2634ab18b2a3bea554c477037118ce3188632954f2f3c239838c92ff2f5c5b8897e954b117c20f8640805f1a840174aa3844a13fa4decba513791e1e1ee878695432d8c30c46c5911e1b1231ac7db0c692a7e3fd8b1102e92a762098a9108b52a6642f87cb105d0ad616e82bb056920de5ea8a3d106d2a5e2c18bd0935322344d448ef88e623ba54acba912722442549c8630d1220a2518cdfb14612a36177864a8f433c4c5e88bcf1dfa16543d04481890229e422e47c990161f6c3e44a8b843616da4d4c6f5135128c64578a30950f0bbc36b849c950b120453c845e94670b6c15c46758782169433a4a318bb2113a3ffcf1317a23c1c78d87fe8d9f2a6c30645c18d9e170246dc98f11b528a64b3849a8bef17dc2f88608914739745158e5e8a6312e429886930bff31bc2ff4797931218f65488a708237052c31e41138226046c42a46f997ae0f9c37c477b82c2060a3b0c5e90f2d19d61d984150ef5168633a841485472f5c2e285e90cad0a462e285c917c106a65188a291a9e) (q (ReplayFast.packedGroup 6 0x3f9c7eb893d1f062aa47b6409b8fba099c04d471f923a1c7a604cba517ad2ebe5e6893b0dee2eba5bec6f71522067a38fc8050e3d209e0ac814b104d1d263a48745093929d649d86f702891d962c6876493f327e45be4a4994ea2f5a0a8c46d116e05422a0c4cb0a8229225c7cbd1057a163c5c787808daf0af419d81e48bff1b5c2ff4b0b963a2c2c5024791979a1e44544860295533c145544c078fa220c212fc25f17990d261a48bd695532aa47ab4a45948a3dea5c1cb6517061862602c55d0fcd300e2ae87b89803124c2ae8b048dd72adc11283750dd517565e7847f007e1ad22aac55d0b121552217cbd30baa10bc20b4a97911e026a3c5c55d152e1552190c321066d17fe3c58a3d0bfd2ffe40d8b8d0cad245e4f289e90275071601e81c48d9b2f3420989170d9922660a7889896372f3c1978b1a8e071c0c31a4bfd956e1e5a412cc7f104915de2bb851d0ce12d1e0a7801715d2173c48248dd91ba2d1c46a467b87ce19ea5fdc76713152fe64f288bd17a5193e38482ef0c9e06024b5c03512d52e2e5e686f7152224ec39486028cfb081433e4931911e24c22dec35917150b362bc85bd07f906e616681b886932aac1a447318ff61eb43984a5f8432297a526c09514990d265b78604831718a40c58363179d0cb61a4832c97ef08945eb4bf586c62e4a5f9c363144d2fc65eb821b09b92fbe322870b012e036a5f6c5f1096224323c0c78102fd2ece1b384908b67081c2d94a7f927a29fc7c241058dee04122d9c5b30c152cf63cc81308a4f2f5c555852695932e3456444dd97ae2cf426e4ac993ca2aac5644b7389620cb60bf84a306592d5e3ee816911a52456160891491732f3c1b188b8809301240bd491f97ae21bc4bf4641939e30f45db413b923e2f5a09bc13b026e23521c6c64106620e32462cbd301f203fc17789e50c8919662e782050cb1152e5e68715152210321c8c5cf0a962f5a0a8c151072108ee11d8e0d03de07c46f48c251c1d10de5e98bd5147e10da0d3c7fd034d17e65ea8bd7171a17e21fbcbd317aa27a41fb4893918a092a3d1c22911251e5e4f0879683c7223c0f1428f83fe1e8a12dc25b051d25ae008896a87bf096c1ef4b3396662f5a3e7c1030f9d29ee6298a7a8fa727dc3e9470d910a1c32559cb57179529565b98bcc93a329545e546f593ce1bd2200c40117ad251643c8944938324ec4e843d587aa2f5a214c00f085108562648215113118165eb8615193a181218dc357063524ae2098bb28be717cc5e6473986e21ce21e9c92b07a523ce47989c08d9f251c36745398a722f5a38bc9e70e2d285e4f38ab2874b003c1d244d989b23de235dcbcf08da1aea252c5e516e212945e98c57142d09567e98254816b010406d4077816a00ac03b404d877e01341da4bdf923a2f7a5c8c5e508312d1e1038b91168e16da47bc8f717ad23263238180854b23241524beb8342177a4eccb6713b12c9e3e6821e96332ddc5bd8be2934f2c645eb433597a20cd45ff83be8c5724ac315470d974a0daa338c51b183a145a196c32d164d13667bd89210e190e461608391134d049e5e686990e4a1362091cbd3065e19c2090c123024e04842514be9850a16722afc4af0c520dbc2af4be797a6174c1f3841897bb2f745eb4be590ae05ea529caab14a52f7e3fb817497bb2604651883a94372f3c2ae8a1a86370cf418d4241812609020a8c1f9058205425dfcbbf17a92f6e2ec8af895e337ec6f485d915e1264e16185d3040a264a526c2050ba601ea522ca45149a2f8a470c5f111c12c6e5e783c916352f665c88b8d0b6d2f265e88583067a0ed25dccbb902fd2f1e0bf832b06290f7e1478ac687af3e1449e439b833e0e6a13dc26d04de09ec1eb83df02fd12b603684ac978b05ec18b896a90f721ec31a496b912e25aa5e1ce3d1cae1de2230c41315221182596c32f08451dee251817f09321dea335c0ef0cd501a652a806916ad0a3e3dd86791c062be471f828f165a092a5a1cb1115fd16e65eb85cf096216e2587c93b0ead23161638b428fdf0224462447988f21fba52bcbd515222c3a45ccbcf08da22e247bc88f0c151fa610188348b33081c41a444f8c2e187c5f0424b8f7619e47018af90542113c47b8e35058e092c52b85988ac7158c3f4455f8abe1fa25e0cbcd17aa2e4437b8286977f104c37d4bbd930e1d325ddcbd5028a1cda2adc36f0ab52ee6251833b0a352ede0aa852309e9184e0ac81571055156e5e7855d0b1212bc5c942d596b624da14ac55b0c260b5414a48c582ae23121e6ca03079a09f231ec9e10c7926e64dc84f2976b10ac2114bb386820ed25c8cb9117a9199e047866697631ca405f4baf95220a1a5d6c05902f52eae49d888f13352c661d4860485a32f2c1688a54914f106c34e43d39632229a1e8c3c70af909e61e183c904f10a1e3e0813884fb397472f8287114609f41e883d28e0f24643e8882c85070b743834279850609e25d0c6d911512e5e491809a93e33e0c4f8847c926f126449b817e8be717cc63a85e2933724744cd498197ae223c4c04b95890e0cfa5c9c19d0c521552449c499044e224a5c7c051077125864b08bd6848f022412345db882623d223ecfe3079e176a141c28304fe05fa104c20908f9235e46a8c8911ad010e32e8042841b083404040e3811e038a5c5c48d08bd) (ReplayFast.packedGroup 6 0x7c40f7800b0296046c5e8818b076600cc5e68bd7174a24e444286e3117608420a5ce351c821a043488bc316ea06fc6bb403386b207c40f780330c4a35dc17981bf16ea07d472186910afe0ec471f82c308722bc40c6814b042910e60cb86dc8767062c08d81f103de2f346bb81bf16ea07d472186911786098c71a43b19c92164c52943ad97a61f9451c864c84c72ea45d8426191ca17fa0ccc32b0af9062e08d81f103de39cc1d981f516ea06fc6bb411b97a20d645e8803304c219e40f7800b04c6066408d818b1bd1066660f8e430d021a4421c8bc31c9238d41d681990da22f320cccde907622f3443c8919091e189c0cc86e0891f11cc22f8b5908262f5426386f7024e2d4a1d8cbd3092e1b145e643ad9bd22f5c1d6887912322a543948bcc875b1894179818d02960852119c3190f26152a0fac00b1c861a020ccc7250e4221ba08dc2631bd20b2440283ad174a046c447893912f2125c5e68bd30e5208cc4f68821103e207431a86f10332274208dc263075a2e9440282610cf207bc0058de90762046c13183ad17a22f346f4850708e62e94402803f006605a44478bab092e309c4d78bd303ea13fc2658aab0d960c9424743b19c861a0434884391786392471a8507179a270424b8aa117a5084648c8ba5100a11d41868bcd17aa1c941ba883a83eb2e345ea411b84c22f6c13183ad174a20145e8867903de37a40198e49187e1a4408d8ba5100a07d208dce6b1caa390471a811b123211d45e68bab0e4a22ec24b830d123e2f4a0fac98703ea2f346bb8bab0e9a358c0ea411b88e6061c3128211040a0bcc49681d702350eb66f48bd104c6098433c81ef00662f5c1d88e49187e1a44325867903de0eb471a8e411caa39ac6f4803f08e62f444c3884f057a0ff2325c62504120bca21cce431caa1de21d8c5071bd10eb648c8879152a1ca45e6426384c219e40f7800b1bd239cc1d98c3f0d02390c60f818713d509860df8d76806700cc33c86a8806700341ae8c47076625ac6fd8e730d2231146178473031e380c592819100662f346bb86a1127e2f6c7218bc30afe38d43bc88791c7e3954724836b10a610e45e98d8d0fee1ecc45882c908e61a841b58ab30f321e7c43c87210ed61db443786c308ba117c1318261075a0ec45ea82ef13d228d432589710e0522c6625862711612c961ae8c3b037e35da437c7f70c4a2f5c5928225061a21ba1b5c879127e1c4c625862706d5312e22f842d17a9311e617800b06ba00343408e43188e25ac60f4c478cf21aa2617c1ef047607c46178dfa988b0d743dd8c450f760d7461d8e7300661a845e6872918522f52622c3b30cf207bc005800d0d02390c4b58c1e987f392400586830d02164c71a8e40987719e40f7800b001a37a45ba8e430d021a442bf896b15e238fa61ccbd307ce048a61bc4af09911dc64f28bd486a70b041a9414382ca050a39dc2c70ee109567e9869f0cb61cec12a4639857a0e044dc41ff83fe2d6a2fac47306c6117a2d7cbcf17a60cbc1f384ac8b5b118c2d7845e842316b42d8845c814700540068ae90fdd02860508494810f021c05183e9042218e2128c5f504a130d601080190586126404781f90b3926ae49286528dff2f344d586fe8c371bdc548861a95172a2c5eb4c3397ae08142dd4a83840e1efa4e5c09513951f164c88bd6846b004c00682df04691c0e0be87c50e05170e31084c10b8518c65418f130c6130c62c5825082472f4c23f812282131eb408444f3864a13ca617c7391bd130b64a187db062130ae000888693ff2f5c4ff8bdc98532f3454883ba806f05ec01b8bc4984f2f2c04482d08b830054192871888b322542e0408d97a6023422c4825904a20aa429cbcb012a11fc16188528aab0d6c0ce8554984b18a44c54a19971a0e2430549df85ae2464159462d84ee18b41054315865e157425789b9062a0af450c430d8fb60c3235dc56d17a60cbc4ef846d0d760b7c2564c219622087a558cf1317a21a5434b8ab110cd2e16195817e8c6b2e8c3f0822515fe18d44c4424784f2091a040c76701012d565c68b549543257c5ea4811970a2a823f0c811133e1f8260fcdfb0bb2303a5f5cbc316052c7e1608b1e93a7225c4e9410f89d213b455341098212043c415447988f21c1210bc21705e928c6518853a9107220c3714a4597d6136235fca451ef1132619d85210ce10fbe5e983ef0d7d082626482089837173c25886568d2b1a547898f1e982f1f6c5cb42a18f760a8260ac33b11451f3e48d86db16fe1f3a609c00f002e086a04dc81b013530461b88bd0922727844894c0f9c062be25f7cbcf16e7210c239845c934b17845ad46e192721b82222c445134a2fba166c021004600742e68b728177037405d82cc981b12c44aa4c0b85b60ba45f0446b88ee11aa602c1f905860aca594cbd7174a23da56dcbd313c2111256cc0eb05f1259659489488fc70d6c602410581e22f344a187e31522041246ec9430dee237231bc97112ca18da554c8630c7d1fb64a186f70fd9294e72a8e6a927b2b6456d8be2918712ec5a143bd877a060229ec7d90a790eee5e6894307751b5636a8baa900f2e94529461591861262297c88f0c29102e588840a882b3bf4133cf1310ea3c7c34a8807083626fc7b886a50cb61ab47c3897711ce3fac7fd8537078209dc20a852f1ff2))) (q (ReplayFast.packedGroup 6 0x6260c280bf979e2f4405f873906b2189410c82f2817f2f3c2398bcd0c4a2f4438283f107e62f540c480bf0412192c6098986817f37a40f88d77037e1c0c1d8822d08e62f540c48bcd041240c431286f7127621e42c68f8f017e206c53a89d51ec62f44789855b15021c141ac869720063d344f4845f0836104c2ed819f0e2621a46b186e3102e3bf412a4209900a24645d282110d6d075610285b883132f3c3128419029e0e920b2c1d515f102fe5ea89b90c4a062405f87cf17aa2d1c5bf8165179e11cc5e88359179a24ec1b288150e0a117c4f486cd131e12e20c4cbcf179a0824394893b17aa1bdc54889b90bfa18940c4420997aa26e43128bd106b22f544dc81650e720824179483988361a7a05fcbcd10721ca45d480be90732f445ea89b917a6189454047078ada297a2f9c9d515e910a65e686f70be505965ea89b90c4a20e4383880517a222d40208bd5137221c41f983f102de25cc44b817b02ca10a427784eb154d21c63828473179d1afe2ef88710d7d10665e983e708322dca41fc81b16ba19c241cc55b17a11cae0808ba08e0f203c5d48b110e0e20fc41c8a0513ba2ab4557899f0e56220a230c35916550d965eb832317ae18941f38bd508da11843898a21030e0d943da86a114a9205650b8ba9102a1e5a10cc2190285205e7248593102d2ebe02c892a974f15745fa44e989d2134c2dd49bf901a0ff23f2c9bf0fc92df61af8b7c939f173c4e78bc696fb00fc2b68325154d2556312895480931da40244475901e11d25bac5cf0c81273e2e789ce96bf397c4788e5c96a7008c01083d89693006400d83d8831306244dc8bd494833bf44e049b997ae22144dc49eb9bd21cea440c0b106011a9e4bb90310d4d06260c489190fa22c4444041898d4227ac5e78bcb04122f441ac818893d72f343948ba9017d24462bc82bc8bab27ac5e6410d979e00fc23f832f0baa310c520410b821a042c4884b47974a2aac35b4b3d97521e5a596c2f1030925562588954964b2cc454146318c623d5a4dccba5069122fe5e78359079222c2440c83d117d205644088151691030e5e985cd0ada0cbc236842115d20d644dc82bd018600f41cb495587ce2552578cf4f164125562e689548f872bd43f242558f86095235fc6bf0bbd1f4e5b787d295d30cbc2e6806c8d772f3c1ac86ba88332f4c23f808b0831270678289c093e33db44f84ae1896e2f3c2ae83630b5d21ce5728b308d7f21cc35f49c18f262702563c5950f8510865e9832f0b9a108220ccbd3065e173420c4aa18aba124c4028afe952b17845964a478b22160c52344f7894613da295c0ef01e214aa48fcdfb102222bc48f48038ee22d7a0a4cadd02911fd659088030fe92a0e22489f494fb17b42f38be094bf0cbc1cb4a4b8b0630da352cf071e261ffc78d8f570fca3dcc35282931f0e3e242c68f651ed91d8e04a8762948f203c57e4a35876238d45e147799e0a1de2510cbd715d210023dcc19d0f7116be5e78bd30b9a11b42d7453f9e0e14fa50cc54712760ab24fcc283081d171e2898c5b0a2d170e2e385c293e72f34548872913d724ec4d649db856e308c159433982f60b7c19c49d5979e16545e843d987b22f3a4e8c9bf0d35271e5e7817f057a22c623988b08acf05ec369814f0acd09be2ec8b3b15c1090613782408bef17dc48649c18fea26fe7898f1a876f079462483b6935f28843644987851e05ea0cccbcf0786066217bcbcb0e260bda4bcc689069d00c60d2803092d72c0c509491f8bb22b9239fc5d7138d13de25784f682df0d645e7411f823e2be40b7873f05411b7644b82c30db922de2458bc68bdf18941b282f1030917a62f485ef101922c601d83fc913f00ec16a4899966227d43b6841d8892207205ec41d009e02f2449c1231aed21d65e68d77104622ba437cae103c214ea433c18713d5130e261833d009520862c18670903f2f4c5bf86448a57227c48e852a8ba317443d641b7836e292c5238180903b392457044419272234a18fcbe1136a110213ac275063d13e6195835481d32f3407580e9167913d627c8c3d09e9030e50e89b90185205e7288b38837f06fc57c816f0e7e2cea408c123183d19fe2ec8ae4829719fc0a541d5824607523facf37137d1f9679b89d48d373cdc34d47bb9e6a275234ac8750d291e4e43a8f208f03219c34a477990ce3c8212ece6904b91db67348ac6847708ec721400b8476002a0f7c1ef1c811c0e0f78e428deb07bc0054535902e14d229dc8170a751b8e40b8e3e823f1eec08f46798f7619e20dfc1bf023d0c561ad83148c6f18dc0be46e1975e2f5231cc78117a10eb61d68bd486fb0df431c46bb8d762f3a368ca1917ad085e10b8bd68d9712bc601425b84b6224a335c8910cd51b0e5d389788c37186c5ea430d8fea0c32354c205150519b64088bd68c97306c5eb463596fa2f520fdc1fb113118ae45b8bce88172aac20544bf897e297a313c9f717f10a3e1ae896a830b12c41474143830a050a2b9c9e70ae517064ed8bd688b327cc22c45b380221702283cb13173629f431544978de22234336448f97aa2a444fc4443899616ca21cc00f168d0ece43e86f4845b3bf4019421597aa28e44b8844284232e9445d893083eb3bf4019414b8d02052a0c5c8bb1379052e5f5822c824706fc33c411b97a60b7c09140338236) (q (ReplayFast.packedGroup 6 0x3d3c3608b211bd21764361824b1ce62b045618f5716850f5e6b086791c6a07bc3d48bc31c7a096c7248e510e0e09745e58f131dfa284c340829b15622f445e78595169e2f344118d77079e400c7e98dfb1f1e0f5c5e88bcf1f1e19e471a81ef0f522f0c71e825b1c923944383825d17962f547898efd14261a0414d8ab10b2a2d3c6fd8875171a400c4f285d9164a39cc44c8ac1168e18cc5618de90d823d8c4e843d797a63d3c3608b211bd23d8c2ec86c504961a8c7398ac10cb62b0c7ab863307ad0d7625882050b9e055c16088a4858f2c843fa8b531692228c4fa425b97962f545c68bd10d4a27dc12d84b10be206145e68a910e2a250c37b839d0f560a1c5e786a106821fec48085910a22059c178835d089a0ed212dc6a508922f545e88d610cf238d40f787a917861a046fd8bcb179a35dc08288231e262f3c77e85950d221a5c4008bd31e9e1b0420d8de90bb21b0c19c82c704b639cc59c85fb158227047ab843290032e8c5c680730f2e22445434567804e159a352cbcb08922f548018fd317a238d46b087a91c7a19e40f78bc31bf63e3c57185d9179a35dc43a88230d8a3c4c5988e731672052c44c8ab11206200450b8b2b1ec62f4c7a68de90b1a290439d873d0ffe1a944bb8f5708492b8e7c784491796400c7e98bd11c6a35843d48e3d0cf207bc5e186811bf62f3c77e8691079e17645718d610cf238d40f787a917862f448018bd50bb21a0477e8691179e3e3c5e58b8d1c7a37ec4f28b251ce621d45818899179a35dc3c08f0510462b043c98801168e18cc39d8de90d823d8c4e84ae397a63d3c3608de91ec62b8c5e68d771672208c3628f130f02092c1638e7314261fd420d8ac10bf61a8c7ab86330cb60f5a5a3cf050f261f941e78f8f168d2c965d286e511362ca2383cd61164a2f2a01ec03d0e0d1abe34f89410cb61aba219c3cf1e9e400c31986610dbe10ca5a3cf590dc52d0e31986610dbe10ca595c2c103f229ec0c24aa39eae1b8a0a8c1f9179e17840a848759ac221d45e544f384061d9c36984f28d83178436049d19fa63d345208f570d46196c8018f6d0dbe25dc33b4801969e27442ca88008ec73d343b14a8788b22a8a452c905114916ce543818080b708142d982c1163e016c3bb4b25979a35dc4118a30883b2ce420e825c960b1eb45534af99556297a574c629034a103a0fdc1a303f51abe7eb86ae884b3f4c1e786f51fc6287c7fd8f6308492b361c487be8dc73f4c5ea8f630b1a1a7439e8f6d0cb625dc4a086e2918f024c54a45459fa60f3c2a2478b88da0d8c31485e10aba12bc197878b118e06940d1806701260b7c2114aaf844a1b42556c941162e0f3c36e46bf8bbe1afc553c7cd18411abe39582498d5e09224bfc72b12fd29de236823508ba0f9458f41ed83da17645924a5f96221fec582497f9fc625fa510c3dd1841095e160825688673f4c7a78fe30865285e1f38184811b2f4c1f4808c93e33e3c3f144339ec610ca4f4c62503a91f4e7b186a31eda1b7c3f141ed9c9239444fa81ed11311ea633c8c1e87c73f8c1f187a88b832f5c5c683750b8119de7f18fd3079e1f4a128c48d0c3e0942316caab168515167eb8ffb08fa19dc2a285a10c5926e680186dc83132f5c5c689b917ad00265c48008817f02fc5ea895f179e2f4412a81888ec7196c520876293732e8c4fb85c0839307242cf495d92ba2f5a4d6c5a1041526a650f8735a0061cd24bfc6b1135117262e481b8916f13bc45b4675973619d2460ca9113591e263ea87888a9b03842a688c092e708bc0c041e183c2047a4add0030a6d19ae3cd873287ff151433583fe92532f544f08be30aa22e1c52b48e78682186a45bc4eb0af919d653b892912b510ae4bb8a410e7910964f8867486ab0d54212842b17c122c65888493095902fe05f867c87833f4c1e040bf817e098c5e648a58ada22da442c4cb096220ea3e7cf63107d1ea6356881684931acc12444338d46197c14988e30fa507860f08c0e87ff180413b4165837e07840b243c19fae0f02048cbd3012210cc1ff46a78d3a1cf432d86a68e6b1adc7fd888504ed1b7635887ce87af3db432f86dd07ae238c371cfd70d5e1b8c3d486b30e691d8e356873d0d6625dc50f8762910b14dc300472f8e5e1682441c5a104ed0f067e986e30f5214dc3008277078221c61e786f4907f1a8c7b6865b0dba1ab44bb88178d66287c124c20b1ff6092240ac69d0e7a1f8e32d89770fa71ab450f87cf8d661d8e7fd873584ee092629b85a0835309247c281a8853b3e0c14e46af914a1aba395c8a51fd91bd647386ae8dc7239c7f646df9ee63e22351cf710d451b767b88f888d071bd434146818dea1a02005c00b0d011ace81786b28cef40bc33b45a1a05e168235bd0310d6519ae81886768c0340c42d045fd812e180207cc0f90e5514d60068acc8a57004c39a451995d22f4a25fc87f0fa512d63b18bd2894b22c45e7410581da03bc0824419895e1f8a1d8cb6f09490dce07b866a86cb14ac5e5403186e600c219cc22d0a6907ee25a81fa851f063425f4255801a0a3a116c11f0dc502fe5e680bf17ae2e944428bd5123208b44f2897f142e22ec55a86de845b2f3c5e680bf17ae1c345e988530311086641f85188423210c19c4209895e16145d341898d1e046a05fc62503120fc41f986dd017d) (ReplayFast.packedGroup 6 0x37a408f8bc3065e2f442ca8bcb179a208c2f08f4f00b6163c1e78f131fa639cc347814b16061a5c20d8359064e11b4046889702f601647b181e71242024c036842f0d3a2f9c20b83eb084e0bdc25790030d760f1c77e8a1316421cf435786a708ae3e3c36183c085ef2f4c7a78bd10b2a3c4c33c8e3503de1b046f4811f1ce6052c34b841b064e0cbc236808d1ec61a7444b8bc31606163c1e78fd3174e400c77e8a1316421cf435782f708ae3e3c1e085971aed0bde19785e105ee103c17682dd12b1079e02d8bd317a20c9c3478bcf065e11b4046817b1ec62f5402c8bc506b23d3c2ca8f131ac219e471a81ef0d8237a408f8e7302961a5c20d8bc316062f2c5e688230bc2163c1e78fd309460dec18b90031dfa284c59086a309ee05542788569070a0ee40f28413090e12341a08d7703ce3f8c5608f571eda1b7c35287cf1f1e27dc3d546c39aee165a35dc3b903ca104c1a087aa8d5f3f8c35246a785ee27e2352c62f174627c227bcbd10dae05fa1f7c9f7171a295a18bcbd3065e2f442c7831706460fbc5d643c194820f021bdc55d09ed0c5e2588bd30bc219041978bd1139e0af40bf833b03ca0c5c1bd83ee8cf7061c1ac80590f6917ce5e883590b2a2c843dd8f4d158211b44fa862b114516864c289628b2f38d46f4811f1c7a08ac2cb42f7858a073206bcbcb0e26035c17b45979c6a176444c4567812e1dda14ec29d0be5155635083b68a6f2a3c20f45138eda2b02288c1870582055c2b681c50a21079e71a81bf1c7a08ac19c889913ea079c50144718c4611c2288c2c102ae173c10284bd0e3224145c281550b2e13d2238c4b70aa9016e02d84710c4a2f5a0eac58d1fc60752238cbd517a22f3c2ca8efd0cf238d422481ef0f522f0c3488f130d2e2f2c5e6805b0c521b147398b0314262d3c2ec83cf0a223e3c23890030c4a18bc71e8dfb1fa616347f181d5158222641508de90d823d34590869f0cb61ab4359820b0b4214dc7fd8a1f12ee3d8c39e41d59f1e16543dd869f0cb61ab40ea451197aa016c2388625179603bc5e6447180b618a480186250c5e3bf433c8e35089207bc3d48bc30d222f445e785951e261a5c5e68e3d1bf63f4c5e58bd31e9e106c2388f8f1ec60f3c3608de90bb20a84598841d14262c847f1883f1eae2b0444c8e730e261b92238cbcf17a63bf46b086791c6a11240f787a917861a445e885951e261a5c7a7841b00b618a480186250c5e2f2c5e688231c7a37ec7f186c11bd217641508b31083a284c59084710d8639ca238cbd3179e1b046f482a1079e3d3c7e98e3511322b047ab8f630d463db436f82930d5a1acc10585a10a6e3fec50f88e30cbe18cc1ed8d7688cb1bd422dcfe3102d11260f78680807b0f2401e44258a26315c28843c19e0a1cf478d897715ea2b9c35741d58d66082c7b1872e80b72f4402d83c103a90f5e102840087832f3c197878b068e0df6236808c853b1f9414e4347864e2f3c45c84190aba159a14ec6a30fc61f4c3b2873c83b7121c22f41d5979e076c02d8bd117ae10640ea81a3034a0bc20edcbcb17a2016c5e98bcd03b62f3c10287710b9e12bc2c1835b0832068c0d28bd505e215d4596831b0bce17b421988871286112422d845d0826121c23887ab073a0d040f583c706fa09e44a680850485076e33c8e3503de1ea45e186810bb237ec5e58bd100b6157c6f482a11c7a2cc420e829b1e9a2f4c5e686c51ce6226434a841b03b629041e78f4d17a63f4c7c78bd51ec6163434e873d052625dc37a8ac11eae3db44a08fd70e5615120edcbd501df2004077844881af2efc542405b81ae2f5c10284011796035c7b18bd1179e16546b086791c6a07bc3d481db1ce6052c5e18b031dfa1e045ea8f1314262d3c71e81a91c923944383876d1e0a2b043f286a317ae08142dc8bcd104635dc8018fd31bf62f4c7a6858d1eae1cf47b682930bb22cfc1e0829d0cbe016c4f5863284b70b1440641db81ae076c5eb83e717ae173c10284dc83b738d43d48e3d03b639247288bcb17aa2f4c38b858d1e9a19e40f78bc30d023bf43488bd1179e165449c80d717ae173c8018fd3179a1c1c37b87131e260f3c258825d0a621a5c7b18a1308362c847f186a71f1e27841028a91167a2ffc4458bba83b7035c0d4c34717ad035e5ea825b179a10cc37b894317962e345e88bcf07ae173c25880d7174627dc548871508922f4c197846d11ea2d444c284e707ce0d6445840d787ae12c45e582050b9e358433c8e3503de1ea45e18e3d04b63924728870704ba3c4c77e8a130d020a6c5588bd1179e16545a78bcd104637ec43a8d7720063f4c7c783591ec617643628e7311322b0478287e501ae19e471a81ef0f522f0c71e825b1c923944383825d17962f547898efd142637ec43a8bd10bb22f343628e7311323c1456087e51ec63e3c340829b15622f3c2ca8b4f20063f4c2c6869d0cb61cf44bb81a90b1a3d8c5e78efd079e3f4c3608f4d1fc6099a0d4cde9158618cc7ac842481af1a8c5e98f4f0b5e1aec32d84650cf63d5c2b285691bd2121c06b8f6d14061b7c0d481db12ee3f5c4bf4449974601cc3cb4433912230b21ebcd610cf238d40f787a9178638f412d8e491ca21c1c12e8bcb17aa3c4c77e8a130d020a6c5588bd1179e16545a78bcd104635dc1e790031bf60f5c082880117a6))))) (q (q (q (ReplayFast.packedGroup 6 0x16c5e8858f00a22f3c1ac82670126019c2598bcd082e12bc26584a1076e1a8402c86d3032a27945e586c50dee2e343d5890712ae0e742df84ff16c628dc5068a070a8e24d44a382d7068a0d3c3998aff0d0e05b4557406780a227941bd8413179a019c1a087aa83a3225c1ab40679bd2358471a8bcb17a20dec5e688231aee0ce42468f6300b601445e782670126163433c81ef023e2f0c2ca8f130892109c7c781d10c2e112c21e825d078609f40e48b3912060a6c5588b4f05763d342f08641057a019c46342bb9fa6163c5d390030b2a0f3c77e83c084bb2f4402d837b0b1e104c1db86a103ab2f345e58943073907462138f8f1bd2358471a8bcb17a22f344118d7706723d8c02d858f179e2e9c801805104ce024c2c6867903de047c5e18595079e3c4c7e9844903a20f241e188a303922ce4481829b15622d3c34e81d5082e3f8c193876283ab2f445e785951ac219e471a81ef1bd2047c5e1844917960dec5e688231aee0ce40e883c90786228c59c829b15623c4c0e48903169e109c02d858f171a12342438413174e400c0288267012627941e78fd30d8a1bdc73985bf0c3a0aec162825b023a09e42eb88cd0bd6392429d85fb0ffe07520e8c4271f1e016c5e8858f1bd2358471a8bcb179a208c6bb83391ec62f3c5d3900300a21634347867903de047c5e183cf1fa60edc02c83811e9a07440fc8e491fc61b1429d8e7304ba1db40a5841483a32f4402d858f076e0dec246848708262f2c3508bcd0d8a0e742df8a1905760b140e8811d0a2d0e061ac8380884f016c5e68bcb00a22f3c04980ee86f7016c5e8858f179e2e9c8018bcb00a2099c04983591ac219e471a81ef1bd2047c5e18595079e3c4c7e98449179a208c1bd833b0706228c0778d770672072459c890305362ac45a78ac103a9105e1038767031e2e3454343eb9f1e2f2c41190031ac219e40f78de9023e2f0c5e885951e26112402c8d77062e0ce40e48f4d1672240c520829b15622d3c34f873d0cb625dc37a845a8707006400d8b8e86f72f2c02d8051179e099c0498bcd10463d8c5e8858f174e400c2c6868f06b2358433c8e3503de37a408f8bc30b2a0f3c7898fd3089201341df83b51aee0f0c02c833911462ce414d8ab10392240c5a7869d01de3e3c32d83171e9a290439e897708c90c5e16f846085ef3e3c20f8f4d05ed07266f48d611796208c19c89f50d8a39ca049c9e50d1e024c31282050962173c4f28bd10d1e163c3508059179a0bc42ba881b0bda179c36285bf05760b1412d83170826121c1ce894d130604740e48a18862f2f441ac856f11ce0cd2049cbcd062e104c04983410f55024e5e8868f13ca081425885cf0c822f3418b848d090e104c312858f171a0edc1e382bd01261b1437b85bf0c3a0aec162825b044e29f408e88cc862f2f4431283590b1e0ed419f8341067a2e3430d856f0b5a0fcc1c18bc484cf01444f28bd100b6163c1338bcd062e104c20b83eb095e400c5e88bcf174618bc1ac805b00b21b4c11a8f4d06f50fae2138417095e400c2598bd1179e016c2ca8f131ac219e471a81ef1bd2047c5d28e7302961a5c5e18b03179601441338bcd104635dc2cb8903169e2e8c7c7862f06b20f3c1e483c311463bf45608f05168e1f9431986e30bf63d5c29d8f4d07d63922213c3b706821eaa20bcbd1179e016c18b84131ac237a45d28e73179601441338bcd104635dc2cb89e50b1e105c02d8bd10b1e2f3c5d390030d1e099c5d1862f06b201641bd83811e99105e20b8bd10b1e2e9c80185951e2619e471a81ef023e2e94739814b0d2e2f0c5818903169e2e8c7c7862f06b20f3c1e483c311463bf45608f05168e1f9431986e30bf63d5c29d8f4d1c920c9c1f54417876e0d043d543eb846a07e44e94381864e08d40bd437b979a01442c68bd1179e16547898d610cf238d40f78de9023e2e94739814b0d2e2f0c5818bcb104635dc2cb8903169e3d8c34e8339079e3f4c163873d1fc61a9218bcbd1179e16547898d610cf238d40f78de9023e2e94739814b0d2e2f0c5818bcb00a216341338bcd104635dc2cb8903169e0ce45d1862f06b20f3c7e98317095e400c20f8f631e9a1a74163873d1fc61a9218bcbd1179e16547898d610cf238d40f78de9023e2e94739814b0d2e2f0c5818bcb00b601441338bcd104635dc2cb8903169e0ce45d18f8f0c5e0d642c783cf174e400c18b805b17a2163c5e78ba720061a3c3178ba30ade16547898d610cf238d40f78de9023e2e94739814b0d2e2f0c5818bcb00a216341338bcd104635dc2cb8903169e0ce41e78fd300b20b7c7b18f4d0d3a0b1c39e8fe30d490c5e19f83c908be107c1c08f4d158217cc551426797a2016c5e78ba50c5e0d645d1834b1e9a2f340288d610cf238d40f78de9023e39cc0a58bc3160635dc5e588230b2e3d8c23890031f1e16341e78fd31dfa3f8c133425b8576096a049c2050962173c27a89050a3a147c4a6408d8d522f52028c05b17a2163c0498051179e0f2418b8bd3065e11b4046889706af1a3c024431797a20cf41ab81e4842327a45eb41e786de18a420f409397a6016c5e7832f03ce2f5c258846d17ce0234049821083cf2f345e586c503cd08465e88359065e17842c78641111205fc27b814f00b2084217bcefd0781079e6b086791c6a07bc5e98bcf0d82) (q (ReplayFast.packedGroup 6 0x241c15d87ab033e18745b388b302da0de458e83ab13b230844d587cd077900f612b8bcf17a22f4c0e08bcb179a021c5eb805115560d642368bd50ff6297c59182671e9e2f3c5e885951e2635846bb8bcb179a208c0b286790e0639cc0438e3502961a5c20d8bd317862c0c5ea82571dfa284c5908187200638f47248e5103823d8c7c7835908da3f8c01e8bcf17a219ec02d403d8e0e144c7ab81c51eda09244a0832f007a15b45228abf129609f2133c267053b104c54484631322241c5b08b6715a6288213ec6930539095e5ea8bd7171a2f3c5e88bd303822f2c043805104ae099c20981e684cf2c443fd8bcd0dee250c5eb8b8d08662aac1ce86930d320dd436887ab033e18740b68379075621146108137826e100a12bc62906ae095c1658991088507065e5808700a22f540e08bcd17ae2a44004871513ee2aac4a186f7020a241c36886030f222d8407a899d0f1e21dc4a441c1810e01440e08bcb17ae2f541a281c98ff62f3438a8a9113ee2e344a186350a6203bc582813883832f545e68bd7152200245e5871513ee2aac2198b8d12861bdc08289070576180c3c88b61040e22544c2878f0c6e29c443b84b9074e139c12b8a9e80b72f4c193868f00b5021e5eb8bcd17962f542028bd11ac219e46bb882302ca1c0c3408f4f17a639cc5e7832f0bb209f46fd891f0afe2c0c14d8ab1083607040438bd717aa2f4c5e78b8d0a4e1b02043cde907be29040438bd717aa21fc1a440879fa6021c8018ac11eae0cd41bd8f8e810f2f4c1938bcf06b211b4314855d095e10644a581a3034a221c16f8087046a27dc3f08a1b095a089415e85e50bed07067a78d610cf235dc5e58bcd10460594381827d123e15fc3408e7316060a6c558841b1bf617645eb8bd5080a2f445e98fe3179e39244358b8d14822b0429381871eae3f4c0e2829303922f5c5c685271fa621fc1ac846d0ada1ad42af81c120060ec419a81151f1d07266f485810c660dec7c7833512ee0724133900286f70414141427d97ae2f345e58bd5080a2f3c5e88bd3064e1a3c02c817b031e089413e435d90c221942e8416582ca1ea21abc35b0ac50d160fc8256866b3f8c1e787ce85ef1f6c21a42bb97ae0aec3054249879e092216ecbd7061a1702162c971088d0aee6518606855f0f941b6429d8f1a1994554424992ee0a9c58b86dd0c5e092212bc62904ad0a0e5eb82250311099e50f826684fb2f5c43f8b8d0dee250c2e0860510161f6c43d889d11bd096e5098f0504b5099e7f183cf0d5a151212ec9ef05dd096e78d829c82f31c145e8417382f205cc22342458fb21fb20eac6ef11ca243a0e4c66114fd071659a86de830f3d8c351411f91e21df2077cbcd15221bea066c3ef17a9024e3508134811b0dbc3f340858c4a2cb2033ca11069d016e0bd805997a60cbc1be405180b601445e78067179a2f5c25885cf17a2163c347820506b230cc108862507aa206c2f683f307e20bc45e28bd50dee225c02c8085082619241a083b7078e0dfc12d838505720b743d34085876a0ee4281837f070a13ea033cbd500b62f3c0338bcb00a2055c2b682c1030e07141ae8bcd17a219ec04680850abe400c41186c11e9a358433c8e3503de047c2098487091a35dc0b28e35178638f44f28bd10b2a163c78980930f561b142a382e505ba0d0473982af073a39240a58b030c2e1a847288697076e106c1e383cd078e03bc7c786f712ae16541e78fd30d8a39cc15789f50c2e113c15d811d04f2175c46684cb0199047e02d8bcb179e2f4403382c1030e055c2b681c506ba01445e6867b011a021404982e51c9238d46b088231aee059471e8e510cf207bc5e182dd05da03bc7c78f630b1a157c80183590d823d342ca8f131fa61b14739814b16061a5c20d869d0cb607241e283c3114627d4520873d12ee047c33b41c980b6076419f411f8c2e0f8a049c6c5056d02363b384f3063617944c8808c810b0b04424406797aa2f3c5e88d610cf238d40f78de9023e2f0c2ca8051079e3c4c02d8fd308922f2c133809300ce132c2579003179a208c12e861f0c2e07541e1827d01de3e3c04284131aee0ce40e48b3912060a6c5588b4f057502165e5805b17a201445e7826701262f3412e81d501de3d8c30b83c30c3e09f403384b30d1e12bc62b84cb0b1a0d642c783cf1fa638d41f583b50682142c5e88279078a0f1c20b89e50d8a2e3448384470bca2334141825b048a167415b8155112e02145c742bb9ec616344f286f7120e255c5078f4d1dfa0f020eac05117a2016c5e6858f0576104c4f28bd10f5607541a0855485772f2c02d8051179e2f441338093179a019c2c7835901de3d8c34784af0b1a0f3c7e98e3507060ee419a8c1507d509765e58051179e2f44133805b0126019c5e684af2006132c2c689e506b20f3c7e98e3504ba0f241e188a301de1bdc4838d771f1e3d8c5e588231ac219e40f78de9023e2f0c5e885951e26112419c81c91672240c14d8ab1169e0bdc2098957141e3d3477e83c084bb01445e689e504ba0d0415d84130f550aee033825d1fc62f4419d8bcb00b6163c0288bcf06b23d8c5e68823095e400c34780930b1a358433c8e3503de37a408f8bc30b2a0f3c7898fd308920e0c1dc88a301de01647c783811aee3d3419c81c91672240c520829b15622d3c40a425d9796) (ReplayFast.packedGroup 6 0x193441484a70d72025c3a2865d047e097c14c802e876f2c443fd8bd3131e051c3d6818112ce0eda1b2c873083906ce5e5891d17a6001c10283f5179a250c29886f70f222c443fd8bcf17a20d641c2818f0d321a1c09382f1085a265454d8827074a2a143d9836511b6025c2f28b7716f608fc160878682bf248c0af4147931e06043e684b10b9e14e456b8bff028d061e0038bd304220fd45e68bcb17aa0fc41f989430a621bdc3c88b110ff62f3c5e88359070a03bc2a5823518521134102878f0d420cfc1e581b31752061a0d9cb1f07722ddc5bd8b1907ba2c7458581b31576087a1dcc23517a629e45888507131e236c49487ad127a2c740d943b78f9a2c4438b891d1402270c41843b1870a001c10285b887572f4c07f8101177e2a140bb43a785c60b821c6cf6d0d5a2cfc4d443838d621cd21bdc37b16421cf44bb82a715a22b3c7b68941162e1ac41ba838304ed0e163128006848315b428c8240870718041e7804483db38d40f6859687031ab439e837512ee09dc50f80450c0109f6344827c86ff004400a850c84a3162c174825086fb003429541e18cf207843d440459ff6256a021c04500850dee783879286f3400c2d24375a0061ada1b9d0030d650da6801867286ab2d3c35143518d361a8a1a3c41b0d450d165a7869c845b08b42bf433595ca15fa186cb71172102d605a8bca84932a1c5eb41ed849207b217bcaaf17ad0b2e24a865085772b345eb429d91822f3214bc86f146108d65cf8234841f083c4b7400995360022133cb130ce9096e5be8bce84af03cc1b9424982ca19fa120c32f163629aa06ac0d5125d08d6591860c83b7278450a41c197a62dfc51441b79fc63f647f38ffd08fa0ffa0c3c8050e2e2cf449d888b133505de2d98bd282bf0bdc0be41518ee22aac5b68ba511a1024e5e982ef16fe263c3a4864e800f2f5c0038ba5012601440038bd517962f345eb8bdd13fe27f436a409397aa001c0498bca826b2e0c5eb409397ae2e9448d84750e36226c16e4087931e22a2003c00717a1019e194835480b30d6423481da807b221c20c400797aa0164003895f00a1001e5e68bd700b22db45ea8b8d13ca186444a8891040e021c01e8bcb00ce001c38885050299001e033894317aa1bdc3fd8b1117ae01645b68b8d13ca186444a8891007a2e745cc8bcf06b22f2c3c88531000e250c29886f70f2222544488b6d13ca2e342c8858312021424177844702da05f434c8855026a0d441ee8177115a06da003c093000e2f5402c8bcf17962f5c5b68b8d13ca1864448889512be019c04387fb128614c437b820706b200f431780930bc205445768901050e104c20f415192861bdc3fd8b11171a2f3c5e5840902fa1b241a0897103021eb40d087b30f9a07ac61087b7057a09040a34007931e06043d987cd0d321edc003893c829b259c4a187fb173a2e645b689e50c5e2f2c0a689430dee1fec5e7835913ca2e345e5841f14ee104c3468957033e0e741ae8693080630820a6c98f0e1628f41ae813703021a4c42a839d15da26ba09bc9430ff62c443e689010f6e23fc003c15f000d019e5e58bd500b22f5c5b68b8d13ca186444886f70ff6081c5e7808706b200f431780670a0a21244b382d705822a7c28782ef0a6e1c2a033cbd717aa00f402c89e516da2e3430c89431796224444a858f0dee1fec5888b9d17322f3c1ac80930f2214c409b805917aa2f5c5b68b8d13ca186401e80870dee081c0334137931e1eb40c087d90f9a3084433814706d21edc2448699163a2172033c62f179e0d645e683270d1e212411a841f05ae2f14209865d12ae28240334093979a03fc08088370bfe1a3449588ab0125021e5eb8ba3007901665eb803d0c5e39cc5ea8bcf1ac219e45e58bd31e9e021c0288ba31f1e0d642368f63179a35dc41181650e061a044a18f13029a2f545eb803d0c5e2f3c0438ba317a60d645e680510dee11b4652887f171a0c3409b895d17a60c9c02c88a1112e2684207414d9bf6247c2bf8b0305362ac420d818712ba07045e78359064e2f2c2b683b1029a08d420f838106ce104c0a841c19bd217641ef83cf1fa62f4c5ea8fe3179e016477e83472006096a0c3c62f1322117209bc99113460702043ce731ac219e40438e3503de35dc5e58bcd104605945e18b0302962f5437b8bd3179e11b41ac8f4f17ae2e3401e862f1fc62e645ce8ba31f1e3d8c0c38de90b2e1a5420d89430bb21fec52086a308ba08d420f899107ca104c30e819f073a1a4c35f873d12ee0a9c12487fb112e20f4423840f18420b9409b42499bf61cec3ff8f571eda2ab480188870831079e20987fb179a250c37b8b8d0f222efc1438297154d07064a1899106ea118c34c842c830f00f45eb8ba3179a2f4c5e7846d06b218bc5ea8bcb1286117411a841f14ee0f94209820106ce1d9c0a8c39d0d4214d2043cbd717aa2dbc5e98bcf08da0d6401e862f174625744c8845c807b021c01e8bd700a22f544f287ea810f00f44af8bd480b70e34322403d830e00f45e78bd117a607045e5808700a20d642368bd500b600f45e7808702a1016e5eb8aab14be2c8c3fd8bcd053a016a0a8cbd106b22f4c2b68150830f2f2c043803d17a62f441a28bd500a2070402d841303cd016e5eb86ab179a1bdc4a18b8d16221fec5558009073a1a4c34c83750da2))) (q (ReplayFast.packedGroup 6 0x5cc385404b97a600bc00380d70c422f542608bcf17962f441ab87fb179a2db4555803712861b1402586ab0ee2263c5c6836300d60fcc1f8888706c22a7c287809280d72f2c5e68bd316da2aac01b806b0d56250c5c686f708b22f3c240856f0826079c3d5861d073a1c4428281370d2605aa04ec7ad164e0602025c0070c4213045e78bd106ae1fec102858317962f4c5b68771131e0d8c5e6819d056a02742d482ad06c207640eb8a9f0a1e1aec025817707322a1204ec0070c4202741028bcf098216145fa85590ac20d8c22e8059131a29f42e14143943e3db4022894106d21dfc13b8ff906f1035e5e6894317a22f4c0178b6d000e1dc45e78bcb06b2050c43f86db0f922f5437b8b8d131e098406b81478e1206043ec88de82872f2c5e6802f17a62db45558bd5006e001c3b8898f02a20024102814317a2250c22c814718e61c443558b110ff601ac282814d12ce2b242738a5f0e1605b447f835d0f5624943298773115a216a0a3cbcb17a600bc5b680070ee22f544c78625179e2f441ac8bcd128614c41d58181028e2f2c5e9802f16da001c3b8898f17a218945e68943179e0d6429883ab03022aac01b8151040a11641608353031a204c0c882f104ae12042b7842d0d3205f44b385670935051e54f8b110ff6319455c4143800e08145e58bd3005e2db43b88bcf17a22f544c78b8d02a218941ac8bcd128616fc16b82c1153e1aac58887fb1526024a06bc6930a620e742828413075e0702049c18105de0eac41b870f0a0101ae5cc83d2806f2e8c38a8a79119e18f2017c007070a0f5c1c28bd1005e001c2608bcf006e2f345e58bd302ea0e145e8802f000e13045e7835717962c445ea806b124e1f44049834c80d72f2c1c28037000e00bc2608bd317a22f3c1ab8bd51e2617642c68f63040a0f547a68d610cf22f344118d7702ca1c0c6f4822d04563e3c2ca86811fc638d419c841d05362ac4453806b0e2639cc02c81ed14821cf44bb82a701ae08141ad84c1033a1ee404e814681af37ec39d8ad1159e3db44a08b170d6206dc33186330cbd01ae5e98385006e001c01784c117a22f3c1ab8bcb17aa16347a68f631ac219e45e688231aee05943818de9045a1a042ec8e35067208ac20e829b1562229c789806b1bf6092c520873d1f1e25dc15385951fc6061c1c28bd1005e001c2608bcf06ae1fec5e58bcd128600dc5e98bd50a620814588835b0e2e2f7c06b82ef0302050c1fa81b3131e12ec2f2815f17fe0b120a1cbcb17a61c5c3fd8bcd0dee2f3c14f856f131e104c4f181270285061e739873b15a22b3c7b68941162e1ac40db86630c66197a0bac05108321b6c49381a3034a2f54178847906360d3c5458bf1042e1a1c344881b0bca1fb43ed87d9074d024e3448687124e2f4c3e48a9f05c6024a0a3c2b50955050e25d815e80d700bc2ad8bd0806f001c01b838507ad00de5e58bcd12861c545ea86f70f222a441c28bd1005e001c2608bcf17a6278401b838517a200bc00384c1179e0d5c5888bd517a627845e58bcd0e2a30a435089430a622a4437b835b0b060ec43fd83f307e211344438361076a05d41a08a8c806f014420c8037034a0c6c10d806a813f3d8c1a8402f800e00bc1c283d6813b0bb42f68049891a30c2017c385179e2f442ca8d610cf22f2c5e688231aee0594381868117a63d340178fd317aa16347898efd1ec6021c3488697114e027438987151ce62de4024409d97a62f542c68bcd1796001c1088f631e9a3c4c5e78bd10b2a00bc0288efd1ac219e44118d7702ca1c0c34080870d221a5c45383f506b21bdc36d8fd312860e143c88531006e01245908a13040a2c0c73988790962173c29c864b17fe1bf417385db05de228455240878a7228d201bc00717a60fd45e68bcb07e20fcc49387fb0dee1b6c4a18bcf14f22a442a5823504ce0eb43c7892909722c745868205120208c40a1803680d72f344a185b717b20bd41228bc080930f3c7f18f8f0cb63d8c1c0402f97a60e145e6800717962f543fd8b11005e1c4c102821107e60fc41fa8b1f00922dfc3e88261131e2712024cbd317aa16345e88385005e3d8c7a68d610cf22f2c5e688231aee05943818713000e081410883f107e62c7c6f4822d0d0239cc581829b1562229c11587151f1e1fec2ec8f13179e16547f18e350b2e0dec1ed8dfb112e274c2df83611c92143c14b85fb1cba2b2c11383a5009100be5888bd317961fec5e68bd50dee250c1c280070a6208441fa8205005e2dfc1d9892704c2263c3d68c070d0e070c25d8967028d00be0178e73030e3e3c5e68bcb17a62f5400382111ec60fc41f989430a621764789858d1e9a0e145e78bd10b2a358433c88231aee05943818fe31c6a2f0c0a58b030d2e229c0358007042200bc10282c114f501ae6f4859704560dec1ed8dfb0a7207447248acb052e17ea017c00717a608441fa8bcb179a250c5ea8531123a00bc36d8b7f0fa2021a017cbcb179a250c5ea8531179e2f445e98359070a035c0c38059123a1c5c003820504220fd41f883f30dee1e4458887fb036612ec1db815f0bca2ddc6478b7b005e001c1b3891505822f3c00382d3040a12c429c864b0eee19642b683d50bda01ac04e80a504f2027c2cd811d17c20aac2cf81cf05f100be5ef82ef030208544b884131536114454283dd17fe) (q (ReplayFast.packedGroup 6 0x22c5e7410f979e11cc01f8359148503e65d1827c813b01245e88bcf08e600fc5e78bd512be05ac5e9408791f22162036c5b514f5012e453809c8093012407c820517ad012607c8bd7179e2f447b1804b03422f5445f84d900da2c4424980bf0a7a14942588a1d1e9a3bf4019859506b23c4c34b88a70b5e37ec6f481f1183e08ec0438fe31fa60f3c3fd81a9168a39cc5818a1316421cf414980490d5a151c48086fd15ba21f41ba82770c02011450f89771f1e0f3c2c685931bf637a40f88c1f047635dc04980871606284c590873d05261ab41ba82770c02011450f8b3f1eda2b3c3ce89f502ea06a4724404981f22f5c2588bcf031a2f441ac847300961fec4ef8a9900820ff41e383c505660afc53e85bb00920a4207cc04b17aa061c5e6406d979e0d6423987cb10be06843fd81d70462087c02082d712220ff2025c22b1f1e2f5410d8bd30b1a257c7a6806d1fc6164c7b18bd1017e37ec6f481f1183e08ec2ec8bcf1dfa11cc2ca8359144e00cc22f8d7707ea104c59d8335079e012c7e980f9021e086c5e9822b17a22f3c5ea895f06b2289c1fa847308be104c07c81a8821f39240ba8b390f02229c32d86ad06ea09dc3008045143e25dc39e8b2114263c4a07ccbd5179a1bdc4a18b8d0012255c346819f05de28dc51d86930222178c335873080972f5410d8bd312be2f3c1158bd106b2289c1fa847308be104c25883cf017e37ec6f481f1183e08ec2ec8d7716760cd45e686f7128616f42ca8efd1f1e3d340368fe30b261fec58887d116fe2e0417789570c3a012c40d8bcf031a084c151810f17fd012e72481751672012c73980f9098e049c0c082150385012e5ea858d1ec600cc3c088a713ea270439e804b12823db4567879d1e2508ae5e68bcf1dfa00cc5e8859517aa086c5e9858d12be3d340368fe30b263d8c05f8dfb1bd207c460f823b0ff6098c7398f130d2e229c1e7822b17aa086c0368bd316fe1f44588857115221bdc4a189e10ff604145c0826f12c908ae7e9822b0ae22f545d180cd12a60bbc4cf872703b908ae0438b0314262c8439e82930d5a0dd413b8601008a287c59f8f6d159e1e7410289f5045639246bb817484572f3c0c682510dce0ab210dc46f17aa2f4405f87fb179e0d641178bd1179e0d64237806d17aa086c1f387df179a041420989550962173419786550fda1f6c1f687db17aa2f3437b8943020a08d43fd82870c36295c536872314de05f40b88afd09ce2c744228b13045622c2117ca81083e22f45eb895f08262f344ae8b8d065e250c37b800916d62d9430e82450d26089c2f18b1d045d09165ea847b108108ae2f182ef0f36154210dcbcd17ae2f545e8862703122ad455b8b8d12861bdc54887d5050d01b65e8836f17aa2f3c036824517aa2f3c5e8822b055e2f345e9826717aa278405f823517a201b426087fb12861bdc5488419034a068c178831b04362f6452b86350d1a0bbc1ae869302220bac3984245944e0fcc1f88244855f2f445ea83d700d908ae5e7806d04562a045d184bf179a0414570857112a508ae5e9836f045609140068013032a0bcc049406d88e62f5c4af887f0c4e2f4c3df832f055e17945b7831500da0fa401e42ad8be212c42dd82a3179e0d64239880d10a22924470851d09be139438e410f979e0d643fd84e909da043c14c871d008222d4373427d952209f214ccbcf0aca0f4214bc90d179e0d6445f81c9138e16441f0819884ff0afc519427d8e2a244a130cfe31fa60f3c130426f97a60bbc52e82e115b61b6440c4261943e26e212ecb4d17ad061e5c6887f0dee061a12bc75f074503e63e8891901f10916311803c848325b424f8a2e84671e544b9422d8f320c12115c63b064a183a0e0c8a7138204de32d873d12ee030e7f183cf0185027e59081c0806f1f0c04f8037026d07ce6f4826e831b12142b486110b91022e1918bcd007e0b2423f818d03220d9c167808b03e608cc072422790c627ba10bc129033107b6249819883cf250c480825c83af1f2c4db41d1967605ca0e7c1590699070604f8acf038107264868bb88383071409b41b784fe2f820d9cbcd185210cc3ea4187820603fc07d8943028d05e65c6863482eb20446fd8de90bb22cec562400b8476002a0b9c873150620743b6404b92ee2c5c02540378e7a07142c6803682d70cbc2b6838b0d69057e39e8136829b1d74464409d8cb602720a1c7fb04fa2a4c2498394826f196c4bb80c281af14fc31840c3943e1bd41b980451359027639e86ad12ee0dcc50f8045110501ae7c789771ec6050a028cb110139012e1538382806f3d3c567402f8b1a3bf44e08f130e7a1e741498acf0719001e00384b1179e2f441ac80070c4a00dc02583e708da00bc5e68bcb128601445e7804b000e2f4431283e708da1c140178bd1000e00dc02583e7179e11b45e58bd504820722028c051018617341978421181a21fc5ea8757124e1fec4588a9308f603340bc4037800e012c1f38bcf08da00bc5e68bcb00d62dc43128bd117aa1c1422c8ba317fa00da035c02f17962f340258007179e01445b68aab0c4a2f441ac8bd5006e0d2a025cbcb17a6012c02886db005e2dc443f8007179a1dc45e7862512862f441ac8bd50dee2e34130806b028e1e3434985e308262a14493897880d72f4c51c806a81272e8c082895280d7) (ReplayFast.packedGroup 6 0x2f42062c693044e218c5e8885b0b221f7419d84a30b8d01ee184846701ce029433e87c7023e061417c830105f604cc145828901a203a455e802701c1013e2e789bb06120294239867d0ff61f1c5e6823f00f6013c06f80b505a2215c0ac807502fe069c00281af035604cc14680bd10be218c3cc80e9023e04c414480c50bde119a05ec82b17a2124c05cc3590331010e00380490c4a0c2433e87c7007a08141618bcd07ce174c4c9846f149e02545268075014a010c00380490c4a0c2410282c3149e029404a846f07ce01bc5e680bd0e2a29e45e7840117462f441ac8bd50fbe18f40738487065e2a540e680d48087104406d804f1266009c0da817f034e00140d781ab0266010c146832908462ed406580b902620dfc3cf8be5023e08341268288817b001c3128a8117a101be0038c39179d00f60038049040a0b0c0a4803d17a60f9c2e9846f149e02545268411020201bc05e4085979a1bdc0428127070d02165e686f7024e2e5a01ecbd517a2189401e8419179d00f607d803d05de12dc3128205122e2f441b78bcd034606941788a9d05e2173c1028bcd0c4a1bdc181403d8c4a001c0248bd10ab612dc0c9820505862f340e180850c4a2f4425b8205179a04f41f883f3007a2f3a042c7c7034606941788085027610cc3ab87d911ba1ecc44a88f10d3205f42ce80010d1507ce4478756827b173c09d87750f62206c4478a748233282c2f28a510cad03ee07d855b17a103ee3fd8bcd0d26064c0f9820b0c4a07d44318193179a1a4c175821310b6001c0a480fb01fa07cc3b581190f322e04414813d11fa1f1c0d181a505e22f3c2398bf3061630ac3ea4213979a07cc34983bb17a9082e2f186f717a907d62af8bd083e72f543128413179a001c54885f5179d077e3e0811111fa21b20c9c007179a18940ed41498c4a05241f983f1110e2f4420c8bce82932f4425b80070c4a09745e681490d8a064a0a4c625000e077c5ea836f179a1bdc0f984b704ba189c10287751036070c0ed81f50e2a2a442a582870e96052448041f58c4a001c5f98bce83e71d043a7840d0a9628920efc209179d076e2a3893f0611075e5e983ab177e076a0eac6250b96074623b81b88387204c3fb87c680f3128c3c187dd00f221642c88bb88363206c5c6864a80fb01f40aa84f483172aac5d188cf0c5900a615e8889067e01d401482f083132f5c0b988f6830f2f5c0b9852e82eb2f344a18bcd17aa0124161809502aa17844e5823d040e07e40ba4181979a1bdc08b810702221a4c31f839d0459026e04d851682ef0124003417585022d520b9cb8d17a905ae5c68bd482bf2f0c4b5415d979e3bf42ca80330d2d054e3b388cb02f5051e0df8dfb0bb207420a1c01917a20af401d847303be0cfa09bcd77179a38d40b989f5115e04d65af8bbc825b080436341159c6a048c0f78811178637ec6f485d916760d92086cba50cdd028e34186810b2638d40f740a18b9e028a03ec07d014104065e9846f096903fe07f810102ed02fe6fd81f281330f3c04c409f967e3d8c7b6409d914e057a04cc6ad143e0dd402280918c0201b613b862f0415016e45d86ea80930124312805b12be2f5202dc05b179901a64538b21026d016e02d8bd3021a2f4202dcbd5009218945eb805b1ce626f4392862f03160b7202dc3cf017e37ec6f481f1183e08ec024862517ae2f4c5e7832f0ff617647a781f508e63bf47f186290c5e2f54004805b01f603f44ea869310c621a45e8835900d2358c150833510fe250c5818349044e216c78987811fa62c743ed8a1300da1bdc5eb887f152227dc0c48115026a2ad45b582330f1101b67c7809f0f3a0f7c6bb4069924e050a02dc0490c4a2f5c0c385df17a20124317862517ae21fc1a48fd317a62f3c1978595017e37ec6f481f1183e08ec2ec8f4f03ea11cc77e86291aee2cec19a8b030f02016c37b8bd710fe041422b89f7022a0a0c18687230bf9016e7c78f63114e196c06189770e7a2c845098f1280932f445e78359009200fc239809d00da2f5402d8091168a0f9c5e988bf07fa01a41778bcd17a20f0c04e84b106b2012401f847300da0fc41f9836717aa016c164869313e6117c1b583a107320e7c2bc815d11d901a65e88bcf06b201242b68afb0662027425882c908e601b41f38bd3007e02641fa805b103e111432685e5091601a41d787510d99024e55987990851024602482c9013a01b41f883f306ce084c15c82e9179a09fc02d8bd105b22fb4156870d00d101b65e8806d0e0a11cc5e7408b88262f3437b86fe80db01b45e9808b13c22f52045c04917a2027402d894505922f3c0348473007e0d6455981a108ce0ff45ea8b8b0106121c24683c7025a0a441894069979e01a40874083979a1ca4370406d97a20434024405b813a081402d809d00920b2453d821080b7027402482c900da2f540488bd500922f4404e808b17a62dc4164821305660ba4373862700da2f3c239803f06b2026416c825b117e0ff42b6880d17660f0c2f48afb00b617143b0808302fe28fc2668274812302445e78bd108e61c145e68571012502465e68bd517a202745e98a81097e12c402482cd10fe189c5c685cd08de0754164806d12861fb437b8179019a2d543ee8147012223a400184a302fe0cb43c18153030616ac0d8849081172a0416482b10426)))) (q (q (ReplayFast.packedGroup 6 0xb0c312828705de2424001804302b22222015c4730055013e00f8bcd17aa1bdc003804905860814047859d050a2684447843904220fc41f98bd1130e2f3a022c4b10092128c28b833b145605fc0aa87f2808712c45ea8bcd14ea1bdc2e78473005623d45dd80270e26000c24989bb139d00be003802f0e722f42017c007009208142e787ef0a222f3a00fc06f17aa16347b180070092173c0218f4d1ce638d46bb812303de19f44088bc316061f1c1028bcf00d6007c027873d1bd2051c520401f8c4a2f340038bd508e600ac5e8859500863d347398d770246012471a81ef0cfa20440a58bc316062ac47b1806f0b1a229c0288fd30526011478985cf003e00f410287fb0612151c3e38efd00ca37a40a3879d159e3db459f83cf09621bd448b8fe300c61c5401786f700e62ffc2a58989050e1d3c3a583fa80d72f441f8831a808b39cc6bb8123000e012471a81ef0cfa20440a58bc316062ac47898bd100a2173c00f80431e9a18943e3806f007a08145e78efd0b2a284c7b18b21068e01140328de8808b3f4c7b18bcf0b2a38d46bb812303de20445e18b031dfa284c5908bd50b1a1cf41498bcd028e1e745678f6d167e16347e98fe3079e1ab450f8063008a03e41b4809080cb096c0274059814a093403280ab11020be2028c01f0086001c02482050c4a1fec184854700de0b0c5888bd500d6016403a807907ea01b43a187590eb6075c1a6805115a6263a036c3f50ff603fc0288103147201b203cc00717aa01d4312806f0612151c10287fb0086007c035805900f22f3438a89e101de0144258829f131d01e65138bce80eb189400380490612081402c87c7058606ec0de8a7b03aa2f445e7847308ce039c1c782790cb1016602c8bd080db0fc41fa83f31766236c24e85e5012e1d4c3aa81cf047d01ae00f8007040a18943fd83090a8e1f1c5e686890a62218c5e887410e2a21b402c883303220bcc5e7405986b22f3a015cb151331009e5ea8b810e6d007e00f802b07e6001c02482050f8e0b0c2e78bcf08e626ec03d8bcf00560fcc1f880070f8e0b0c013807504522f92013c0070092081416185cf179e26ec0c6802b0c4a007c33e83090f8e08fc01380070092189418482050586173c5e789bb031a007c01583f107e62ecc1fa803d00de2f342d885a900b20ba413d847316222f5433e87fb0612151c0148509044e01ac56a8969155611cc588850915f228140948b4108be12941fe84130932010434687ad017901ae094811900d60ff202cc01f00de2db401585a90b62001c02486250612029410282c30b9e2f3c4dd818d17aa0fd4021803d0cfa1fec2a38bcd031601b4198896900f211cc2c88bd106b201642de88bf053206dc5dc407995f2089c5a5811f16a901b65b680970232231451c87ad17a222fc03c4027804e001c5e7818d08e6173c00f802b07e6189418487c7040a0ba4127827b00d9009e0138bd104f203643254027814a11cc2e783f300da169c06c82f905fe0184013835917a1009e23985cf07fa034401d802700be128c03f8b9517a101fe53e898309fa0cac0bf807f0b3e15ec5e8407b8fe6055403a84ef09d60bc44218027072e0af45e8407797aa1bdc52b89970c3901b632b84e909b601dc25e8027072d01ae1778041157100a62c88bd1117e072200fc0431e9a00ac7b1806f17aa16347398007009238d46bb812303de19f44088bc31606052c1f88625040a0fcc5d98de9028e1a544538d63007a2f347e9806b003e01ac00380491fa6010c7a6802b1ec601bc5ea858d1ce638d46bb812303de19f44088bc31606052c1f88625040a0fcc5d98de9028e1a54453803d00da12c4015844d08aa001c02482050f8e0b0c014406d9f1e196c036401f9df6270439e8293003e027c7f18098803f173c6fd8de91c6a051c2ec80d70e7636346c5801f0f3e04ac56585fb017e39240ff83d900f501b65ea858d1ec63f8c1e786ad06ea01b430080450856287a035c007009200ac10287c7058616c40358455089a2f3c014406b805616c400380490b9e010c7a68f6300de2f542c68e731c6a35dc33e83f10c4a08141f98bb31bd200f41618bcf137601f41ec8efd1e263e3c09181ef10222f0c581814714821cf44bb8fd302961a54453865b0f3a2b3c43883cf1fc601aa014cbd10b9e26ec03e8143005101ee0a38acf0f3a3c4a031cfd31fc60f3c035402b80562f3a027c0490fde0d9a015c0070056013c02487c7040a0b0c03185cf0fe626ec0aa807517a2001c15e8473138e2144195817b097a0cda031c007009e012410282c301121672015c04f000e11cc01e867d0f8e0b0c015835f00f6018c00380490f8e01d43f94063908617bc0d3820d035e018c05880aa80f700fc35e8366809f001c024803d040a0b0c312804f011201ec12d8bb280f7001c23982c3019601ec01d80dd00aa129203dc0070092189423982c3040a032c22e85cf13761fec06a8bcd007a001c024867d0c4a0c242a382050ff60b0c2e789bb018a0014011804f0452022423980db00f61f34258888881b7001c239862508ce104c1958005004601241618205007a013c04485cf13761fec06d80070c4a1fec1848547179a218c05e81110dee2f5206dc07b10be02f45e88041057a0e4a06ac17f0b9e01bc01e82050c4a13742588b7517aa2db40c540cb86b2) (q (ReplayFast.packedGroup 6 0x33e08487dd0986145c0678437087601842ad805e818f031c24c828511b1026e04d851a824f099413484c28183050c1f880b701660f945e98bd1179a24ec1998bd50dee04f405680011792101c20985db01b61754070819f050e1a343018821047228dc0d080c112f610c43a3816b024e1d3c0f18bd682d71ebc47587d911bd056e6f4814682870fd43e2401b8036050a0a9c41314c6117a07ccbd501f2156c3fb8939181220ec5758bcd02a324045ea802b044e01ba0a4c887184903a60748b288093012400341418092001a048c09117ad015602a8bd680df01bc5eb407580ea2f5a039c07317ad01160228bd680f301e45eb401f803e2f5a09fc5a117ad01b60368bd6827b05cc5eb410d821a2f5a02dc05b17ad04ee3168bd6819b03345eb413396aa2f5a098c43317ad00260048bd68257201c5eb412788b22f5a08cc6eb17ad042654b8bd68207102c5eb410192622f5a07fcb0f17ad03ee5d58bd681f32d645eb40f7960e2f5a07aca5117ad03be4e48bd681d322ec5eb40e38d8a2f5a070c95717ad03764248bd681b71eac5eb40d786222f5a06acab517ad03465b48bd6819722445eb40c5912a2f5a05fc9ed17ad02f65558bd681732e645eb40b5973a2f5a058cab717ad02ae0ca86f10bfa054a052c0070092080c3f740a18fe2038a04fc007148e12a410b409988e61532049cbcd13622f52048cb6d174a2aac4014055911e05cc5ea89f717aa2f343948054803f2f545e68a91036605cc1c489430d26007a03ccbd51522007a02cc049186a128a02acbcd14ea1b82013c079121218a403c8207106a309416189db034a009c02480950b3a2f440d182df0c520dbc19387df110e123402c852c804f01e41038c25001e2f5c4488bcd0faa000444380890e2a1c9c5e982c313b6151c31488350ffa01245348a6f14ca2f345eb817300aa2f5410a87ab019a1a3437b8bd1068205c43d6836f0a52079c2f28add047e05644158027016a1f6421f8586810b0ea45eb407980f205cc0078bd681071484090854c80ff1984152407b8f4a2f5a03cc00f17ae29a4537860b156e2ad43ea8bcc80ab157c5e8405380a60154072407593ca2f52039c41300df2f5437b82ef12ad01b63178ba5131501ae5d18bd680cb071c0e5851680870b0c5e980430235018e2c784c880bb124c05c8bce809f27dc5eb404582d60e243034043812a04b201ec7d909122352017c76d13ea04d429d401f97aa27dc37b8256801f173c312801f00de2f540078151035212c4312803d003e01bc5ea800f02a2001c10284dd07ea2f345e7802b0dee049c3fd81db05862ffc0178649008603d40b680451216230a022cbcd17aa1bdc0cf88f5177605143898693020e024c0ef4043979a2f5437b86ff12462eea007cbcd000e0124161803d00de007c312800f186a06a45ea82050962245c5e88ba50be2010c2e781ff100a06c45e788bf021e0a5c022802b126e222456f82250d1a00140ac8108808b17c42588bcf117e00a460089ce808718945ea8205036218945e680070092076c5ea801f0e422f44379806f13ce065400785cf040a0b0c44685fd0b3a08fc139826b04b2094c0a788df0ed21f6414384b104a226642358782801f003c5e7402f81ee305a007c043001e063c02783f307ea18940038049040a2f540d88bcd0dee00bc0ed803d003e20142e7806f058611cc0158843006a01dc324868d033e28ec3d681e716462c74258807d008a248c0b68171100a2f34485890915fe2a843018b130f7a02ea022c02f0c4a2f340038049040a2f540d8804f07ea010c00783f3108611cc03b801f100a01bc015868d0dee067c3d681e70b22076c5e885cf0586110446c8bbb11ea1f74001871313760112021c04f07e60fd41f88625000e01241028bd503622f3437b85cf003e01bc16182f1097a054c21c8097092e010c485890917a22f3c015807d06b20af4324808514aa0d040b68171148e07aa021c01f179a013c003804905860bc421c8625040a2f540d886f703b611040a287dd051e2f3c02783f50c4a001c1028bd503622f340ed802b0085013e312800700920814017803d0b9e0b0c027800d0026022410680a10b3a017405580af035a069c496805901b212c42ba404f8c4a001c1028bd503622f3437b81db003e01bc027805100c6279c390888d11e9018e027800f0c4a001c1028bd503622f3400f806f010a278c258813d01062fba028cc111539013e3128007040a2f540d88bcd03b6007c0378b330ee207cc041804f02de2f42027ca27179d00be3128007005e24b40cb819b165a2f4400382050c4a2f540d88bcd003e24ec027802f125a065c0cd82f10b9e2f3c2398705010607cc26e404f8c4a001c017892d032e066c17885cf00de08143b884dc805f173c03782050c4a00bc1fa877109b900be312820517aa06c400f8bcd17aa0b9437b8547005e234c48488fb11ae20140038049040a0b0c3128bcf08e600ac14381a111e2056c3f9859d17a2053c111808f011222fc1ac831d178900be0178bcd17aa0b9437b8547003e201400380490b9e08141618625009e12c43478051000e2f345ea862500562f3a028cbcf08e601f4021813d14ea050409f83f305e223ec484882f105a210c01a86030e96124c05d4043800e012410285cf096201f45e68bd50dee187400f880500de) (ReplayFast.packedGroup 6 0x2ea405f8188804300d45ea8f630b1a027200ccbcd006a003c5ea884d00320124003808f1812201416180a7066604f407d86f700b60e4407782850cce02a40a78203004211cc5e740218586023c06f8125081a2f443b489988033003c0038049011e008400c82c3014e0aa42ce833314562f54077c93b026503b601a8c09017a25f40c34037920600da063c58d0c85010e5ea8f630085030631782b2813f0664110857d05320b541e2873e812f07640e982b6810f0d1c4e6883881031a3c4c340718bb2092a01bc79d006d010e1a283550b1a2bc201acbd1001e2f4c0608bd3000e2f3c23f832f108202541ac8bcf17a6001c237804310a200d403880c680a7267404080e88073001c3178834805b0b0c029833f007200b406340859522024a002c0d501620012040c0f301da03da002c72d0009018e0f68b0080ab150419d86708083053c27a401d960227743eb8b08800b001c161800500aa001c5e88141117e021c02a81f918322f440038055179e050400288bf093201041ac859d101202240bf84a30342058404f8097003a17842f280bf000e201403180551752206c064853317aa0354042808105de0b845058a590c8e05341208236813f1e0c36984d5099e23ba043c1f905a902060ee8bcc80c7018c0a08bd1000e015400288bf058607e416a4063800e267c4ce80851752299c094800500aa2f442f28a730a66132c48680a7138d01065e9809503f2167200ec00500aa02040038ba9017a2f3c0a0801d100a04ac588894f133a299c4d380850bca03d40fc80ef04861e8c38f893f179900761618006800b20140a08ba917a20014265809f00aa001c25984cb0042008c00e8bd1179e0d64239832b078618e40cc829907fa2144243848d1542133c2b484d1008207f44da8a5b059500165ea804f0a422f4419d80050042008c02a8081000e2ea403184c90b22027c05e80b101aa2f3c087835908e60f0c27c854f07fa21440fb849300822c044cf8a611312021407c881b145a1e0c0b3811b0ae61eb4043882881f32f540028021004600741c8861d11121ba40ac87ad104902065e88007179e18a420c81a501f2010a00dc01b1795005600a8080806f003c01b40ab809202aa084c1e1026d041609e824880bf017c00340a181422f2a080c5f10f0a2f5a07bc13d068501f603e800681d304f409f40438092010a072caf917ad034e0fc827e819f2f540bc8bd6819317c44ba40c785860392062c13d0a510306003817517ad02de30b81d08167012409640af827a2ca2054c04912a1029e0248c3481230124138404d809238d40f78892805f0fc409e83e517a62f540008143179a1bdc02680070586024401780b9016a02bc0708a371476029c4be861905761aa40628835056615242a386990151029e5e7804d1ce6012471a8d77024607bc0598de9037e2f0c581814b1fa600bc1f8806b1f1e0f3c0488fe3000e2f345ea83e517a616347a68f631dfa1e04063804d1ce6012471a8d77024607bc0598de9037e2f0c581814b1dfa1e047e983f1027a2f545e686f7028602bc0cf802f00d63e3c1e780911fc6001c1f28bd30b1a3d347b180a7016e20d410481f90d52012c72485e513821c045db80c113e9031e0a389430ff627040a88aef0095030672e884f0ff2087400e88888167096c00340af97aa2f34003809100562f3a056c73f05a902a62f180990fb21be442d4099947228ec1778233163a044a017c00704b60fc41f28bd302861fac5e7800717aa2f34048802b1fa6013473980491c6a35dc09181ef1bd206fc5e18b0302963bf43c083cf0dee0f945e9858d07e204f47a68f630002050c4a18099106a082410381f911ea392409887d50a0a1c047c78d63005e070204ccbcd07ca2f4c0a183f1000e2f5404887fb12863f4c7b18f4d0b1a013473980491c6a35dc09181ef037e2f0c581814b0f02229c7f18001028e05444e08bd11e261cf42ca879d05262b3c3568f6d167e098450f8aeb0a8a1b444a081051f1d02460268e73009238d46bb83f117aa3d8c1f28f4d17a61634003862f0c52115c7c7813d028625845e88fd31e26048c0f78bcf1dfa096c0ae85951bd201a40df815e80bf0164338404d800e2f341f88143009a016e09e80e8809b2f345ea83f1181201342c886cf07ca2f4c199813d02861864068866d17a2163c04c805f07e20ccc026814317a2163c2ec83e517a62f544af8e351aee048c0f7881117862f346fd8681181204f404883cf1fa63f8c30c8b290dee16347a68f630d32016c07b8a0d1ac603340708f8f0ede36344578873083a0a6c558809d1482092c12d8de8813329545448bcd0b220f744eb404d87ca2f4c1f88333027a02440538bd5028602dc30c85e5176e2f3449d8c09058602b40598001013614840308413076a013435084a304be049404c8805020102663a78099179d018609e8b29066618646048bcd12762f5437b80db14aa1754070819f0d1a180c51b8a0d0e8e046408582390e9e058c4bd84310f5d017e5e6893b07e20ccc5ea80ad016602dc5e8858301821a84216825f077e013404d84a3024a0fc40638011002a049c05480af00c2156c02f40c7979a24ec1998bd50dee04f4010808f018e00842c18bcd07e204f41f28bd5015a02dc00880c9019e0f9401080ad016e004441080d3086e10ec030855b00bd))) (q (ReplayFast.packedGroup 6 0x44c07c85e5009203dc2658641058608040a78905117e2222015c13d00ea005c5e6894300d603dc06a80b10faa02145ea40259fa6050431780c280232f3c0128bd117aa04f403a8017022617946bb80611ce605640528de91dfa06fc0084025800e2f445ea8bcf00c200ac0038bcf004a3c4c5e88001006a2f542c68f63027a01d400b811301f23f4c3178fe3079e05640ca81191f1e057404e402b8fd20562012c00717a20b0c012862f00d6050c06e87e904022f3c0038151130d00965ea8001006a04f403a8017022603e47e98e491aee048c0518bcd01ee3f8c06a80b1079e0094015829b156200dc01580f2806f00847c780cd0faa281c31e402b804a2c0c7398147179d00960038017006a012471a8d77179a39240768d630812041200fc0070586025405982de802f001c07f8049040e005c41a861f179e02dc5e88359179a01d416180970b1e0564044859d04f2079419f83410826036a00bc007002e3f4c5e88bcf0b2a0d642398f1302ba3bf4000803517aa16347b180ff1ce6012471a8d77024607bc5e688110ff628d47f18b03079e284c009801f15223e3c0348f4d006e1b040ad401f800e2f344a18bd1117e2f3c1ac8bd50dee00d403a813d0c9218741a08a3f003e06843ec80f5018e271a00fc00700ea2f345ea86f7027a067c30e8bcf08e62f441ac80490002005c3fd80131e263bf407f8e731c6a35dc09181ef102228d45818a130012250c7e9859502ba00d42c68f6301960a1c03781110302045c08386931e9a18fc03480991f1e049406a87d480272f345ea800912861bdc01a8075027a18bc05c813f00ee28ec51b8012802f001c5e88bcf06b211cc5e68bd50dee03fc103803500ea0b0c09e80bd024e0494317803900da02d4060813f00ee151c51d8a371026004e0b28bcd027a1f6437c803d163a120a008cf1317a2012471a8d77024607bc7248701146a03ba006c007179e00340038bcf02aa01f424a86d304f22142006c2bd10a2000e0bd86d3008100060008003004a2f344a1801f179a01d4407822715d602ba001c007179a18a44a1813d17aa1bdc000800d0022005c0a2813306ee01d45748051000e0004006801115d2005c5e68943027a2f5437b814506ee03f40018013003e0002009c6930056004c2398bce8027001c5ea8bcd058618a44a1801701ae12bc5e980130fba04f437b814508be11744cc80e7026219241ce85e307f20d043cc82ab05fa037c17c808f01d6128c096851480a301e42378bd300a22eec1778bd1088e16245d7405197aa2f343148943001a004400b80d70fba04f437b814500ea2f4c5dd82ef17a20144223858302620d041fc842505560bf406c8ad9025900960038bcd058618a44a1813d17aa1bdc0068011002e05140998377034a01d4024807908de2f4c5dd82ef17a2111c0188341095e160c04d808d1256038c26f84e3094600940504079979a2f5437b8075027a01dc4cc839a8057001c07e8bcd0c52250c23789990301007e1bb81a50c521b2c5e74013800e2f545e68943027a009c14e80788003001c5e68bd50dee0b0c4a18075009204f401580050c6a009c5488013053a04e404987d9040e235408f80f1003e00040bd80890b3900ae003816317aa2f4400986290dda2f4c01580070b060dbc5e686f70c52250c09e819d0fd22fec2cc84c5005e0cf41b68b571726138428b402b979a250c3fd80e100562f3a070cbd5179a002437b8075027a03840cf868d146e1eb40f38aeb163a049401e816581322cbc0374163979a2f5437b800701fe2f34314894300ea04f402d85db0bea2f3a0afc00700920b0c5e7825b08e600fc05b835902f6091c1fe4065867a12cc0324159800e0204017831a82a700bc19040b7800e17742b480b682a3001c017835f144d03d60038049011e0b0c09e80f517d2235200bc007040e03fc0a44013800e004c00b8201029101d603a8034827f18bc0a940f181e22f3434c813e829b17740dc40719bd201c2039c00f00e5051e007807280c3003c0304021801e0082081c00f0205050e0078c0880d7003c03540b1801e02c206ac00f01a9014e007805280b7003c02d40e5801e0392037c00f00dd01d60078074808b003c0224079801e01e200fc00f003d01ee007807a81d3003c074406d801e01b209ec00f02790436007810c813b003c04e4069801e01a2025c00f0095030e00780c28283003c130413f801e06cc5eb413b801e04ea067c00f019d033600780cc8267003c0994137801e0bda082c00f020900260078008826b003c33640af801e02ba098c00f07ed04b600785f88257003c4c04127801e2582092c00f0c11046e00787ea8233003c4b140e3801e038a070c00f01c1037600780dc81b7003c06d4113801e186206bc00f01ad042e0078bf6809f003c02740d1801e0342065c00f019503fe007833281f7003c42640bf801e02fa05ec00f017903e6007897c81ef003c30540b9801e02e205ac00f016903d610381f911a5010e3c08779008502a65e98f4d138202a2079cbd11e262f3c77e8ac681df25ac16340ed824607bc5e18a53026a0592063c4a309f102a60638bd481172f3c2ae819880e72f54030c019181200d44268bd106b2163c00380ed066604f44428189072203540588641171e104c0458bcd00e6016c07f84c900c1001601a800f000a) (q (ReplayFast.packedGroup 6 0x185c000c001000e094410780a7012207e40ab8bcf021e057c239826d0a4605840c18af710a1000e0018359179d000e5ea803501f6000c317800502363f4a002c009000a39cc0068de903e2307c6fd823b009238d45e18b030296000c3178013079e3f8c5e78efd00221e047a6802101e5001600380030c5e00346fd8de903e2307c005823b00261fec5ea80350b1a03ec7b18bcd003201246bb8e35022a2f0c14d8efd0f0200140048bcf0b2a3bf47898a13002a3f4c03480111e9900164e38199003a00140088bce800b3d34007800501c6358a00ac007000200d40868015040e135c5ad4005800e0004011800d1bf62f3449f8071110a1d3426485911201000e0038005001a2f540098049003635dc08a80170a4238d401a80fb179e066423983c310a2007400f8f4d0bc20c9c1be8002803f00247e98dfb1bd207c460f800b04762f0c14d8efd0f022f5401a858d1ec60f3c7f1804b01e500762698014803700140008009000e005c0068de903e2307c6fd823b17aa004c0248e35178600d42c68f63079e3f8c73982c303f209440a58b031aee27ec373815b0d2a2f3c0cc83c3016e00442b28f4d063e290402588b71fa5005e0028001000e00346f481f1183e37ec11d80491c6a2f0c00b800700022f54024803501f6050c16181f9117e0b542f2812a802f39cc0fc814b160635dc4fd86e702b60004004800704a2029c0fc82c300262f3c77e88bf138e165405b801101520b540aa8043063e25dc14c82a709da0092007c3cf001d005600380010286006401a80f9020602f40648028802700040038a4b00920b0c0fc8013011222fc5114013800a001c0008013067a0dbc31489fb04a207ec0fc82c3009212bc525817b110e00c42ab80d30159004e0028007000218a4161836f13f6094414a8583095e19c402f85770a3e047409089b518160c3c02b8047080d00365e780730002001c0fc82c305ca05a40bb82b70026001c12a82c30b1e0d640bb800c8027029c45f84a302fe288c24c81550112060c0328080801b000400381990992133c36984d101120032007c0091fa63f8c0a1869514820082006c9b3000100267c7800580d600145ea8a91179900160028015001a1fec09d4005800a168c5e740058002001c0048005002a00340fc800f087e114c41a8bcd1aee1c5439187271ac6042c2738bd10926066400b400f800e000400480050026115c6028bcd05d21c5400740138012001c5e7847308ce187c00787151799003e0038015179e1fec05b8473001a004c2f28bcd0e461c9c085800f0189004e0008007179e029c02481f905862d6c04180130002001c02481f916b62f3c1618c3d0656227c05d4013803a164400d8638801300340098bd3017e29c453c866917a21fec6b18bcd1aee001c0008bcf06b222fc0538015001a002425180170332018c2c88054802f00040038efd179e00cc0028e73009238d40fc804d10222f0c581878104a20d6445f80b7014e004c7a68bd30586271c16a81550bae1dec0798087002e00fc0f489be802f001c00a8dfb1fa6004c5e980bf1e9a00140248e350bb239cc6f4815b0f420714149802500fe18cc39d80cf15e500260038001000a0b9418381f9106a115c5e78359117e029c006858f0636128c44b8089001201540cc40158002001c00281f90586004c5e980bf179a2f5454889db05d20b6c0068049184a009c2a9854314e22f443348bcf117e027c00a832501120522009cbd1179e0d64008c007000201240fc80950586167413589a5014e0af419789cb08fe0a64009884b09a2138c2b48a23002e1322006c00d009e2f52006c0070002029c00f8bcf17a226744cf8011025201240fc858b0056014c0748045099606542f2864108e602dc45f89c700b2054c006402b8b22039200fc0110b062f4200bcc410b16019a008c011179d0056003800103f20b0c024808b1445004e000800708fe18ac30a4011933e00445ea899d026d0046029800717a2132c0088473000e00040538bd1099204a40fc82c300920ff401d82d500b207242f28c1d020204bc53082188023000400380a70792017c0e483411036123c5e640098002001c02481f90586288c01d83c908e60ff2000c007006a04f403a801702260b0c0008f4d012a02cc5078bcd00122f440088bd50dee18742098bcf04aa0c5a008c035027a01d400b811300023d3450780cd1799002601a813d00ea005c08980011e9a283c5e680cd000e1fec5e88009006a04f403a8017022600047a68327058602540598a0f002200047a68035002e2f340c7810510a62f3a008c17b003e005418c8bcf166e0c5a004c007058600047a68095016611bc317806b00260dc43764001979e001c00884730ff60004009835917a100060158f8f027a01d400b8bcd01ee0354058800900b614147398d63000e012471a8d77024607bc0088811146a2c0c0a585d91c921c046fd81090d2a000401a813d00ea005c08980f9079e3f8c7e98a4100410026003813d00ea005c07b802b08e62f344a1803505862f5404986f7026600245e8841315120d64231802f005a063c0858105007100b6003803706b2012401a813d00ea005c08982c30ff611cc06885e5026a2f343b380ab02f601ec044802d047e167451588f307ba01743428612807317f442b4037800e00d409e8075002e) (ReplayFast.packedGroup 0 0x5e8816f00060014000800708ee15ac0a640058006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x840000050000080a00000000000000000a0084000000820000044000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x840000050000080a00000000000000000a0084000000820000044000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x840000050000080a00000000000000000a0084000000820000044000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 30, 53, 59, 86, 91, 101, 103, 173, 175, 183, 204, 206, 230, 235] 0x840000050000080a00000000000000000a0084000000820000044000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j6.mp hpred)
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
    exact (j14.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
