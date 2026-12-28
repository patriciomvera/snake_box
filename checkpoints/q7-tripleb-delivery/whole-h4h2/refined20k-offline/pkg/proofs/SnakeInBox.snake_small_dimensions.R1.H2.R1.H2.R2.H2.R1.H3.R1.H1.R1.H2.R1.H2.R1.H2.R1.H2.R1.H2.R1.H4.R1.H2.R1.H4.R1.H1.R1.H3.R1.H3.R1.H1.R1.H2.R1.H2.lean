import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1c234467891)) (.fork (leaf 0x1de1bc35867) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2102202402803004)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1f63bc768eb)) (.fork (leaf 0x16228448889) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xc357f2fc)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b23544c859)) (.fork (leaf 0xfe1dc2b837) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xdfdb824c)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf21d439855) (leaf 0x107607262))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xde1ac1782b)) (.fork (leaf 0x1d62bc5582b) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1e23bc678af)) (.fork (leaf 0x110197) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xd259d338)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1d239c63867)) (.fork (leaf 0x13623445883) (leaf 0x11e635270))) (.fork (.fork (leaf 0xae15429843) (leaf 0xb2d5e2ba)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1822844f891) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0xeb5cf252)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 5 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 13 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(inc h 16 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e635c69893)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1308b0))) (.fork (.fork (leaf 0xca15422843) (leaf 0x13a2540e815)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x16a2744c895) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xcad8e240)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1da3a472865)) (.fork (leaf 0x2022043f879) (leaf 0x11762744c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1e22c457891) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1be2fc4f897) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x128820)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x102175) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xde1ac2784b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f63d4798b3)) (.fork (leaf 0x13e2744d81b) (leaf 0x13f677282))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xd9dac248)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1d239c728c9)) (.fork (leaf 0x15e27c4788b) (leaf 0x125e44274))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xbbd702de)) (leaf 0x17a2d459835))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12c8a8)) (leaf 0x19e32c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 3 3 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ae354698c3)) (.fork (leaf 0xfe1bc2782f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x14620c11803)) (.fork (leaf 0x1722a453889) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1a62cc49883) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xc758723e)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1021f43a85d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1622bc56891) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1448d8))) (.fork (.fork (leaf 0xce19431843) (leaf 0xe2dbe24e)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ee35c69857)) (.fork (leaf 0x1ea1d439835) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x20230440841)) (.fork (leaf 0x1da2b45588d) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1b22644a889) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xd5da4346)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x15a2744688b) (leaf 0x12263d272))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xb6d66234)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x14e29451883) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x12b826)) (leaf 0x1a233c658c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 14 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 10 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 103 [104, 101, 99] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ea3646a895)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xce12423843) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1762b45588b) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xced96242)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x18628c41803) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1de3ac678cb)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1ca1a432863) (leaf 0xe7dc8250)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1b235c4c859)) (.fork (leaf 0xfe1dc39857) (leaf 0x1348b8))) (.fork (.fork (leaf 0xba14426845) (leaf 0xda1ac32863)) (.fork (leaf 0x1de2c45782f) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1ba2844e88d) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xdcdb224a)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e23a4728c9)) (.fork (leaf 0x11018f) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xbfd782ee)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x87)) (.fork (leaf 0x1131a5) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0xf75e725a)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 114] (by decide)),(inc h 15 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 4 4 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(forced h 2 1 (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(inc h 20 3 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1a233c48851)) (.fork (leaf 0x1de1bc3584f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1da3ac6586b)) (.fork (leaf 0x16625449883) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x11f80e)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1021e43b859) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x17e2dc4f897)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1f23d4798d5)) (.fork (leaf 0x17e2844f897) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xe0dba24c)) (leaf 0x1a631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1be35c698c7)) (.fork (leaf 0xfa1d439835) (leaf 0x10960b264))) (.fork (.fork (leaf 0xb212423809) (leaf 0xea1cc1a833)) (.fork (leaf 0x1622b45588d) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1722644b889) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xd45a1246)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1de39c63867)) (.fork (leaf 0x19626c45883) (leaf 0x139842))) (.fork (.fork (leaf 0xb615429813) (leaf 0xb4d62234)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x2023e4748b9)) (.fork (leaf 0x1422744c821) (leaf 0x14785e))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0xed5d3254)) (leaf 0x1d633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 13 7 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(inc h 17 4 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ba354698c5)) (.fork (leaf 0x1e61d439863) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xca15426845) (leaf 0xee15c1b817)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1aa2744a815) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x121892)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x14622c41803) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1622b454831) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f23dc798b7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xe65c5388)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1c23646b899)) (.fork (leaf 0xf21dc33857) (leaf 0x10de14426))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xea1cc2a853)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1f63dc798d3)) (.fork (leaf 0x17627c4d88b) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xdbdb024a)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1f23a4738c9)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13b846))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xbdd742e6)) (leaf 0x1722dc598a7))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x159eac292))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xf55e3258)) (leaf 0x1be33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 15 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(prev h 3 7 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 19 6 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e6354698c3)) (.fork (leaf 0x108a0f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x15222414809)) (.fork (leaf 0x1d22a452889) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1aa2644a893) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x120810)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x2023846c8d1)) (.fork (leaf 0x1021fc3785f) (leaf 0x13683c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1e22c4578a9) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1f23d4728b5)) (.fork (leaf 0x17e27c4d88f) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xd619431823) (leaf 0xe3dc024e)) (leaf 0x388350660c818a30842044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ae31c4b857)) (.fork (leaf 0xfa1d432835) (leaf 0x133836))) (.fork (.fork (leaf 0xb613425843) (leaf 0xde19c27847)) (.fork (leaf 0x1da2c45688d) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2023c4778e9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13de74282))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xd7da8248)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x19e2444788b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xb8d6a236)) (leaf 0x10f1b3))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f63cc758bb)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xf15db256)) (leaf 0x1a233c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 14 6 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 2 4 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 18 5 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x105e04262))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xea1941a825)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xd0d9a244)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x15226444809) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xe214426811) (leaf 0xb0d5a2b2)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1822844f89d) (leaf 0x14685c))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xe95cb252)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1f23646a8c9)) (.fork (leaf 0xee1cc2b837) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x2023e440879)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1e634c59873)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x12681c)) (leaf 0x17e2bc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1a224447889) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x11e80c)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x6704e)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0xf95eb25a)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 9 3 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 16 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 20 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e234467891)) (.fork (leaf 0xfe1bc3582f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x2402803004003004)) (.fork (leaf 0x1ce2bc53827) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1a22c448889) (leaf 0x13d84a))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xc4581300)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1ee1dc33857) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1de33c5788f)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x14227c4d897) (leaf 0x145683504))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xe05b924c)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1be3646b857)) (.fork (leaf 0xfa1d439865) (leaf 0x1328b4))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x720dc1a833)) (.fork (leaf 0x1d62ec5588b) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1de3ac738cf)) (.fork (leaf 0x13225c4a889) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x123816)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x15623c45883) (leaf 0x11f637270))) (.fork (.fork (leaf 0xb615429843) (leaf 0x11a804)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1822844e899) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x12a8a4)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(prev h 5 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 13 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1b2354698c5)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xca13424845) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1762bc568ab) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1aa2d44c895) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xcbd9031e)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1d239452865)) (.fork (leaf 0x2022043f841) (leaf 0x11862926c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1e22c457831) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f23dc798e7)) (.fork (leaf 0x17e27c4781f) (leaf 0x1458da))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xe5dc4250)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21dc39857) (leaf 0x10d613424))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xb215c2a853)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1762744d88b) (leaf 0x142854))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x12589a)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1d239c72869)) (.fork (leaf 0x13e23c4580f) (leaf 0x126e46274))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xbcd722e2)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x2023fc7d8df)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1498e2))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xf45e1258)) (leaf 0x1de33c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 15 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(prev h 3 5 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 19 4 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ae35469893)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x12222408809)) (.fork (leaf 0x1622a452889) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1f63ac658ab)) (.fork (leaf 0x13a2644a893) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0xc7d8830e)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1be33c4f85f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1622bc56831) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17e27c4d897) (leaf 0x148689288))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xe35bf24e)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1be35c63857)) (.fork (leaf 0xf21d42a835) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xda19426845)) (.fork (leaf 0x1622b45288d) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1de39c678af)) (.fork (leaf 0x1b22844c889) (leaf 0x1418d2))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x124818)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x15a2744680d) (leaf 0x12363f272))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xb7d68236)) (leaf 0x3643c85b0b416628849032))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x15629c51883) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0xf05d9256)) (leaf 0x1a233c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 14 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 2 2 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 18 3 (by decide))⟩,(up h 103 [104, 101, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1ea35462895)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1318b2))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1422741081d)) (.fork (leaf 0x1d62b45588b) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x16e27c4b893) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x122814)) (leaf 0x1f22e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1de3a4738c7)) (.fork (leaf 0x15224444809) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1ea3cc6a8d3)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x14227c4e899) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xea19431845) (leaf 0x129822)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1c23646a899)) (.fork (leaf 0xee1cc33857) (leaf 0x110619268))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xee1cc33863)) (.fork (leaf 0x15e2ac5388f) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xdd5b324a)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e23a472869)) (.fork (leaf 0x14224447889) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc0d7a2f2)) (leaf 0x1722dc4b837))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x5702e)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0xf85e925a)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 4 6 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 20 5 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3a0380688ce19832048050)) (.fork (leaf 0xde19c2782f) (leaf 0x12f82e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x11620c05803)) (.fork (leaf 0x15229c52889) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1a625c49883) (leaf 0x13065927a))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xc658523e)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1c237c6789f)) (.fork (leaf 0x102a03) (leaf 0x11462126a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x14227c4e89b)) (.fork (leaf 0x1622bc568a9) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x17e2844f88f) (leaf 0x146685508))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x12781e)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1ae34c63897)) (.fork (leaf 0xea1cc32835) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1722d41c835)) (.fork (leaf 0x15a2ac5288d) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1422644a889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xd55a3246)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ee39c53867)) (.fork (leaf 0x13a2444688b) (leaf 0x12163b272))) (.fork (.fork (leaf 0xe615429843) (leaf 0xb5d64234)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1c22844e891) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xee5d53a8)) (leaf 0x394368670cc1963084504a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 104 [103, 102, 100, 112, 72, 40] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 6 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 10 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 17 6 (by decide))⟩,(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1e61cc31853) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1762b4558a3) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1ae2644b893) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xcdd94242)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x14624c41803) (leaf 0x13783e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1de39c678c7)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x2c43883906a0cc19031822) (leaf 0xe75c7250)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1b235c64859)) (.fork (leaf 0xf21dc2b837) (leaf 0x10e615428))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xee1cc2b853)) (.fork (leaf 0x1622bc5382f) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1f63dc79873)) (.fork (leaf 0x1422744d895) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xdc5b124a)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1d239c64869)) (.fork (leaf 0x19e27c4780f) (leaf 0x128649276))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x11d88a)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x85)) (.fork (leaf 0x1ca2b452825) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x12d82a)) (leaf 0x1be33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 53, 57, 17, 113] (by decide)),(inc h 15 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 12 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 94] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e635469853)) (.fork (leaf 0x1021c437831) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x13a2340e80d)) (.fork (leaf 0x1d22c454889) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1aa2744a893) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xc9d8c240)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1822c457891) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe619431823) (leaf 0xe45c124e)) (leaf 0x19e324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xea1942a835) (leaf 0x10c611266))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xda1ac2684b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x13e2744d88b) (leaf 0x13e675282))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xd8daa248)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e23a4738e5)) (.fork (leaf 0x19e27c4888f) (leaf 0x125643274))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xb9d6c236)) (leaf 0x1161b3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0xf25dd256)) (leaf 0x1de3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 14 7 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 2 6 (by decide))⟩,(bitC h 24 1 4 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 18 7 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x106605262))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xee19c1b827)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1e23bc738cf)) (.fork (leaf 0x16e27c4b817) (leaf 0x140850))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xd1d9c244)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ee3a473867)) (.fork (leaf 0x1922a444809) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xb1d5c2b6)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x14227c4e821) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x1ce1a433863) (leaf 0xea5cd252)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1dc33857) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x2023fc4087f)) (.fork (leaf 0x1de2bc4782f) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x144681286))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xdf5b724c)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1d239464869)) (.fork (leaf 0x16224446889) (leaf 0x12c651278))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xc2d7e23c)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x6d05a)) (.fork (leaf 0x16e2bc538a3) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x12e8ac)) (leaf 0x1e2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 9 5 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 115] (by decide)),(inc h 16 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 13 4 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 5 3 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1c234467851)) (.fork (leaf 0xfe1bc3584f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x610a212422843084)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1a228448889) (leaf 0x12de54278))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xc3d802fe)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1c23746a89d)) (.fork (leaf 0xee19c2b837) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x145683286))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xdfdb836e)) (leaf 0x19631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b235c69897)) (.fork (leaf 0xf21d439835) (leaf 0x10760740c))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1622bc1882f)) (.fork (leaf 0x1d62ec558a3) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x115197) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xd2d9e33a)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1d239c53867)) (.fork (leaf 0x19623445883) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xb355f2bc)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1c22844f891) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x12a824)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(prev h 5 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(prev h 13 5 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xee1d439863) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xea1541a815)) (.fork (leaf 0x15e2b4558a3) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1aa2744c895) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xcb58f240)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1d239462865)) (.fork (leaf 0x2022043f861) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1622bc48831) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x1288a0)) (leaf 0x1ce33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1f23646b8d5)) (.fork (leaf 0x108175) (leaf 0x10d613266))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1a233c2884f)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1f63d479873)) (.fork (leaf 0x1762744d893) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x12581a)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1d239c728a9)) (.fork (leaf 0x19e27c4788b) (leaf 0x126645274))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xbc5712e0)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xf3de0258)) (leaf 0x1be33c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 3 4 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 19 3 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1de1bc2782f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x18620c21803)) (.fork (leaf 0x1d22a453889) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1de3ac5586b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xc758730c)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1021f42e83d) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1da394568a5)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ea3cc72875)) (.fork (leaf 0x13e26c4b88f) (leaf 0x147e88288))) (.fork (.fork (leaf 0xce19431823) (leaf 0xe2dbe37a)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ae34c4b857)) (.fork (leaf 0xf21d432835) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xba15426845)) (.fork (leaf 0x17a2c4568a5) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1722844c889) (leaf 0x141852))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xd65a5348)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x15a2744888d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x11b806)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x16629451883) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x12b8a6)) (leaf 0x1a233c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 14 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1ba35462855)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x131832))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xcf597242)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x13224444809) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1b235c6a8d3)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xe7dc838e)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c23646a8c9)) (.fork (leaf 0xfe1dc39837) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xea1cc32863)) (.fork (leaf 0x17e2bc558a7) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14267d284))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xdcdb2362)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e23a4728a9)) (.fork (leaf 0x12223c46889) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xc05792f0)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x5602c)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14a864))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0xf7de825a)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(prev h 15 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 4 5 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 20 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3a03c0700d119c33048050)) (.fork (leaf 0xfe1bc3384f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xc611421803) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1111a7) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1da3ac5586b)) (.fork (leaf 0x16625c49883) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x11f88e)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1be35c4f897)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1be2844f897) (leaf 0x146685286))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xe0dba372)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0xea1cc32855) (leaf 0x10960b414))) (.fork (.fork (leaf 0xb212422809) (leaf 0x7e0ec1b833)) (.fork (leaf 0x17a2b4558a5) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1b22644b889) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xd4da2246)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ee39c638a7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xb5563234)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1822844e891) (leaf 0x1478de))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xeddd4254)) (leaf 0x1d633c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 104 [103, 102, 112, 120, 72, 40] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 13 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 17 5 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1aa34c62895)) (.fork (leaf 0x1e61dc39863) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xba16c0e81b)) (.fork (leaf 0x15e2b45582b) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1e23b4758ad)) (.fork (leaf 0x13e2644b893) (leaf 0x13666527e))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xcd593242)) (leaf 0x1822e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x18622c41803) (leaf 0x118e2a452))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1be35c678c7)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xe6dc6250)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1f23646b8c9)) (.fork (leaf 0xf21dc33837) (leaf 0x10e615266))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xbe16c2b853)) (.fork (leaf 0x1622bc5388f) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1f63dc798b3)) (.fork (leaf 0x17627c4d81b) (leaf 0x14167b284))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xdbdb035e)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f23a4738a9)) (.fork (leaf 0x15e27c4780f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x11d80a)) (leaf 0x1722dc59837))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x159eac556))) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0xf5de4258)) (leaf 0x1de37c6784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 15 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 12 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 19 7 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e635469893)) (.fork (leaf 0x1021c437851) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x19222424809)) (.fork (leaf 0x1722c454889) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1d632c5586b)) (.fork (leaf 0x16a2744a893) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x120890)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x2023846c8a1)) (.fork (leaf 0x1021fc3783f) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1622bc568ab)) (.fork (leaf 0x1622bc54831) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xe619431843) (leaf 0xe3dc037e)) (leaf 0x1111c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ee35c4b857)) (.fork (leaf 0xfa1d42a835) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd613425843) (leaf 0xba16c2684b)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023c4768d1)) (.fork (leaf 0x13e2744d893) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xd85a9248)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x15e27c4888f) (leaf 0x124e42274))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xb956b236)) (leaf 0x1141b3))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x110a1f)) (.fork (leaf 0x15a2a4528a3) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0xf1ddc256)) (leaf 0x1be3446784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 14 6 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 2 5 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 18 6 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x105e04406))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x7e0dc17827)) (.fork (leaf 0x1762bc5588b) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xd159b244)) (leaf 0x17a2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x19226444809) (leaf 0x138840))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xb155b2b4)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1c22844f89d) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xe9dcc252)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1b235464859)) (.fork (leaf 0x1ee1dc39837) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x2023f44087d)) (.fork (leaf 0x15e29c4782f) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1438d6))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xdedb624c)) (leaf 0x2023045f8bd)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23a472869)) (.fork (leaf 0x14224446889) (leaf 0x12be50278))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x11e88c)) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x6a054)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x12e82c)) (leaf 0x1c2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 9 4 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 16 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 13 3 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e234467851)) (.fork (leaf 0xde1ac2782f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x640a813024043084)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f63b47586b)) (.fork (leaf 0x340580a012223846010) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xc4d82302)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ba3544e895)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f23d4798e5)) (.fork (leaf 0x14227c4b88f) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xe05b9370)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1ee3646b857)) (.fork (leaf 0xfa1d439855) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xa212423809) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1622b4558a5) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1de3ac738af)) (.fork (leaf 0x1422644b889) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x123896)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1de39c638a7)) (.fork (leaf 0x19623c45883) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xb4561234)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x112a23)) (.fork (leaf 0x1c22844e899) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xecdd2254)) (leaf 0x1d633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(prev h 5 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 13 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 17 3 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xea1cc31853) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xca15424845) (leaf 0x13e25c0f817)) (.fork (leaf 0x15e2b45588b) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x121812)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x12622c41803) (leaf 0x118629450))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1e22c4568a9) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xe65c5250)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1b235c6a859)) (.fork (leaf 0xf21dc39837) (leaf 0x10de14266))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xba16c2a853)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ea3cc59873)) (.fork (leaf 0x17627c4d893) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xdb5af24a)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e23a4738c9)) (.fork (leaf 0x19e2bc4788b) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xbd5732e4)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1596ab292))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xf4de2258)) (leaf 0x19e32c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 15 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 3 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 19 5 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ae35469853)) (.fork (leaf 0x10416f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1322240c809)) (.fork (leaf 0x1722a452889) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1f63ac6586b)) (.fork (leaf 0x16a2644a893) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xc8589310)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x116a2b)) (.fork (leaf 0x1021fc3b85f) (leaf 0x115623444))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1de39c578a7)) (.fork (leaf 0x1822c4578a9) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1be27c4d897) (leaf 0x148689510))) (.fork (.fork (leaf 0xd619431843) (leaf 0xe35bf37c)) (leaf 0x1ca35462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfa1d432855) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xbe15c27847)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x114a27)) (.fork (leaf 0x1b22e44c889) (leaf 0x13d673282))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x124898)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x13e2444788b) (leaf 0x13a844))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xb8569236)) (leaf 0x3642e85b0b416628849032))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x16629c51883) (leaf 0x148860))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xf0dda256)) (leaf 0x1be344678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 14 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 2 3 (by decide))⟩,(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 18 4 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x105603262))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x14227c1081f)) (.fork (leaf 0x1762bc558a3) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1da3945686d)) (.fork (leaf 0x1ae27c4b893) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x122894)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1de3a4738a7)) (.fork (leaf 0x19224444809) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1ee3cc6b8d3)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x14227c4e891) (leaf 0x14d693524))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x1298a2)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c23646a859)) (.fork (leaf 0xee1cc33837) (leaf 0x110619430))) (.fork (.fork (leaf 0xda17426845) (leaf 0x2023c440871)) (.fork (leaf 0x15e2ac5382f) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1f63cc59873)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xdd5b3364)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f23a4728c9)) (.fork (leaf 0x16224447889) (leaf 0x13c848))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xc157b2f4)) (leaf 0x17e2dc598a7))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x5b036)) (.fork (leaf 0x16e2bc548a7) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0xf8dea25a)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 4 7 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 20 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1121d1)) (.fork (leaf 0x1de1bc3384f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x12620c09803)) (.fork (leaf 0x1622a453889) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1a626c49883) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xc6d8623e)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1be35c6789f)) (.fork (leaf 0x104a07) (leaf 0x114621440))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1822c4578ad) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1be2844f88f) (leaf 0x144858))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xe25bd24e)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ae34c63857)) (.fork (leaf 0xea1cc2a835) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1722dc1c837)) (.fork (leaf 0x1da2f4568ab) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1de3ac678af)) (.fork (leaf 0x1722644a889) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xd5da4246)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ce31c53867)) (.fork (leaf 0x15a2444688b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xe615429813) (leaf 0xb6565234)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x14227448821) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xeedd63aa)) (leaf 0x10f1cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(bitC h 39 1 2 (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 6 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 14 3 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 10 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 17 7 (by decide))⟩,(bitC h 36 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1b235462895)) (.fork (leaf 0x1e61cc31833) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xae12423843) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1da3ac728ad)) (.fork (leaf 0x16e27c4c897) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xce595242)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x18624c41803) (leaf 0x1378be))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1ee39c6b8c7)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14c691520))) (.fork (.fork (leaf 0x107163) (leaf 0xe75c738c)) (leaf 0x1ce33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1f23646b899)) (.fork (leaf 0xfe1dc39867) (leaf 0x134838))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x20238440861)) (.fork (leaf 0x1de2fc588af) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1ba2744d88d) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xdc5b1360)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d239c54869)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xbf57723a)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x7)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x12d8aa)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(bitC h 48 0 3 (by decide)),(prev h 15 6 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 4 3 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021c436831) (leaf 0x130830))) (.fork (.fork (leaf 0xca13422843) (leaf 0xde13c1780f)) (.fork (leaf 0x1d22e454889) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xca58d240)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x2022043f87d) (leaf 0x11762726c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1822c457831) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1be27c4b88f) (leaf 0x14968b514))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xe45c1380)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1c23646b8d5)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xbe16c2784b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x17627c4e89b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xd95ab248)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f23a4738e5)) (.fork (leaf 0x19e2bc4888f) (leaf 0x125643484))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xba56d236)) (leaf 0x1722d459835))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x2023f4768dd)) (.fork (leaf 0x16a2b4528a3) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x12c828)) (leaf 0x19e32c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 14 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 2 7 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf21d439865) (leaf 0x106e06262))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1d62bc5588b) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1e23bc738af)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x1408d0))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0xd1d9c336)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1d239c638a7)) (.fork (leaf 0x11e23445883) (leaf 0x11de34270))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xb255d2b8)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1822844f899) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xeadce252)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f23646a859)) (.fork (leaf 0xfe1dc33837) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x144e82286))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xdf5b736c)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1d239454869)) (.fork (leaf 0x1a224446889) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xc357f23c)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x79072)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0xfadee25c)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(prev h 9 5 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 16 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 13 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 5 4 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 21 3 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x238445444619022205414b42db85b60b6414a445f93ee069451e81a084c727ec41c82631079114616482c50529111e4fe825d070d110614f82a5053110ee74c8ea886db0db466a443986da334a21bc36d19a110d61b68cce88670db4666430386062faa218c30317d110a61818be6884f0c0c5f2442386062f8a186c30d17b910861868bda883f0c345ec441d861a2f5a20dc30d17a90c461888bc088330c445df441386222ef2208c3111775103e1888bb88813002c5d843f9868a2d7a1f6c34516b90f761a28b5a87970d145ac43c982122cf218bc31716590f1e18b8b2a864b0c9458f4355864a2c72185cb0f06aa0c2c58043bd86aa2bf21dcc9f10a7d00ce4f5803287670d8c4fe43b1932a149c37343af936a0eb63d688d0871320744fe8373068d0e1e1ac8348870b27d43448a850d0d0e0e16a8294870317e4343437f8d1a1794331437b8b82170c505405b80b60a521bccce919d61eba1b6ccc90002332a091c12313e900c613f8031050d0d764f9866314fe19821a1c94511b10c4e59a8b3700df14a403789fa80fb14f403e89f686232ed41568bb6861b2f445e980e98c0a27d4074860713ed0c1e5f68bef060b04044f9862b13e90c0e5ef82cd17c1042e5d18ba1146a2de2058c0b11719002e0058b9d171a0be4005830f068a2e740858b4f16be2dc4005834502122e740858b9f170a2e1c5bc8b6d16ba0d745a642f996c628cc5b2410b971a2d145138b4680170db4085834516c20c3c5a9834316860c5c599830506060c1c186831105f2002c7538ea51585002e0058ad085f30be456f431186222ba2186c30d15ed0c1e1838b0686070c0c58b430586262c92085c345061e042418b832516ea2ddc5b28b5f169e2d445a38b3f165a2c7c1bc830b060a2bfc5808afb15de042c5764379961e164c585436d868a0c3c0848b8917162de41ad8b7116be2d441aecb3d166a288459b435b96f22d8c5168b6486ab0d5457582a915d90d561828aee868b2d5415b8b56861f04241a18b4082130d141aa830f06160c145888b1316162bfc5808afb15de04245764355864a2c821a2c317165d0d0e1a1832506262c8a1a1c31716610c9658c800316350c5e59382ab16510c4e181830f16290c0e183830316090c1e186830715e90c36188830d15cd0c4618883131d4a3a8c560431380162b3a188c2f915b90c3e181830b16050c0e183830315e50c1e186830715c90c36186830f1d463a8455f430f80162b32186c2f915b50c2e181830515e10c0e183830315c50c1e183830b1d423a7c55e430b80162b2a183c2f915b10c161818ae1060a0c1c74e8e9b15710c1e0058ac6860b0be456a430386060c1474f8e9d15750c160058ac886072b5c17cc9ef15a5002e4f58ac48013002453e800a85d3002453d800a85cb002453c800a85c7002453b800a85bb0024537800a800f0024528800a800b001450d8006859b001450c8006856f001450b80068007001450a8006800300045098002855b00045088002855700045078002855300045068002853727c44f68a06853327bc4f58a04852f27b44f88a02852b27ac4f78a008527279c005429193be002a146c9dd00150a2e44d800a84eb226400542738f86001a138c7c1000d09ae3df800684d31ef400342638f76001a127c7b9000d09363db800684971ed400342498f66001a123c7b1000d09163c5800284871e24001423b8f0a000a11ac783000508563c0800284271df400542118ef6002a107c61f000d083630e80068417186c00342098c2a001a103c613000d08163088006838b183c00341c18c1a001a0dfc5d7000506f62ea80028333174c00141978ba2000a0cac557000d064e2aa80068323154c00341838aa2001a0bec54f000d05ee2a5800682f3152400341778a8e001a0bac545000d05ce288800282e3143c001416b8a1a000a0aec50b0005056e2848002826f141400341318a06001a097c501000d04a627f8006824f13f4003412189f6001a08fc4f9000d046e27b8006823313d4003411589e6001a089c4c90005043e2638002821b130c001410b8982000a084c4bf0005040e00384bd000903de00384bb000903d600384b9000903ce00384b7000903c600384b5000903be00384b3000903b600184b1000103ae00184af0001037600184ad0001031e00184ab0001031600184a90001030e00184a70001030600484a5001502fe00484a3001502f600484a1001502ee004849f001502e624d8008816f126400440b5892e002204cc4930011025e244800881271074004409188360022046c3890011022e1c3800881130e14004408784960012042c2470009020e109800081030844000407f841e0002038c20d000101a6105800080cf03d4002406381e60012030c0ef0009017e075800480bb031c000405b818a000202cc0c30001015e060800080ab02e40004053811a0012028c08b0009013e0448004809b0214002404b81020012024c07f0009011e0318000807f0184000403b80be0002018c059000900ae02a800480530144002402780560002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x27d2383c2bf069919161a68a5b068d1616431885f141515b64fb807b09df120c0cd44cb93ee06a40d144a786d60d42204c62f0c6a0a5a0fdc1fb0eea27da1f6c16102be0a521e4c53b0b4d0d6e4fa86030c250d164fa8947094d0cee19d886713f50ca63218645052d0c4615484ca861f18fc31c8296861b17b44f9430393ee17ec3898706821313bc4fb40b1865a0ca4504400b905a20dc181830d062e2f3c18883ed0792002c084830f068a2ec45d08bb316c60d6c0588b65174615b459b40b1967a2d440588b65174616145a340b196be2d345ae8b73170a02c45cc43c987922db4204810b17010fb6204810b07da2e145cd800b176520de1838bf8905b2fec6054419860e2fda18bc419105a0f745cd831707da2e1a416cbaf07ba2e545c68bad174628dc5d043dd862e2e0c5c0835b064b0c2c5b4431786160f245b7430b87ba20b441b8317064a2074185483786262cea416c7dd1695207658484ed1615205e65d80071979203e67b800519f120366828d0704c227f2405cdc9112a372a3fbc9f31c7a24dc71f47ed9cd2264c73347eb9d120ba474543f99d22002474943ed87922dcc1fc87dd061e2d3a1e4c3ed0fd60c4c1e447eb8fba2d320cdc19b13ed1f765a2807d168d1f4e69b8d4b1a9a34f469f8d3114c6349a257c9f70c061da425747cf80d601923e6c9fb0582087417a47cb89a215e23e1c29b0f830adc14c47bf93221ae44c047bd846e099410b47bb89a619923dcc5f90d091e6e00082590f351ede4028a0a8f6b1fbc3fc84dd0f660a6c3fe8a0a8f671fec3c547b1939a24c448f479b843e085a3ccc9231562247a2e9c5210dcd0d8e1b183590ba615f23c5c80105351e2649789208f0f1b2439e478584e2093c45447838aba134426547819036147428945898b1215f23bec795115e093413887f08ef703a403e870103351de636087598ab6157414b474b93ee14bc2d481910e111d264fd85230aba20ec10a82968e8f129c14b473d8f960d2239dc5230556206c29584fe8e4727d434186ff026e0a6a38fc8ab155222b238dc17b032616a2386c83713f51bfe4fa8613038a1a0a37ec2bd05660a6237dc9f50ee217f430946f393ee120c37486ef93ee186c375c07505311ba64fb80df0c391b8e6c78d910aaa21fc4fd46db92f62ad44c0438385a20e0a0d2c1a513ed1b564da897a8cbf197c4f946c986c227f2360c5ab02ee1af62db829a869727f40508377069519860d481ab035e0a641578661141105160a1814505291a264c789828cff27f4050834a810b021414c467d87ca0fa4504467582aa04140fb81d88ce303940cd466187ca0ac4143464d828a0192323c7c70f920a5a31dc3ab07520a5231bc9fb107a2aa441f41778b5605dc2d3462b88820a0230fc83913f518760d581a28c37066c0d080610c3306b414c45cb8b96173450545c591c6237c46e88e1053617142e38a0a8c2f386c4728e1c8c2b21ec440829a8c2719fc4fa46118cae19642bb460f93f625ec16189fb05e2264c227898089ef11e427b460d8a3a15e2305c51111b1182634985108c0f39bc2438e708c0b1a1c54086848be721c4436829a8be31db429f45ef88ba0bb22ebc7a311aa239c4748a0a8bab148c2a789fa8ba7148c4fd45d1984a30e22e4cc6f036231c22e1c623094d165e2dc85bb0a21162e2c585970afd165630085948b832a0c2d845bf908227ea2d2c15b03320a5a272c9f70ee214d436784e48b471eb44aa88da898f26a4263459f88a6062a2cec9f7136e17ec385820f0b2b26dc0dec8d3155a235a0cbc1bd032d164e316858f8bc217622c6ce5105c6394a0f1c7550ec2078c2c3ca4b03b5155e0fa84c08aab363c1988d908aa7386c70e88ed11de0a6a2a8c97f154e260a2a7c9fd0696299c1a3454d8c5224822a5cd611aed15266eb82dd1bb114f6739853c8a8f27f416983468a8b1c344fb453f8eaa157c4ec863309d61d32279c4f31cf914f62798e7a8a53237c46e8a0a8957188c2ff84aa8a2326bc4d28a0a8a1b14342d6450f83ba291c0ec450d950216ba285c9b70bf62342284c9d5135e1dbc4f4450591aa234447589af141508264f9865f04121972281c63313b2248a280c89509d2133a272c4e513ed13fe2ad851289fb179c14d4349869227f227dc68f0d0d13e6347869314150f3670d83cd1c3913de0a3843c89eb21bc50544f39cee0b9473c44f18c062342277c77109c9132627484c889d71b4c368829689cb26dc3018702897b208425e44d793a627a2267c5a7151a16a2264c76d0abe169a263c9b31415131636786cd052d130e535834882e305c414b44c182b2076225fc629124d065e0cb865c897b207c14b412d825a27d225dc67f15361a0225cc34713f912de2bc8a8d0aed12d61a589fc83c71d840f144b393e6197454d865a8963269c4d88a0a892f125c4fd44af93ee1b2c4db870289170b94245425784ae094414a44ad93ea039c1ff812288030ffc200867e89570ab436185df0bb112a63008296894f27d42ff867e894b0ab42ef862f0bb1078e0a081e289470cbc195829886430cb423683208923188c24844a18fe62ab43fb449f8f9625143f7449b871e10f2249c8610925126616f82e10529125e131883d0927219414d44918bfe1762246c9f50d122a5c341448993ee11e403c819a88f7293437344638f2a) (ReplayFast.packedGroup 6 0xc1c60142b3857a1ffc40482b30f8513fe410851b05561b1429b84fe8a830ab43688592891f225c2a1443193b6150220bc48f082d0c2e185843086ab0c2c5c883550fee2ea2207c30b081e1fac5c9458d8b1a1fb24ccc9990fd9269e2c689a693e326644d349ef9c2e38b24f6ce191c5527ae70b8e2a93d337c470249e79be2380a4f2cdb50871278e6c68da293c3362c6d149df9b1a36824eecd8b1b4127566b08d7893a334e46a749cb9a76353a4e4cd3b1aa1271e2148d2286db32541b649c5992e0db24e0cc6d190126f66358c80935b31b464149ab98823152005c00b186110c65c8840e861710c41858b6a88632d9c5bf43f99d020fe2210ce7f07f110667408e84877b39fc7424095812a306a005c0950016307218bc3bd180902564d584190862108404a8317179926ae1de8c0893530ef460343f99d060fe2279ce7509e51fb673287ec934f398c3f648679cc2219a4cfce5f10cd163671d858c933338e42c6481d9c6e20724cbce3510391f7671987dc92cf38c43ee495d9bea202e4ad8de68873371c21c44379b8a10da2a4cdc30a92202c6e845498a92377a4adc95912b636f44058dcc92b715246ed49599b4e255e6c989499afa24f66b4893b9aae24366a088459a56203e1bc8d1488533394214442799c6109a20fcce1083d203666e841c86f310cc406880f19b60de4676480f901e33ea406c80d1a110db6654836c8823329420843cb99460f2a40bcc9f078d10ce4818433102e32744228cb0902f205c65f4903990e240663988ef98ba23b662388e9986e239e61184239822106e1838bfe881f2e9c1aa43078fee0c1c211841b178e2e942074307860e2fc23fbcb8f0fd72d9c5bd431395f60c4a21dcaf906250fe621d83f90fd63a3a1fcc3f91d2d10ee21d87f70fd63a323fbc3f91d2916362c68e4f0fee39122c6c58d1cb1207640e8e4d0fee390a40ec58d1cad1f763ee8e4b0fee39023eec58d1ca910e621c880b1ba910e62a48de2886f10dc4058dd2886f15246f04435886a202c6e744358a923772214c429086a0de467a4435901e340a214c80d1a21109e213842906f233ca214c80f1a01109e4068d0e883f107c213837919e1109e4078cfe883f2034686441d883a107c1bc8cee883f203c67e441d901a342a1b6c36d083a211465c441d902e331a208c4390822211465b4411902e33121e5c4370796211465a43cb902e330a1e3c435078e211465943c7902e33021dec3bd085202545e5841e877b0c1c5fa435586aa109c20e841117910d561838bf286270f2c3ee8313078e0d541de881c8f6f178c36185d88f0736ec1d98db88cc306b433045138f8e1d6432382ab0a3a206c2c48512842f1c4438a87170e261ed43d1829b09ba1fcc3d987b6810b00041438031010a085a2eac5d5096d19362048647052e138c3c141ed83d207b43e589f28c37186c4fb4077855601dc32640c9855a03ec07080c89083363c6c886e31081146615585190a251ee64fa868d0f710ba617489cd13c11c1e4fe83590e0d0d3644a834c8f7b00043de47bb86c20d8a331c9f30d221eea2f6c9f3125e17b4331478185561e0244ec2ab0ab61e0230ec2a90f05163e156858e80cb0aac03c80648b9727dc06d861c8b8b237446f85cb0b890b7616e88751139135e15680f901c60322004c00909ad170e2e189f4919322542a3477f855613fa284c0090a110d0e4958939124108fe11e823f06850dfe1bf89f289230ab4248449d880600241ba849c8e6315ec54385808ab3076c51f81de892b0d7c17483e90929149629282b70e6221f42ac4197832e27ca047c2b7011d1a0e34189f48e171c2c4fb47098e1227da382c70513ed001e003877e8d0b1a144fa46878d0e27d2332c66513e50bb617689fa8f1b00043c642e385c62572463c2e513951f1600287c4918b0ba424a435186a227f21a7c34f13f922f61a689fc916f0adc2ac483f907e27ea41dc83b13f522d60008216877301f41dc483d907a27ea283c0030a0d228e16e889c913f0ab406442eb85d627ea177c2ef13f50bc617889fa85eb0bd44fd438b85ba0e2a179c2f313f518861668620805b0aa40164125824a27d22ecc2ad0bb1067e0cf89f6834306844fb419d833a27da0d1c1a313ed196e32d89f290b7198c4f9465d8cba27ca209c2e913c10f7600489e8864b0aac28942f98012127204ac413012a2eac5d085bd1745025642d83dd171a0be41ee8b8d10b602541928b7f16ce0f2c3ee8313078e0d5440e83bd15f2287457d42f996f22df417c8324812b2d8c04a8b648be7363c2f98d90913726dc36586da813f027c04e829491331d4c293857c9117307c34a8c2090ff0afc25182f690e30e6414a486f801212721c0c9f50d1a0e02436c9f5091a1bfc348829a90d721d443e8a0a903b207458643dd87ba2e523f6c7ed1cd9219e3f68e6a90b70f745cb431386262ce23eec7dd1691215e4fb807b0402066a340c68113e91f3e051814b0f9d21560c48a3903190fde20583f71411214672389491c91213669e82a71a7d1f3e15582c90f9d212e637871918e121266c788671b21211e0028298908b32bc0fd8cac908731f463f8c6f18e2318c5278c5a908321dc50547038e0627da1a3c9fd068e28ac1a8483993ee120c03a819a906f24bc3cc482d93f6128c3bac9fb057e0d6417a412b8256))) (q (q (ReplayFast.packedGroup 6 0x12e25b0c29b143a1e8c46a4b5f8eda18f43a64b5d9032206c14b4b5b936e2d664c7897e96af27cc3328a419526197a092c125148204b2159cd3d056634fa5aac4e912aa1fba5a9c1fb0ee206825a8cc6f038e31c25a7c25904be0a525a6c6cb13ed2d2e0f4855896930bf417f819a8c8b19144fe45bd974616f45d04b4796c615845b2435593f6359c2aa8354968b27dc24180e703392d0e50e81bc968301f429a89f7090e068259fca1d11592cf614b879311612cee47f8296967303fc0fa81e0966f1e5414d4b3593e613443ae865c91fb386c47e8e1c96670c4c21d83070ba2106c4458c0e96630a841518a08965f27d40fa8aa381ce04aa48fc4f3133e14f448f47058e0a2a8c3814b2d813607a42ac4b2b93fa09741b084c3898612d247fc98f0f26229a005c43b17f623fc005443b97860c345e2431393e60c4c26a843a923f3a1c1fc48ff862e025201cc3fd07c100be01c802f005923f647f88fd05351d2e07f8101123d12a64fb852f0e961c0c27184a8965326dc4c24b0b9616235a55dcabb13e92c9e14b8601094904662d681190b4d2c964dc897e964716e42dd8a0a8f2f27ec3cb85270c3d2c8654385be963f25144db87a311b209c43fc4b1d84d6093c41d4b1b853613743604b1993ea253c274830f0cb12c5e2da852f0b5900de017803700592c161ff83e0936727dc4db89450bf62c1446b477f8a6a1dfa4a5c9b312952c563d688da962703fc588c1fd0a1d1e1626e84e305360a5c2f18784910f253c27487ee847308e445a436786ce221c4fd4b0f89ba2c3629d84ce897712ec4fa468193ea1a342fc868096170934468443f88ca10fc21e434786de0d1a1c2c9f50d1a17dc1c24b0993ee26dc5374b0788ee10f2560c1f515812c16107870a96071a3414d4b018d1e1a0a57fc295055a0a5a1e6ce271c520f347038e0e95fb097c12c8ad895f71e3c3c6413d983e04f46104af998de1c8463844579116303c40543ef87de115c46243559ade0c2e6c18d9882170c2c085835495ef097c12c8ad695eb346c6984af3983e1aa46104af18a6a0a5a577c5e515db1d741d84aeb9b1e0ce46c84ae9957a197a573c9f50bf2235c106868695cb37ec7074ae38f4a0a6a570c3bd08412b4e4fa835b0c062b4a351cc1f0d46308256fcc4518992b76226843c8e4b31bc3928c708c2b363c30a8d9082f705ec0ba883c82fb06540be883c95b71c2410287029297252c00441838b7e060c30f4ad982aa055c14a4ad78292052c14a4aab8fe62aac3fa4ad58bbe0a5a34dcc1f0d3630822edc5db0bb12b4e08d868695a301f418e4ac98e222b22567c9f50d1a253c3404a6f93ee1c4c5374acd8bb20a5a565c29b09261e8442e4ac98e2e282a563cd871b392b1666b822b19b12b0e0fe8ac181fe076255fc121022a16a2260c1f70981049e32e812710b52af6495893114152aee4a3835a95731eb44a287f886770cec14c4ab38e2a0a6a558c715116d2aa60ff8a08953f188c313829695373134631451f8a3e0c92547c20f040e1c2a542c5b1151616aa53ec5b50a6216b253dc3f307c129e6293875d0af129de31489f294d31d54534485793ee120c07388568f1704c4094857a8e6b201c4018a0a8a8b15144fb436386c216d41b1422b8f2e08ac4fd472b8e561cbc3998a768e571cac39987350e5e1e2c5054a77900a0a6a53ac8ad143a0484097865a94e7067c51d81a094df17ec3854a6d8ea229a6312874c844f27ec113832b05e9299e08281070705162628e85890efd298629785b50b65297e4fb81ab01b6286252cc5c5143a295e269873094a301f403d85a68f231e443ce878c928327d44a086930d051c8e0fa81e48cb31fbc3f982490e4518c6318862d052d195632a8659114d29364fa848d0d261a3c2884007832606540034a4987260e4414a4a3f83f601f42d340e381c6227a51cc28114aa0a1251bc9f7035a01d40cf4a358c5a163a519c5230b6a15f2516c8ad04d2229a515c6330e99151629787150a8a2a643844a2982aa0322513c1e9013605040f24a21852a05140644a1d91c2238c14d45198a56146250dca2305e528664fb81a31452069250bc633125e249a438c39710e1285623c8a13936e27da508c21d1169283e11e88b4941b27ec227806b05d9281e11088b4940b038444f4a03874e0e9414a4a0181420dcc1a949ff873a27e6225843c906f18cc41b49db931e25f24aec567064909be136826f0529256e3d3878c92b336746cf85551b0635946b747dd9c3e1f724abcdf71c2125266fb8e0a886b37a46df8434927b36546d4493b88663612486cd6b1b09240e6b58d7e9203350c6ac48ef9a2e34b240bcd171a65203640b880c91db31d464448e998ea323a473c54318bd225e6248c5e908b3124632441b883630e2407cc0118310af615e8c129017300460947f78fda257470647ed8fee1fb44ad8dea8fef202c6fc47ed8fda10d44ac8dc08fdb1fac4ab8daa8fd71f0c4a48d968f8710cc49e8d80886710cc49d8d6c886710744868d5a883b0f1c4228d44878f0de44078d2e86f30de41e3841d0866337a1bcc3791a310f1e3a483c7120632823a4c71b1202322a38dc59311de31da2c9c54311da31822a1c54311d2312a2a1c41b11ce30ea211c0f701ea1c6c360855b0ef2090c3a4441b860e108c6134307857a106c60a42bd881e) (ReplayFast.packedGroup 6 0x1c22515c9d90ed6157c5154c618abe1d3262fcd991b3621246bd890298bb253c25f411b93e6134c08d44f590d213d262ac947160618a43454c4b93ea251c25d4c4993e61a3437cc5e710b516fe10a89fb0b7e263c1258b950c3d1bde37c86f694af295c14d4c378c06251c46846f78bf61bdc61b4c4785ae27f2621c79510a1046e08d8b56982b031c60a4c3b8c8e2e7a61cc35f141130de35e85b0986307a404d81da985f0d641a84c2796ba2f02612c9f50ee20d6a611c09b1655307629185b50afd2cde4c78a1d167e2e3c2f38b3698370e841d18b7a9833388c40e4b0d911e2c32511c18b14460632589c0a116253056204861c982731bc0e18c70949f27ec1798a2305e928be0ed8a2f03c127064c789e6935b27044d68c6f18e2319c62d8a4f18b130464c888a6981727d44aa85c297c7004400b8383046e0dbc18e49e792fa2a944c140d181a2281226bc0cf09ad2796098811f0b5d15964f28564887310e42b2441f8872279a1e5c3cb083d27a604a8c2e8acb15944f445498aca3802214c5491b2a36ba213c427158a10a46924b9d884e34825b8c4271a3d15262a48b70886f36cc21b4b7b81462f8a34ec55513f61854350869d10811d863b089f2967b263c59e48a981e222a25b5c0ed0c8e08ac3c64b27829e286a4a6c55f16d5015e0f4809b01fe1c8a004c94d0011015602b80548e6703c43994b218abe1d8c2dc85aa87e30f9c1f889f30c661e6258ec81f12b509964c7897c8473099411c43ef81da2c9a12dc25b07422dea1c8c4e11739055e3ff86fd10122dd2071c3a301c5049609289f480cb055c05182d500c909ae12789fb04d62c8458e436586ca0fba11ec39105a208f43cd46bb8d76177c31685d8901f26a44074bcf979e27da382c70513ed30260fb89f6980f26d44c14c05814222f2601c98f145930061d083a305292ffe35f897c97f30fcc2018be897ef02941a447698ed21b2c5344bf5902626d45ac4bf3814a2b6211cc3a104712fc66d8843697df13a43094bed81fa2fae021802c97d307ac0f38a0897cf04542bf4be59026265435c8b2497c7029414a4be189aa09fa454ca1d0bd222a25efc9f309a22dda5eec5e30bb12f6e585829a97a727d45e9888697b303a45ebc945075d2f5644188a297a71e9c58c4bd18d221a125e7c1f708bd2f360ac8b0697972c9c14b49ff87360e7414a49f993f227fc1cd829497930ddc1a94b2781ba031435a8b26831327944f3404b9a26346a024c049009606225e3c945142d29ce6cc88f596e236b42a4413f91ea3872029cc1f027e3082028ca7313ed013e027805303110136026805103112f16010801913ee07dc30d4bc38afa29fc2bf4b038d222c0a106c20d053526764ce841297831e4c3c64bbf823e0a6a531cd3d14c634fa49ec93d08692ef657982b2977713a43f94b9993ea03fc5cc46438c86247224fc7ad093d0eb64a283ac977317ac49788a6976f27dc62c884b176b318c63c4bb3814609ba004c777001118660d5861897630b1c5d7c44f08792eb604d8b4a9757264459f484398fe210c62c8c629753287446b4ba7936a1a225d2c9f703ee06bc236807b03412e7e27386278c4e13441884af995f21c9414d4b9d8c4e1872338c9f7090619c2397cc6f0e5e31c2529c28314a60a025cdc5651bfd2e662038122972f294c1784b958a460a6a071c0fb01c52e4e36589b913092e4628e8a978f260a5a469c8d9152e234a5c7c98f15252e2e3aa89f297131afc4ca8984952722a454988ae970f1b2c4db8984970b000c19a82988c57095431544af80fa01ec2574205840a1a122dfc9fb0f26263c2df4b838f561e325c0c991130928964fb81a3144a067a509c955075d015602a80c914252dfe4da8984848b0bc417a806b043a0a520b8c06d05e1044e089824502e12c066938d491a2623ba50dc9b712f51f364fa876716010f8e1f18a7a85830b0410e8a1b0f991af62da86bc830b16ac54485ae80c70614031818896fb13a42d540cb8196036606c889e96f70b0411e8a1096ef27cc2f5892f0cb929b63b68a6c94bb1134583427d84fa297414242eb93f60bac53282ec96eb0b3414d499993f626543cb485193f62c8441d47f790a226623c1c7831bca0c4c562843b0fed27963c189e4886b37943c184348fbb21443ee496790a2259a3f6c43b1bca1e0c1898ac50fda38422a4c7830a9126a621d89a8901b2b14406437988762b1418983791a65107e562841e8e3710ec189871b191d109e5628426938f2b144e3431788760c5a04ac43b012910ce1898ac5087610cc6bf43c788762b1418983c691cf10ec18988e68b2710ec18985928f870c4c562843b0f851076189843b158a10746ac42bd862610ec15e474988760c4c3a44b73862610ec38d8c88883710ec189841a860f10ec1898306881f10ec189840e821710ec189810a8a8710ec189854318c926ae00589aa927710ec5628313127527c642889f08b1b21442c649a790a2269a40ec8511039265e428899693d337944f449e79bca279a21bc783086d10e63c18db708712dc66f28dec8acb37946f745638ac6159414b4b6f81ca227a5b6c295070608f418e4b6b8ea62d7a5b4c0f901fa0a525b3c105020e0a525b2c5c918f92906494892d14151cce07984db0d81198e4f9866309a61a44520472f8e661cbc14d4b6386de)) (q (ReplayFast.packedGroup 6 0x245c5414d6d870612e26b5c7311a1635125e9c9f509d2223c0bb8bd29a8b35142be4b63988e2d8a6b4c6b9136e25fa6adc0a501460f5c6644d3986b2098a337c66f06a132d61fa84051ac5322e6ad829695071fd454187f898af1adc3bf4c418ffe0a6a619c93d06262dce2aa8d64933f20744d3899f15c313cc29e8ae0968f0b6c3de4445888a125258ece071c1e32d2562c99f0a7902364fe808d18720a1a046c9fd012230e4504808d06a127a63238b1c8fd734e44fe443b887627f233fc73505c510ee1b9867e886b11ec6904047916a011c14a431399162d1c61989e9086a2b14189843b0fd636a2599cc33168e2cca3c1cc33168e322c4f487828fdb322c6198b4713d21fb2480cc8b12010de66198b4713d20de238dcb4718661c6a4eacc8b13a9152e645854a8867322c5a38c3313d210ca473cb471866239a2c9cb471866164a3e1cc8b18662d1c4f487c2883b2d1c6458c3308390af65a382bc8e932d1c619874893572d1c6198b7288372d1c619841a860f2d1c183410b968e042a2e8cc330ba1150e6198b470a8524ee61989aa801730cc0058c4118ad181e6458c33168e27a449d44f38c0e13ca29ec6070a7935766458d5c987f30cc61f4c3d986630f26afcc8b1abd358e4fe8c3914120da41a84d6193b21b4436986470652249a2e0c5c10b59356e30088d09ab3223c27187ee9aaf085c3d18a83111a1fd43fe8ac89aab26fc6a9c7ad11b128c61a48a3106a135461bb80a10971353e2fc88e3155d2ace3898ab29133149c3a9855f0d7a160444c8d0b1a8b0d9c13f4c37937e30da6a1c88f110d350606b889e9a77027c25c4d3986e6151a51fc55f111e29f458d43c79866322c5a383c712021c6420e491f8c0e269c48f419f8b92316206fc9f701be27dc0d586e9147e067a699c09b13f934be63d8c45112d34b627481770cb11a0e4fa84e9129e1a0a474c8e9079534ae3688c94986b280c21e437d86fa0be25a6c9f701ce2862421c48316991c666938a628c0f181c73789c31ce1181e30389f6838f31a442141bb8e3206ec4fb41c3838e070c14c4ad589a22b52619cc33029e30d25b2c9f718b6319c5b24d2993fa026c1b083489a4b34f41538d3e9a47238446987a29a4303a450c4cfd8c3221520adc947161606fc67e89fb1a422d740ad839113e529967118d831c1e3664532415b928e2c2c0df815b0c8d348667e8cff04d22142337c289050d19a623c8cf082e719a43378b0a82b733fc134817302b633f441d4d1f84d233fc41d8cfd92aa1e8c4fe8359057e340c63b84e90fea33f413083509a332e6c7094d1781ee03cc50e4d159a1609fa688c8e1115d343e476880c9a1b06fc14b4d0b89aa27ca684c229050d341e481893c9a0b23845494d03849209c44694d0189460b0c17b41b798de06dc6384cff849609cc4694cfd912a0dbc4aa87a319f7234c13887f099f3033c0644cf78c32286267ac0a11581069630c81a4881f2d1c20748c5989e318c4624269848e09a44694cf396e234d2678c39505a62b72207c5bd081d33be29d885c8e4703fc3914b9193f621445c8863699db147414b4ceb83f61cfc2874ce98ec21ce45174ce7898a13ac66589f6955f235455788d698730d5c61c4b75866a21ec5ba4ce5898a27da671c1fb0ce11bf669e86fd1a7d33861e58c791919055e69e81571a7d337e283829a99bb019c14c4cdb80b2066a532c8f51bf50c7618e8a65063d336630188da99af27ec293861e879727a41e5480d93d22032208c9e9082127164f489c486db27a41b643c793d20f1a20ec9e9083933564db8c368c3f27ec4ca861e99a7261c59142f393f60a64251822305e50556338815513ed2dd65ba829899a321c41f383e0999f029c1a44ccd8c2e389a665c1f503b100fe4fb87710c0614bc382403b807600fc0cd40478076011c18e448588ea12144c04cc987060a541378a0e998f0d6415f8352998b2b044fb4cc3932a204c4bf4cc181da03744fa84e918d932fe4248d7a95bf31f4421884b15bd32f623c860113ed32ee226847505a6053421e4bd193ea137c5e84cb9983e1abc6104cb793ea13a43b686fe901334f44048d3e918b172463c420d824e083442d44498892231265ac6171c4532ce4c78b7e9963137c3488682972b2e544fd4caf800a0a6a656cb030bd60d72536c6bf14d932ae0d5818a995314dc2d34ca78ec207ec0f04b95972a125a621c9fb10c2310a652ca1d0f4a2362651c0c501ba188c2f085fd15992f160398bc4994306bc0d48a08993f04042ab4a2593ee06ac06f8a24993b1b0c3628296993718042ec4c99881227ca64bc94507a6248a64acc4712f5323e49789f2985b27d40fa80ff0959307650c81ab0ddd171e60e8a7f14650b762e382dc93d3326c3b08c98812b27a404a8a43182d025604a8c2c9487307c6108c0f14863032645cd55188e354a644c8e313f628742918496990f264c4c782f0884b264c21289808747050c1d18b6e8ad3138c14b4231846222d22b3c5670ad20a5a047c4eb1309013628e832480930a6430c806d009a013c024808e953b249454e891c990703fc0f24c8186b208a40184c7f87da27fc44f4c7793fa0afc1b78c728b0f27d40fd84e90d0507762c381dc98eb0ecc41e4c7393fa094c6174c6d93ea0c3c3094c6b93ea13a4612472382821c8a632c1fb03ea) (ReplayFast.packedGroup 6 0x11c0a7814d028227dc0cc8b9f03262d72023c0a9025e27cc023823f008e02a440d812f13e618a40b98646847f2e7c0c98b5c8333245c4db86da832718a40b9c5ff0b1d011e054812f13e625144b9823f13e60f6c4fe80a9103620640558c310b8e2514097862912de13a41eb89090c8e0ab40cc81bf008e0d743098b0319d605cc0518192847f24bc25f4193814a3322054c23f068227cc1ed89fd0152276461885c7025e18a44838dd5122e27344e983d307b2251459b819309d218a41eb894507fa0ffc65d87b90536263c5ac8d77119a26943fd879e832727cc5cf89fd131e378c5b08daf053617fc67681928f3f13e43424341815225ac4f983db13fa276461885c7025e18a44838dd5122e2e7c27483d307b225143cf83ff0f720a6c6d783408f3f348c023879e8f3b1e7457d479f8f720a6a054c9f3128a02a4097892f097d02a648489f307b627f409780a916be30c42c185c7166e263c4ed8985142a33c2054c9fd07a60f6405489f3025e25143cf89f3025e18a427485c70b0627f41e983d9128a24243e387c9008e1ee41a0829a8f3f24bc25f477d8f2a1df4549888d112623c447b8a0a8cff34f439a8d3e8683263c50e83408b4b24243e387c90b4a1972324c4eb16bd14fe0a78141021227dc297853e8b07134c2db87308a7f26dc3b88603161621b21a0c795116216940c9c1930af10cfe3b683910a7e0ba63cf8afa832734e45f0412f93ea27f41e983d707b20f6c58289f3128a064c0a7823f103620640a68141081227dc4db86db122e241c05489b7103227cc2e3812f1b2908fe0a7814d02822d6c4fb4197829e28ac0a089f681571b440554193808e27d2068c6cb145502ae27582a90c9902a65958361015209fa023c3d9008e02ac05083888157011c40c881b188e263c4f9892f07a60f5c1ec83db160a10141fa894500aa18dc52b80ab13e618dc1ed8c3110362064204898f125e0ba44a2896f12d226dc4d7892713ee29643238dbd158207d42c7819703ce07ac05285f509a60342055c0ab13e6102449780a50c9a0ab42f08b7b024e22d450e823e81572b0428784b913ee07ec44a8db31ba101564f98409125e276450b8d610c8e28ac3a68a35032e27dc0fd80e91b522f82023c98f13e624bc1e983d707b20f6c5828945196a263c4f9892f05d237941ed89b7135e27dc0c98c310c6e36f456081f514b2079c0f580a5008e263c4f9892f05d20f4c1ec83db135e064c618863714b226944a2891b0c6a18bc2c18daf052e1354324851d050602ac2dc867f1645011e52b8a2707a60f5c1ec83db160a26dc4fb848713e624bc20283f5128a08242f38be11a2a0d741a0833f035e071450c88d500aa1ebc0234a2781a203cc5134cb5811e18dc52b8cb51b2a36cc6db8a26996b27cc1ed83d307b20f5c5828cb5131e246448d86350d1226146d7866919c932d64a2808f0c6e30c44c7892f05d227dc6de8ac103ea19a40f381eb014a1a2448b89d31b5e296409788d701a207140e0885a81a327dc1e983d707b20f6c582894505362d843ca80e91162286406881af070632d252bc6371a222cdc0788a278b6e295a0c9c3d307ae0f641ed89b713ee121c4f9892f128a276450b87c70f9214fc6b081fb13b619a45d88a270326144c59b8a3509a6065a6f2cde513e5295e618863714ad379e4ec8b87130619a44fb4de5928a0f4c1eb83d907b62c1420383af136a1eb446c820713fa204c04788e1186218dc14d888f0f1713743c587f09baf27cc31483d307b20f6c4a289f30d1a32dc27485870a1e1a141a081c11bad378e4f98629125e31226f0cbe903c9377e2e3829a811b27dc4fa89f30d1a18a44a284e9196e161c34281e101d2079c0f581a3035e0232436c38113ea0a6c26d886c811f276450b898f0f8e1f24047499f9c52267a3ffc7a30ffe1fc26eec0a10fd530ee0618c3a95870284561466593e61a342f286649bb707c40f381e08c6f2eb42e3460d8d7a1cc22c1c91b0c6618d43178daf175a183414b41938a4618dc0c985830f762f826ecc9f311c6179c55781c506b9375e5f08664825f27cc08d84d3024e0c445ab85e1025e0a5c28e85828157160c6b58be103d202ac0ed44c1814213026eac9f30d22134c32f4dd3953236da58cc89513ea0c3c27487710a021bec2978647163137466db8db4824304842be4dcf910e09243604dcd86ce0d226e5c89506e636d26e4c4930a4618da6e3c3670969256e3c9895a923f207448f4dc5861a227a6e1c2d316b53706449888d0a5136fe0528ad69b7b050459c4ae18b1a219c5704dbb95d60cd414c4db9925e2cda19acd8f066a3642659c81319650f7644883dc9b6f03cc07b8d949b6b2c5c58d4c199c4e383c60c891e970b363c6c88aeb170a18526d9c0f101ea36526d8c51d0efd063e0c7889e8bd303c407a85e9167d063e0c7818a9a231e546884daf8f261ea43c64dad98862e526d5c48708f21a226d4c35f06ae369e6508a18841709345414205841608126c9cd93037e33026d1c76d147d13862708296838731bc0e18c709b431ea41874d978d7a1ccc26d8a8b951616c26caca1d11b206f43d185fb0535364e44789f509d2169c0ae8bd38c8e2f4a68acc391a29363635e857c9b1726fc1d64d858bf606f26c0c2b7053535fe48b897c9afb0d9c21d4d79857e111a6bbc7a312fa)))) (q (q (ReplayFast.packedGroup 6 0x7640fd84e90b861d6432387a9184d0156293899504c5011e4ec8a6c806727cc01983ff13ea18a41fe8055008e27f41ec83d306ce2f84442888307ae0f6c4a284e90f9a02344fa862909d21f340a7814d028227dc3b886fb0d06250461d84c716ba1b6c4bf89d3011d0236618808d008e15cc3b089f300660ffc4fa862909d201544fe83d707b628bc0f081db03f6028c05284010d0616c466480e90ca6195c1568341180623fc581852b0c99023639885b5011a1dc4200868301d22c0c0488341047a2dec0974091925e263c3be408d87b2011c6be83d313e60d9c5f083db13fa0154618873107fe27d427483fb050e024401883d713ee120c04689f709060f641e989f3008e0d9c5f083db13fa0154618873107fe27d401883d71bae29ac16886bd1b8e00145bd80cb01ca045a046c3511b9a283c046889516f61af406f80e5000a045a097cdcd14d6371a08bca370531023e4c484f88067015402389fd13e60f640478761006636f44fb89b7022e053c0a6814b02922d64623881b103211146e6411780aa27f4019808f0ec236f44fb89f307b6076c05180a5022e311c40d88190c9a0ab42224117808e27f4047876107b601540ed80a50066078408b81fb1b7a27dc58984070ae60d9c4f983d901720d4444a85ad162e14d411f859d1b962c7c285864a8173045c1eb83db07060d0444f830d125e370c47f86cf0c2500d6447853b0b5900ce023805513e6023c2ba876107a60f641b38287012227f4018827f17c20f6c4a289f50c5214fc0f081db017202940198035082e105414740b786261f0c6bd8849127902ae7038dfd163a383c4cf408f808e0f4c1ec8367050e02444fe803104fe27cc5f083d7128a02ac0478c471036206469483511b9a02dc05180a50066193401a82ad082e11145bd841513ee22d40a081f5045e0c54144408f808e27f41ec83d313e60d9c5f0894518461cc42c1808f028227dc4db812e811f27cc02389fd011e25141ec83d318460d9c5f087310b7200c414388851106065c4db89a5135e14444fb8735157a23740fa848705c6297c37786a70411065e4f98055008e27f4047894507b20f4c611858306ce2f8439885b51b7216e4202828700622214441812f13ee2ce40fa834503d6274c4838661143203a42eb8919032d0d1633486888513297c3774209800a1af20cbc2090d7904be2da8d94811f015402389fd07b20f4c4f9836717c222144418a8707b625144fa86290a7e13a461887cd0f721cc4097808f0d7a262468f412f868a26bc44980088157011c4fe83d307b20d9c14389f317c2221444183d707b62514203866f051227d46e386290a7e026c05287310b0616d42dc8db907060d040748ba9011f27cc31489a5135e0d1202ac9f30eaa011c1e983d906ce0a1c04889fd128a02ac2028197011e206c40c8054811f27cc3aa8197015618cc02389fd07b20f4c1b3803117c2220c61187310b0616d42dc8db9025e023c4db89af13ee2af40fa84870412297c19f86bc811f27cc4a2808e867f001437740ab93e61d5431989d9008e27f41ec83d306ce2f844a289f5196e2d7c36986d10156191c40c833f18461832039c07305310d164f984f915d1011e02389fc833305340a08b2713ed056e29e87dd10cd011e4f980470eaa0f5c1e983d907b625140ad8199188e206c40c8409068a05040a5814913ee11141c48b630a1e12e40fd889516322c144d98db50c962c7a1a2c1991032206c62389f3008e1d543b083d707b20f6c4a281e103b607ec05180a50c9a03141568cc916f622d43d7834513ee36f421f444587ae0f644a280a516f6332445a87af068a0314326443f93ea13a46054345936e322a0ccc15b087e0d144f9814113ee05240a5814d13ea18a41eb89450a7e1dc46d884e90d0633240cc86fb0c3a029414b8b2b0b8e1e74581434593e610fc4fa862902b6011c3aa875f14fe1d841eb83db128a07840ed8c3103f6028c05285c709d21a0c4a084bb0ca6195c58180e918060d046648b7b070600043de83450f46193428e87811786162c2cb8cfa887f056c4f980470eaa1d846de89f7087e05345ad443f87b627cc02387610eaa36f44fb815b1b6207840ed81170a16192c4c787610eaa36f41e983d707b20f6c58281e103f626cc0ed80a503e218dc4fb89b7162636c420283f5165225fc48382d30b2a111421f8d628b2b1d7c3ad8d111b5e2c6c3268dc10b29192e32386010bc21762285c3d707b6242c31a862f0c96102459d800106822dea0adc9f3008e1d543b083d707b625140a781e103b630c40fd80a3014a171c285881b10322ad44b784090c26056c66486f68a17142c4f980470eaa053c1ed8ce90ec207840ed80a51862171c11f89f50c5207ec3af83d9128a13a434189410f8e12ec58181bf0c9a14740ae8bc3099e14044498b2310f2262441e82bf185d142e4f980470eaa053c1ed8ce90ec207840ed80a51862171c11f89f50c5207ec1eb894509d21a0c25d86530cae2c0c074892712c225ac516850b1a451bde156864c82b727d40ad886c8c2707d44fb86cd0c99142e6ad8341819e227a11fc3d707a60f641ed8945160a101c0fa89f7154a1b3436786470c9a031c3d48afb098a1ea44688a830a162efc37b419383ee02840ec417389a22d72097c9a51312379a054cd7b1a0d011e4f9812f0152) (q (ReplayFast.packedGroup 6 0x180c5854c2b936e30a43b58db31b6910864da8d52877b0ef42104c299ba628aa613c8c916f627f25dbcbb70a7d1a5e34b869914152f261298bc89847042c4054c1d9a962e7a60ac2c70f670d6447644cb899635ba15ac7b305693026274877116190cde6228c4d108a0cda5ffcd891b39173662285931a1e067c4d542b58b9a228a157cca1056a0aba5cac0f501de2e52376c6ed0dcd151e4fe836f0a8d0a2e00b801318fd09d6439827510ea0a2c66f4bdb818e03b461340d18eaa03425e9c0ed0d9a328a4e2cc2313f9135e1c9814909ad109e4e2842686db0db421349c7938a271a279c36d138d10662798418877b13cc1de49d59abe27525dfcd5f1ae92e7e6af8d72812b025461f4411992610425c4cc2b1879270e4e1848713ed194e0a386528c93276432445bf983a27da121c2430b7d027e04f89fc96eb053c673471b8e3627f2543ca8713f9023635f808c96e735e44fe495b9022256a5b5c0c5187519a60a3866896c30e3c65d4a6f81863052454c0f51151161e0fa858694db03ac5b542c1858227ea02bc14100ad1b5e0a786d6946b29bc4fe4a318a36315a476ca3113f90b7644182dc8d8f323c64b45738d8e180451a435594da15ca18ac31506a923164628572901b23b4406422d845a22d203bc06b00ed14e63008d8a8a3f14e428f499d910a26724d5c9ab10192d2e4fb847903411d3e3ab874f0a512d1e4fb814702da068a593cc7911d129b653688c4963f17fc1d742af855e18623e2c493143a1f1414d4b1993ea1db40ed4b1793b232ca557c0f31b2d1c6e163838687971c6c1e540b98f5a02e208cc53b137e2c5c2d68119143a2abc46c85fb0f4a1af2535cd7114d62432588cd8914d635ba580c531116d1ede2ff87b695171af454586c095f7174442248ed91ce17244764af7858e31ca570cc9d1985259e4cb896715c12ba610386bc95cf191c573453d973637ec7098e0f1c4e388c4cb853c8a6f14dc28647c58f4a1e543e24ae78f5a350a561c26106a12a964fb89bf0a761dc4301870495430c2c21b4a899a923572543c253068d29be169866e8997346c2654a6d8f8231e21a7c9fd057e0d641a74a6394c60a52535cc771ac9298e56c8b6e94b314d458c433393ea1dc419945018ee21402433c4db0b6114f62c6896709e6219c20c853d07f116964fa8c6b0ee213a418785a51b5d107668985bd083928564ec811c8a8b1514537829a86072a2418147c19096316a1e8ca1510190f3e70d8e1d0aa60f441e787c084171e8c10588d88e5731bc3958c7094af23843d188d89457040c07980f716c1289e2a48e12847f0dbc129823e944b2b2444682168cdf19bc4fe48039a7a200c69f4a158df623b2189c6b50625202669e8d3f101231024d9c7a916a9268626e8184824304842bc431d8f5e0c724cfc76103c117f66ae8a631601132e698879c866f15cc2e48c78866717f466042719b1e364419983371411082e138820a83e727dc0f984ca93373244208496f93fa252e1b980a10706191247bc0a5070623da43fcaf707b51876036887e86730ce430e40df944a037a485cc29187923de0518b7b0ff72d3c50747bd888610f23cfc075034d1e766a38d5c8f1f2654362897c86f70dec50e42af855e32823bec80b0ba1054e0a8815305291d264fe82d3068f0d1c4fe426184c227f23a3c921154224920ceca450339027e1b9809f0c891cd62e88c4e8e3b01d402846fb8ba2225a191c2bf09460c8a37bc5970e611bae6c78d9115d61872337c37301421912330c9670caf219c29e465388f2105a325c8ef02ae240231bcd1d1a6118764408b748c2727d418787468baf0afc1a845a58f8e27d432385ff18d9167644b8d0e8b2b351c6ae8d6e8b172f8c5bd417b8b6a05ec2d845758386001457c4573989e31645db8c631a5d0c9e6c18a7286470c9c19182330dd5159e4c789848a7f32341e5450b96f22e342de88e6898f165c59189891305130e11b88b4888b094c61c8b310509105e4ff8adc882b1d24406440195ce2f6a1fec0a116210f6e26189fc87b3276450b43d392ae388a1a2ccb113e90c566b88d8318be2dcc6cc43138c022f72172c567052e138c188428f968e0a5211fc2d306c2026c1a942099342266c50541db93ea2f4c274888f195106ee4ec89b51711065e477890082fb1ad435b829682971e54458411d932a2ffa08bc4b50a9e31d205cc6471ab102463c78850811f31bc0dd8c70811b053c35c8c0903b100ce019855f006615841ed850f011a07ec4f983ff0aba156c4fa84e9128a170c3ac8b5d0c8e36ba046c03313e602340a7814d028227dc4db86db123215745ad8b5d0c02163a046c03313e6156c2ae808d123618bc2048b5d1b5d023604680330ac2157c56089f707b615744f9808f10322d7467386010b1d023e4a283d3011a101c01985610abe2b044fb89b71b6e0f644fe812f0ab21d841ed81d9023a07c40fd8b4b158615742ad840507ea27cc04784d317c2135468a8359050600b417280b90c8a22544a580910d9a13143238dae812326cc325829b0a5e12a463287a902fa1c74541898d0e69023e4a289f7136e36dc1ec80330ac227f409784b70a4627dc019855b13e6023c019855d098a16946d7408f9366192c14d89f3125e36bc09385e10eb1023601983db128a27cc4fa86290ac2156c2af855d0a7e) (ReplayFast.packedGroup 6 0xf9c684403d93ea27dc20680e7024600f4022861900fa117a4c6c9d916bd12462f084909313264c22789808af71cc42c0857b00de0d9c17649499aa227f241ac14101f2033c502477d981a27d44f98bfb11161df2031c14d089e018a332c75d0cc920c603782f08fbb255446847c1843208c23c6c9490fb91c761aa853e8a7b27ac29e42b99b3623d2158c6bf17010abe0d581ad055e0ac415c82988e1f17ac608404f80da013c17b4257852a095c5b48bea85df27ec5cb82ee8d2b31345b28c6915bd17460748603033504d634a813513e916762b084b88a87225445e4355881e26a460b890b189e150c1aa811686f728741bd84dd0b5515e62c987c08a5b316c4d544d5911e14c442e414590e20512263c52d064904f660f8c2113e6222c4fa813d1a5d10ce3658a1a87972dec56c8cca867f1eb444787ee854f0b1c64a42a3936e14bc3874233988a27dc62d85c90865067e62289f718b617242ce4117881e26a460b890b1016174419b8c450b260f2c0cf88e88087010c13389fc808727f43198a55054e1b4c368814f13b21c7444d89f7150e045c119855f0eaa29c40fa8a5f0086121c4d789a5093a0a8c39885b90b76131a021c71d067e276452a898306de0a9c36986d104660e641cb8a870eaa157c1ef864716f604bc32283830552010c01684eb09aa1ea42bc88350f190cfe38e8233188e0dbc1cc839716f612e2153c71d150e08cc2af8a7107320e5c3198a5513b21b6c1b789af113627dc243875503ea03fc2c181170e9a05045bd87631b8e297c5b185c70b1225f425c898d054e0e0c2ed802f067e0a6a38ec233080e0f9c69c44c7957a191c4a28926854727dc26a8be105060d7c22082a30e390a9e4c48647128a249c4958abd098e220c446857b1ad6135441882a70505337e1e7855306c600c2277c9f701ce13ba543ca5513b2226c02b89f694d31db45344a5584660e5420380ff07ce0f823a4c37508e621ba14fc1fb1a2909f64fe849919bd08ce4fe855f13b21d546a98749131e045c543897d1306279c0a789f7090e35e42c181f514be0a7c11986ef054a35f413e429f8e92263c4ec8a8713ce25f40a789f70eaa354c4c18d7903ea297c1b78117080e29543aa855f0b06001414f827c9afb1e54682427d9afa135413e828306c6362a6bec55f0eaa1cc46be860c9b170fac59b4d7d8b2e24cc4514d798e92263c4ec8a8713ce015c4fb445b88b612526adc36b06a52a1e3aa855f188e2a1c2c1836f125e356a68fc76b0d96318252ac89b13ee347c52a4d5b9ab62cda6bbc4eb12f9295630c829900ea29526bac07d0b5d11ae23581a29ae701e46734d5f925e228a6aec54b13b91d263a48d5d13fa263c49787550b060dbc1698d5b09f935762b585469ab7157c3aa836306a1354e49a899c85470a8c1574aa995e632e414d48a38bce238c38f41f183e22aa2153c2a71145209e1868a20904b20944138a929a8f1e4c5dc4d3b8a7627da27eca1d115a344427e4b35966a0a5a143c67d050d195610688ac8c1b1d543064117822e099c4fe417382e629e208bc9fd022e19541cc836f00d203fc5bd84b907b60e0c13c8bea999318640c3465593b20dbc664822b131e2a4c32a8d3b00ae27da32ac7550abe160c68288e311ba287435e85230b8e0d8c3988885110619546a38c4706a1351e34485110ec6001c63b883a9a3f006468f4d3b9992276444d4117822e27f252ac89b04ca36ac0a78050945316ac0bb837a822f101c08b8a551a710d1e3d48a6c822f33246a386d1029e276469d889b06de08ac5c7898f11c6238446e8117045633245c789d9068e1a244598d470da61b4450b8646822f1d542af81f50d7a160c52f8731143a13542688655056e148c2e3836309d62d7431588851106000434483eb0a22229c3b18007061a28a45bd81169a9325146b04cf9828633e2548c5af152216a20a2c295028a33e26a3ccc913b20dbc2038265188e34e413b83509a7733244fb89d9113531863aa8c60840308044fb4d3981fe0f82697c1350531348e49788a6974f204c5d3428b88fe080c24e40d5819a035414541b383662cc268fc299088200f414e4d1581d219e40914cfb8c760f82678cbfb08ad04fe09f8e1a99db179c47188aa99d31344398447188e22822568cad100890dee46e88df06f50df6238837c808b13b402285a699cf27dc23b80e7033533960698298976b2ed429f4457901e242c22b8b88999333244fe45db8bea176a29ecd7b062a256447a84370a79337e1bb8d3a99930b4c06889f71992099c2af87550b0619a4497836f166e0d441b385c69993099c3a44c7986de0d4a1a3cc47068d2f7663c84108ddb268c2f186ed17b91fee3fd829499831c542e94a9991b22a6446a47098a761c2265dc76b1b6932de6a589d4996b2de45c6850b0b7a32c6687884b0b9932a664788a6986710cc61948e78b9a239c4258d0e951f1c0c3858179151d328e0778614992f0ab45bd4c9388a21eca648c1fb0a1d3236365897e951f235c5858a8f0535106657c800303850fe620c83f898ff06bc6b14c6d828e2ec25aac7ad111e2d523e0c8e90f820f2a632cddd13f92abe0788aae8197032c14c4c579b3210da620cb7b0aad30fe5ce8d34987b366c21b428f8c760a3a61dc44f058613da618c793170517763598ab30dcd17662ee85d8985f))) (q (q (ReplayFast.packedGroup 6 0x27dc117c2d30ca504764fe89f301a227dc08e80a5014608bc08e89fd13e61d542b5898d0da21b4c05280010c9908be14a88350eda075c0ea834101d2312c274411d83aa27f44f980d113ea27dc08e81d311e220d45bd800109d615ac1178b5d052e0724026422f855a08f45bd411d91e227cc068875513b207540e9822f132a1afc293811d094a177c21a422f9c0e23c460789f51a662de420789a9012a002c4fe80a1171a16f45c08c53135a27cc0688b6517f61c9462d88c50822109c4fb87550ad6160c31989d9014602946d28e5b03ae07540e98c450b9220d444b8b7b11d200045ce84eb18c21b6c4e189b50b9635ec1c184630f36087c693822f07e21c3469a86ef1a26337c4e48019003a32040188d1b082a35941d983630fa634c4477854b173e144c0ab879d1202361c2ed8959062a240c4f1861517e223d449e84390a9237f44f58e13183123c64fe89f3014a031406180c70c9922c61b783508e1b087c6f2803319a11bc60668d408af3033c5b74577987627da098c1770b5604c414d44c39ae627da24dc48316d90b6e4ff829505b6118e10f84c2887f11d424d410d9032118c40d810d081224bc4908944822707d4277410d9032206c2318409125e04344b98798821b09846238d290bd626443ae852708f610fc50f85270eba17ac57689d3139a24bc4c887150e261c5c47885eb15da1c4c38a89fd188e149c3ae866f04c2206440d8409125e2644667859d02262a341b3810d06b222542bc85770de22afc14d8795116209cc38648f18b060a6c3ca88b111e22b245918c96887f27dc0a08819103610243e48647159a03a450c81fb03ea10fa64bc8831785287e40c881b08c610244978798821b27f41b38819103610242f5858f159a044c086836114f124de050838888c727f423183610eba0d9c29384b709a22d7425589f50bd6264440c8c9d08f6206c3178c9d159a0c4c07489f703ea22a60a08a1888c7311c4fe825d069217ac4c889c5014e1d742c18463126e0f9c50f8e0b167d118e70680ff138a27f4623825d0692029440c881b1c221d744fe80a50146029c4388463115213445f08b5d00d2325a708c3e10c9a00cc156822b16f6087c6914e0d988e27f412e8349014a206440d89f509561932454c527096e160441488a90d79382e41485c6943f24dc453495392a61422246c9f509b61a44246474983f2100c3a445338a66219442e412d93ea04ac50f812c9b032bcc6c0813c965b05345964e098c6618a41828ccb13e938164a2864712411536647854d13e5380e4a28a5697ab27d44a78344869f27f41b9834e90e721cc5ea465593e617ac4978df1081219525c9c4bd1725380612e8d389bff27f412e8d289bf30fd42028a089bef27f413385469beb311c15f8b5b13f537c62f5892f14592c1e4c9898f160e0b1c4fd4def93ea251c1c04ded96d2155a26ccc8f124d0c4626c83109bd72c0c42d4de9808627ca6f3cd8b056534ee0fd81f51a76169a6f2c945123937460ec8ccb1ba13776129849e9baf27ec15f8b96833b06740cd4dd3878a048a6e8c1fb161a27da6e1c9450fdd36e647a8db78aaa36624adc7c712b5159e40985669b67270c23a88d09b5327cc318865c92a325446d44589903616226d4c8930a112a8e4fa83ff1545366e68585809b2f0dc417c447188ca11c201bc037052904765ae811c98db12f436a45178a2e14ac1924b3393ee008400c81410de51df6207877c8e4b2ccc4f9431f84820c7a376c3b306a1027e4fe8383013d09fe63a822b04fd1ad62e4872513ed020604a8bfb062d01c604080708af31ad4376418f9496063a08bc579022d1fee1c187fa94bb051c52e441b873e31b21aac41b06a91c7620d871c929b1afc4a64cf18eaa33c205cc0c301712e5e5cb89fa8ccb19944f94a698abe29a206ac00f01a9147e40a851e982b30544fe4af795ee27f25cac0f7172906ee40981ba9303260455b897c99f30e6467c4d538ebe354a1a6c36706990cee19d8d8e88af115c4f9406d80da0bba00ec01d003204f26c5c023003e04f218fc483063d044607481110d09336e3148788965307ec3b5819a810727ec111832b149d016e56c8ac0804f020c013805a8a2b287414d87a511a5131e28a84c6950f1314594445b83d6116a49ac755150d104e49a898b08251dfe27c82e2890f1dfc19289f700fa07d4243819a98d331a44fd405d80ba336a6bcc5b5178535ae4998b22839301f4277418f839207440c74ae98b1e17844568a2d15d1356616685f299a7262c6694d518bce0d7266ec12b17d63372697c92f09f9104e3af84129a2b27ec11485ee82eb16d40ba85ae9a131d843aa81de929b27644a64b1f929e2c7a48fce231cb6247a678c7611b791abe07b8c928cbf1abc32f4c6d88ee31b219dcd9115d60cea652c0f701e6251c6524c938d7a0a6c29885ae991b03fc60d8b049833381c30b8c1898d308741764b7793e61d745bb4bb39766028c0528b7b10e2281a19ec9fd04ce2522118c21b046105c64fd8455067a05c2624c7c91ab102e64a280b8982327ec22782c705d907ce4fb814703e502164a28a9c80e30884038808497d704ac0148122972f01b419782f0970333c44f94adf93e61d543128662950f27cc3128c4894e317ac4c88a2c834b06944fb4a55932225fa50dcc9313f926ae4db8c8c808b) (ReplayFast.packedGroup 6 0x27ca242c36f090a01f426444858ce22db21bdc84309090ca623a8bae85e302844fe42cb846227d444387c70f9217c44f942b1861a22aa14fc8e30bf22352146c2bf05a60b5c4fd828c846308c44f9428d93b22702118c23113b20a340218836851b31dc4fd4231823a075c0ea81d30ad627f404d89d913e618cc3aa80d113ee08c4070889f14320c344a28a1712a209843e487c709d631843b1813713f60afc1ac83511692293c11581cf1a4508c62b5811d13fa028404d89f30eaa276441b8633125e028c0528b7b070609bc00089451a920f644a88c610ec608c44a887550456087467689fb010e2cdc5c7828d023508c645a813713f60d641a882fb0581073e0b78c86826f24bc4c78d530b06046c27e88830e7614a432385e11159048605180a502422dea09ac13713b203740618135131e2d7428e8487130904de09a86470fde2f6c2b4413593f60afc1ac8082826328640d689f6825326dc3b5811511b5048610e87fa822b238408a411b94662cda08ac8e31b69021e26e80870fe21d0439b8129026e2d5a043c0f309ba04c43f84063911627ca01ec08713b2018c3fc856703ae07540e9856b111e046c39f87450da61b4451f8647000a1e8401e8567010e046c39f8a3f0f421b443698647111e29f463b8886807b27dc08a803d1b85046e4fe89d90ff227dc031874f03aa08c408d8005010e223c4fe80a3014a04744ec87f913ee2ae403180e70e9e075c0ea81d3039e208440f8ab70652048403e84c9026a2fac1ff883713e504d64f9892f0c9a20dc53882ad0bc209bc5518b7b06ba04d42894231936a25ec58389848243207c410832913b227dc073845f035a04843b6829e824331844f9411b93fa021c4ec87f913ee2ae403180e70ace1d3c0eb81d503a6368c51f86bd0236223c4ec807d152213b4256883713e5046e22f81211026311c4fd81ad02362dec12c8231053f33744a283ff159904864fb80e719ce066c4e1897a822b13b44a284ad1239021e05089fc80c727f456d8ab90ff227dc2b3874f03ae07542b5809b0142018c4ec89b5010e04544098821103e0ca408d8b7b04b2223c70183ad1592324c35e873f0e6e13b41ac821d13120a7c17686c70241045656d874f0ff227dc61d8114824301bc2e5411b903e20841568a05171612f418689ba822b26d405089d90ad6260c36a898b0e7e0dea043cadb136a2764050856b058e0b2c15389830e7e262c1bd406381e602842b3856b00c61cfc3a2873902362a2a031c0a113b2214c4ec8adb136a15ac0ea87f913ee026c05081150006073c043812100de0ac44b28087024201bc4da89d90ad607543fc89f715b6026c05081150006073c1ac80631042207c077811d0ea61952031c06313120bc460842b196fe0ac44c9806300920d6458048538daa16dc44784dd10a62a42580c22318210bc61118048810f27642b5811d15b6026c050811501de0bc4410881f12ca021c3a98654810f26d4153809b0ff227dc0ea856b039e262404342f1936a0a9c04d87f913ee07542b581cf16fe0ac44c98087810e1d544f9408786ce16dc001808709a627ca043c5810af601bc03182f1010e012208ac0f3022a2c5a090c0f30ace15ac04d80a102421cdc2db8be715152b6e56d80a113f92b6e4fd856715b627ec4c789fb1886204a56dca3f0e7e1d0c6594ab98ad627d44fe80a1157227d44fe80a10ace31dc53e4ab99632031407685f113e529f63b689fb1026263c6218a3e926b2f144fb440d881a27d23fcc0d113e5047e08f87f88df3225457b465d861a19722b3c56713ee14ec3b586f915b61b2a37cc56713ee26e2206c40d0245159e2b385f5991e24d22b3c56703ae074c37c89f28acf238c3d6894511aa07142fa45138ace144c4fd82311312012237cc9d9106e2a8c35485f593e624bc31987550df1086e10d822c8bb317d42ec4935926a27ca354c6a913e5267627680e90cf62e621bdc88f12a229f41bd89448e9f1d3c4f983d912891e964478ab88e9f1d3c4ec89f3106d1d3e3a7890912221e944ec87c90f8e358463647a58e9e27645d389fb136a1b444c4874f13b22e9c4fd89fd06b226d413082ad1a562dec1a8806906020bd23a7c9fd0f490a36441828c822b16dc078873f0e72045454543f18a460fc2146c74f0a5228cc146899c9593380c51f47a58146029450189b50f4a028c0528a03136a18ec0508ac8959b1d043a18b00959325145648acd0e821d0c580c94312452b364718a3e9593251446c87ac8f4b1e9447088d9128926ee4f9892f09a236a24a1c92f13e5199e2f586668edf1db4557437b911e0dec21043dd93761dbc4a183dc957f251c6a74a1f8c8e3792069c0d31955047608e89f286470dbc191411d823a27f405180a510e2276441b48478c663182397c1b7108e1cba08ec11d04c227f412e89d91bca18cc4f948f197de27d221fc44b087d03661f38038819b033406c48e98b7a1c92462c3e7160904762b5811d11d227f43e387c909d623144fa89fb06b208a415f835111e227cc068883513ed23c65bd8a0705f6293a474c9f313b22f1a462c9d916be1d544f946ef88960b0c377470d87ce101c1f046ef88f210f22e5cd9b1a89144e16c8c94886b08a43ba422793f60afc113441187ce00cc1f043f18b6a21945804115822a1cc208ec11d13e627f405280a301a2)) (q (ReplayFast.packedGroup 6 0xd72243c35913f910ae46e8584884b136c283428d89d20a32209c9b90e1110361b982d1097109f64fa8c0d111609f21ebc69513350f264fb81410362068a1e2cb6919950f0e43284d4877f0064010804886f713ac53442e785ce00c44ec89470c7a1f8c26c42e798ee27d44fd8de905cd01b6251806d05310d6e3be88968677270c215855085cf251409a89f2831b344463b89fa831727dc00d81ab034a017c0c582e703190c8e294860a85e7356419d42cf93f60b3c50642f19392272c38c8d3485bf255463542cb881e202a148c9f509d21dc45308658851b223c2d9427d982e242a137c4bb06b63482126c9fd067a0b7c13e424793ea1d9c27d40cd87260332118ca0911ca122a0c8c17903221432111c38f1799075e0f781f91411036612a80d883ab319c63e41d391e623e450541c98d1a0d720b5c7670eee282a090c7710791016660f8c210d3e1a945054031806218f40e489fd014215ac3b6873300b213a44a785ab02ee04840eb8d61131a1d5c27487a30b2e05ac14d412193fa02842b580310eda13a40bb894f03921ccc00481211686295c2ff85f90ef1048611189fd0062253c31e89d9014215ac3b684e90b5616ec0bb8b21099201f40e4805903aa074c60d85f51636091c12682490462263c4c389fb1482048449382ad0ce21f245784231844627f44ec811d00620dec45782f112122eea111c031128e04d44f941d7925224b42cb41cf929e23c20e4c0590f5105ae2fc893f0d321a2a018c03113ee03444f941298ae627ca018c03113f9021e65c8d808063276408e89f300b215ac050809b0062074c0eb808712a21d5405287a913ea07546a98129103605ac2a0864c82d7160c4c780e9117e232c50c8b8f104a06c4414882b118e046c6b58bc282531d542c187a90f4636ac0948aad0fbe0f62094cb2102521cfc52885a70b5605dc36084ef0ef605aa094c98f130a232c45c8541025100c602c89f3155a1ebc01841c18c7630ea0b5c5e7143a16ec4a88b43138606840d886210d4e144466989cf08260a444564087955a04d43d18c2b0ed632ec46088cf095a2a8c2f386a90c4213b437a85a6806327ec15f813513ea24bc06883d904c20d641a8808707ae00c2043c9fb06b20afc08e81d703aa074c5088b7b01c2281450c8b49061a293c11581cf114d00c64fd8359057e27d40eb81d503a6021c4fd80a3026a07540e98b4901b603842518b7b13f60afc1378359043a28441ea8030810f293c111821d16f60384043413193f60b0c22782ee825b14ac14b41298eaa2a4c6af8d7d0b06183435e829b09a2148c2e38297105214ac4ae873f0b59009660080250959021e5f58cf680d30efc6e94067928e336202eca1d1531016602c809b13f901660988067138623844718231038201744fe86bd0fce028401e81d50ad6121c2d7805902d501760e08261026226dc4fb80671166270c47088e3025227d411881d703aa074c2b589fd014a028435e805d07062dec034812d09da1b0424380db0392021c50e412d83821f243e384eb13b20a3411889fd0ad6074c0ea81d7025204c403388b30142070447188e10d7a01745bd8069014a0e0c13089b713ee27d43a0812d01b607240438a1c825b27640968122851b211c4f941c98e6e15ac15b836303920f542e5803100de148c17941c993b220dc4f9405d936e270c4ec805900ba121c03e84ed0b5a048c3a0812d87ae04b20e0c13100ce22cc1ec89f282d701f42c54131826227f209ac92f0a0504c6118812900ce04c44a288e111c627640eb81d503a615ac05086bd026a234407489f3090e20dc27683d7024504d61df83c5024613b42434131846204a4033894511c2237447183c111a203a44fe813113e6028428486bd13b210ac4fa81d703aa074c2b5892f0a0603441eb8a5f02462fac27681c90d8216bc0b5873f0c8e109436d82ad105a01a45bd4131928a0f644f9406780ce04c446d8944826326dc4fe80a100ce04a44fa89d90462075c0ea81d30ad6251446a8c1b077e0f14277812300fa13b42d38741025b0f0c491406793fa103411881290596251401e811d03ae07540e9856b014204d407489f513b204b414689f70262286403384e112460f5c4ce8beb19ba121c19180050b6e16d44fd829b03821c7a09ac13501a227ca09ac1350c6627ca09ac0e91432276409889f51246249c1eb87c7024633746b084ed000a121c35e85d90269138631989f2881b24bc4f943c3925e27ca146c36f13ea0a3454c876b07862b4420644878b5616bc03e8b28859708c44e183c111b225120e4c98312f6334c39f85aa825327f44a3856b01421db416581c9059602844a3863d03aa074c2b5812883930a7c46a88e10d8213a2094c76d099223c409481c88597028411881d503a6180c4fb82cb07821dec26442cb814215ac0e981d50eda1ccc274860313ee05dc2d38a1d0ef6270c4694231823a075c0ea81d30ad608c44fa863d128e0b2c14f8cd513ee27f405280a301421db44a984e101d2121c44f89f3061a2e2c2f6892f0cd61a4c0bb85ab19a629d2243c76d052a000424384c889c308c44fa876d128e18f447844878bfe1ccc3bd89c311a6238450e86c10a561382242c519166d0b2e1658485131e31dc4fd4485846227d416589d906f627f4178c03d05e207540e9856b014a028c4ec84850ed2) (ReplayFast.packedGroup 6 0x61a1e7c9f50c520e021dbc9f503ba02bc3b0894713f60edc4fa862909190ede14d85d50b8e342c01684ed0b8611fc3ac43b5872e0e645bd80a900ca2d9c287425783ea010c28741e3872e0e645bd826707b502b61db83b513323322054c267072e0e645bd83db0282099c1cb839916f60dbc25c825703ee2e3429681f5181a1b1c33589f5111602b45bc85bd057a1cd40e3800b135a07ec1b3806f0f7a27ec133839707322dec5b183951cb60e347038d6507ce299c1c18da503c6251c01784b709a6342c1e786eb1a2600b442689c709da12ec340860318b6318c2e487090d32152c054806f13f626544cc817f04c622640ee40a9988a1bec5938d1b0d3e30744ef87cb03962fec642823f078e0de42d58b1114d636746cc8bf111ea10e42a489eb1c2602ac4c78dad01511f2e4fa8947071a27ec0ee855f0c4a171c43689d904d2211a12bc0ad04ce0dbc1cb839916f612e41b3806f16f6342425b8d0b04ce0b54533838304ae07640f2802d13ea1db431284ed128e05a4137426984c6257c67f8269107d1ef615f836f18e51e8613384071a711e364fa876d0c4a21b23c3c1fb0eda0762017c107005d1df623887bc805327d407f8b2f005230b23b4c1e11b7e143a3a7c9f700f6215c5228b448e830b541688741029e1d3c5b481fc8eaf191c54e474f93e60afc4fd874113b21b4436986330086287a3a2c9d911351d0616a82d116d20afc4fd82d305ae09944ec83fc881f103c4858b8914860b2a0fec0a103fa0762386c89511791976704878888e7119c2398b3082970a6c50e814a81931974064453f95f6338429f85c90e191cee5c685bd05791ce65fd862c8e6f263c08d8b868e5f158c3aa87ca8e4b21ac58147218cd62d922bac477028e15d238ac2cb0df51c3662c86fa8b3f2824650859e8e1327dc62d85c918c62f7237acd13183a1acc1598d311b1606dc68d87351769042e085890b1712290c61146c78a5a305c5c4827d17fa308a35bcbfb0af10f5e49d83d686db196433589ad16ca0db2242c81b09091ace6a68b9e8d5335345df46a79a9a2752352cd4b177d0bc65ce82f08d3f2e7469b469996e20bc2338cb711a6d14fe63d853e81030204629400b8102002a04ac09518a119ae04a8c528cb3025400546578e4a2112316c725112d15e63928c4e881f103c4074489881e26a2085c10b101d03764fa80c501da03744a3861280ff299c63c406d80da27ea038c07f00e10d561c688c4822f0d5408b416182c2122226cc9f700f62f3a206c40d13f90e1e1c389fc88c713644fa43bf803e0efa21fc1430af10946128846285870b0c21f460d85a637d22d9c1fd1a7515361f3854c871f0e3c52e409d8d9a326a03bc09d00ed16c606385b28ad3206c2b440b383f601f405985b087bb275c1ee40b9818a02e2305c8111861035607c80d48a3f1adc28f45df96ba26aa1ebc9ad07ad164e1628b668aff1b9437084b286db266c1b643d787ae0db229ec9f718b617244de44658f9211920e7c1cf13e914b608589a88987276441b446589c629ba0eac9f718b617240ea445793ee316442581d4811f023c00e8cb90e5d10ce359862d0bbe326a20ec71507e10cde4ec8432841b10bc2618a02833f19a46f9411b841a349c5fd8317012a002c4f9897112f225d46d289fd102635ec55a8c4708ca14b4642857f0136029c0508b79171a103c474814d08ae313c62981c7135a266c21385931be604342f08d13188a0cdc5b8853f05e2346c69887d313aa182c4fb8c5b033e172447785ab177e361c4f181890c1a381c248861713ea303c0fa8a5f083a2ad47178cf11a4624bc414811a883b14f44808bbd083918364fe80a3055a17840528a0311ee08ac691460b8bc218bc64d4593829a0ab45bd839b16c22b7465e894511a21ebc3cd457f88ca27cc317897913e611942c7897513e61194296857f029a17fc3008cc513e915fe4978798891303a42ff860113ea27dc0fa84888a5b27cc4ba881b1032311c318857f13fa026c3c3852c8aff206c40c89f30c6211944bc897513fa2ad43aa814d0abe1d342c18d1f03f627dc23c88370cd21504074877b079235f42ed86bd0536171c2918823116d14b65958de488cb206c40c89f316ba0aa432642db88ca1ef211fc5930a5908364fe823f13fa094c1b78c470b3a311c4fe825313e6206c40c860b0146029410682db055a1932106c81b13e620644bc89fd188e182c05280a304a60dbc1a883670b8e2ad4204857f103227cc40d8409156a29fc2688b5d055a0b6c49785e1115a300c106457f925e18342f08ae91a4620ac2bf460d988e206440d89f30c1627f4052864c8c1727f41b7864480ef0b2403b45fd93ea25545e845f58bfe284a296ccb10a5917c6130834e8bdf243462f45ed8f1a195a2ecc9fb057e020a23fc9fb131e1e4c0c142f988fe0be216fc2df13e9046e2c1811a8b6703b425e8b828b5b359c4fd890d1b6d047e08f87ee8b5717f43ce43878026003422883868b171ae40868b5a8aeb113c1cf843c8ae71e74544871911dd15ae687801d197215d22b4c6cf1b61159e4df8cee85c72374171451393f601ac2f74509912a0d42281c25501fe1c32266c39f09f50c46266831089f7053419444e1937213144bd44d9868a2a545e844c98e4206c44fb44a39b1e21dc6c8432985860ca2245c9f3125e))))) (q (q (q (ReplayFast.packedGroup 6 0x9c2016c6a5005a1aa22e1c6e30946170a09fcba30b9e2e82023c13f008e282a2eacdc11451174e31e894f1239170e34b869c8b5b0dcc60242d785a60b5c4ed44a1898627ca18ec4a10fea225418e45ab9a3a34c42d544c998e21324637459f8046008437e455381de03c4404452d81ee040c40444f18032006c37e44959a2609c223fcbfb081d11b6657813c88b327ec6b385551a0d0b8e49c892905c5115e1f08c6288a725146aa4437936a330a214c25d04dd100e2b98d6e824b13b4074867b0249100623d80e911510f8e5bd83da8397316c0e589f6840f1eb44a288d9040e0eb21f0cbfb0af10f3e55983ce87a307d401e81e48373318c0dc4017802e00545a78a1a879f174c14d43b78f3a1aa21dac25914210e2e0378c6884e3346c138402f93ee344c679802f0372346a18ac9450ead072e39a81ca86171cd457d42dd93e618c459a427985ba14a2139c06f00c909c634f802e84df27f415f87b284d309741ac8a0084af2514321424b93f608a422582f4848f18b46878d13032e379c1e34237818a031c39742258e6e226a0f4c26302f60a6a0f1c2c706b22f220eec8f51af60c2a0e7c9f718b617241e841cb98c606e62e48ce080e701cc47a418f909235ec6c141878f52047a0b9c457188a1a520afcd1b0ce100ae4fb844100562cc20a8c0ff1609023e687808f101903ee68e8816819f04f439a40af83f61dac0ec4099819e046c4fd8c47047625944fe80990f522dcc0b9894504ba27ec1ac8351075603ec0a88bb1015e36cc11480e91286057a0b9c00116f5057e6e288a6819f27f43d4800104ba29b43e38bc113f60b1c1ac871b06a22dec1d5815f015f27ec1638bb105fa293a055c9b709e102a6428886b0535026604c89fb02361f1c6d7409993ea27f412e82c706b20d4444a87c7136501ce2f785ac80ab27dc03981a4808f386c47d8e1c807332dc01686a68067103c13e8bfc805f3074359802d8e3234c2002c9fd000a27ca015c07508da06e40d04005808e02a4002802b02820262015c141005a0f9c02a80470f7a27ec13383e1006600e4112821f0b6a148c15b822b07c60014017836f01560d9c6e38351014e2dec16b86f1019e110414c862b1b3600ac3b0875d0ed2167c0c7838b1326220442840ab93f608ac2e380a716c6263c0c140a983d6116424a409983de079c0f04039805a0f9c02a80470f7a27ec13383e100661e844fa83e30072251c5bc8005005e026401683e700aa011c3de89fb04ce0f84019822b0f4227d43148039128e00146b2836f014202940538b8d01520d9c441888506a2344c16b82d10706213456c80ab132a1d744288583015e1d9c54087770f720a6c135827310f22af43bf8a0a815f21b4139824b11aa03a41a040ab8de227d4314834101d2091c057848d0802182434340a987ce01543d0802d16f2122413e866b13ea222c60680a10b7a2e3415e8735038e002c4d68005190a266c21380a3014e029402387bd13f6099c1f080330c5200e44a38d650152015411b82d10f3502a614a8ad9055a1bc4689884d0d32152c0558c45068214fc0748d1b0d3e30740578def091a10045c28553136e26d44ef8c5b1af602a204ccb63025e07742e486690a1e07ac0f38e5b03f607dc1388bfb171a34946b2848904fa19ac6428999188a0f5c34a899b13ea222c60685bd022e0bc42a585cd1a3a1a7c60e89df0c5212344368d13181a16f408b8d1d0aa6381c64289f51aca205c2d58d6f1b1236740e7860318b60f1c4868d99086e10e44f580991af626d465240998b7a0f1c70389030852152404c40af990a27d44458c0d0b7a2de415e848904fa1cd4622853f0cd6071c4cd8d1b0d3e307400589ad084e1a642a5862903f61dc454081e118b61ee43b08b850b06154c14d8b0b136a35ec4ef80a8815727ec0b98998815316f415e8e07190a31142e486690a7e1bec72d8bfb1a36343c1e3869f06f2240c60e85ab1b0e0c546ce8437085210e42a489eb0133384c0558da51279011e02a810514ce011c5bd82370f35011e533836f04ce12e2017c48103f2100c6cb402d800a099c04d836f0972299c0f481dc800b099c17383db06c2099c173836f000a299c25c40058152157c3de89fb06ce02b41f380550f4227d43b6826705ce2d8c3128107005e251c1f080390f1a27640238847006600140a782690c3201bc42a82790396026401640a98abe1ef44fd8367015a0f9c02a87a113ea1db413382e716c6251c1f0803907c61e344ec8047108e100c019814f04d201bc1ab835f043e0194650829510aa033c5fc8453030d0266276826e80ab0e5c1cc8b7b015201943de89fb16ce078c12b89f500aa251c1b380af0f7a27ec1cb839916f602a40328b6710e2095c133839516c600bc4fa894700aa1db431280990282001467e8619039609bc27440af8f1a0d84056c55f0b8d026650a89fa80ab0e5c054806516ce099c3de89fb07322dec43881e304ae27d44a3836716c60dbc1da81fb079e0edc02a87bd13f60e5c1cc8b7b015201945b3825713ea13a43de89fb03c60e5c1cc8b7b015201945b381dd015e0d9c3b0826707ce21c4017825713ea251c04c83b503f607bc0fc8a4b06de2d8c1e783b7000a02b423f8d0b096e147415485c3052e0ba4323447f8c3227d4016828309da2cc425d846d08a603a43018a3719ca) (q (ReplayFast.packedGroup 6 0x14a45c740d392aa18a46978587133e160a038c0a501460d6412e814108ba0f9c1148871082204145b381cd1766034c03842f58e9e27ca038c3bf00e1050e2b0814280ef01dc4fd89f505ea27642e989fd04c20d6415f850900620f6a146c55f0eda0a321dace270e6909a615f826886431a1c4b342f593f601dc15dc9fd057e0bd2146c5310b6a0a32148c5bd078d018e6938c450b56018c0e7426f9bfa18ac30b85490c8508ce6fe862a82eb37ec315877f02ea18f20edc3c70d36091a0bac6171c4d03964978629124501de4fd89fd06b236946b38b790912311404a8033190a0f5c34a899b0cae152c6938c4d181a27d44f98bfb11160b2c29f8c3f00ee38bc4a78d1319b6346c13087c701ca2e342de823f0b5635bc0ba89f513e6039403b894f125e18a466d826113f627f41ac8c09057e0f6c1a88ccf06360c041608b7b055a076c0fd81551bb21d920bacd7b0bde173c2aa82bf1b062fc421c8a7306a205d44fb8c5b0b920924481893d1bfa18ac15d417593ea253c52c850081cb27d44f98077129e336c130826f13f501de4fe8c451ace2de4244809500661a54642899b189a30345fd82cb13ea27cc445853f052217240a089fb06b2097403b8d27171a16f411f85ab1ade0c8405280a30ac234742748c3f1b4a0f5c32b854b129e18a4689823302ea245c4fa894f13e60a444fd89fd06b2097403b83210ac230241da81fb057e0d4418d830106320b040ce8b7b01d203941d742339af617bc2e785550bb20afc6c18bf1087229cc28481c1046607ec3b88c5b0492240c49e8dfd0c56185c2a48e27064a0ef411b881d1c462c743f684f10de508ce2de8b8d0b9227d44f9888b17f632146228c0d16f2133c0bb873309761bfc40488fd0e0208cc2a48c5b127a37f431587ed1c4e1c621dac88f13ea0024314894f09d22df40ed89411b262c7c669841b13010c865b989fa82eb27ec148817516e50aee30b85491c4e0f344b38df307a5092668983c682eb27f4051856113ea0d6412e807709d205044f9894f0c5205d45aa89f482eb0afc2848351110e1fcc1b883690f5e09242c981fb076a27cc314892f0ec2079c6f18dd50d7a0a6c286817500fa366c1908be90cfa0aec52943b583c22d9c1ef83b48b2727d46964077828227f40c980770b2623b2148c9fd04ba27d44f989fb06b227dc5e9829107c227ea148c4e90ee22dcc15f85610a12169c4a785350c52191c148477f8c2e177a1e6cdfd0c560f344cb89670b1a2c741de8b61046d1dce4fe82bf0a811c661928e230e311d96274894f0bea26d43d6888f15ce1fc429b8d030d791d5e34086c08ea71ea4055c95501551d460ba8d788c9727f412e871a8a2729cc15c8aeb0c96240a164c9fb0592144a36ac9d90da91d3e4fa860312aa13a43b884ba8067122401947379c4e37ec70787358bbe247a397cad907890be61ba82f8819f125460e8bb70b3e033a32acbb90f261952395cb6907f9102620487988e33207411b83bc8e1312f44278c48801326c400446fb845608a42f589911a451bc62f5892f02951bae57581568d8f2fec20746bb9c5e265a0dac1b503651ace713881c8d4b1d9427a469d8eca1dcc50546978b7a1ce2343ce231be62b9233dc44b1a01012e1fa8d38805b012c0164039809600e2085cbfb021519c64f786428c7b0fec31e446188c22b2a32cc237077917766fd85dc8caf344c34c464387f6389c31ec3bd132e08da0adc78302b515262a489ec8c57152470a45df973627b22eecb9b1c2916b66c48d9e8af3361c4f045639b0e367a2a1c6591359002e00589ac890324ec4d643fb9cb627c2192ce5b134d08de72d8ac480df01bc1924143846e27f2064c14301910c76555831c8407120410143ed87f60fb221ac43513f515062d689fc802f005c4fe40d9871a03621dac2c5076906760ce89f6887f12b432b4393872610fa256c40f0af112861c683ff095911f608f820b053510ce49489390e8d10062a589de8763154c179433b95e6091a11bc359058e1c6c2a18ddc82f312844e284a113fa11f44fd89950d7e05e43a98527080227cc6be810d0bd60cec1d8847b04ba157c2c185dd13ee07d40a083c900a203a4070807d0a821e0411b8367025e00c405283830a1108de4fd810d0a4e08dc54b8cd6880311f44fd8527094227f40bc8395023a157c4f9825d025e08dc21989f703ea28544fb8527046e29e43a989950d7e206c40c8b5d15aa100435d4433932a10cc2ef42f585ea27f223ec4a113fa0afc17ac44704ba18aa0bcc17913f90b760938baa82f312840bc809b165505e64f9892f13221afc2f5875105ea18f432189fb13ee149c0fa814108f6286407485410d7e2bb4293875111fe158c16e878102f22cdc53a847c8c8727cc068463d894209741ac82bf0a1200c4223462b86b21036284803084db27f4136840c8a7b0b9c6fb42f593fa2644250811d01fe0bd4250811d16e50bd64fd825d025e10443cb810d13e508864fd8221140e0bec17a447d89a616021f6c47d10dd0b0e1f682c2895b0f9c70042038406365a23fc00b0a7910a655982a2807713b427484ac804b00ec01243e1885227f2100c2010e9d06e623f83e1037118963958d0e836706cc220446d95e632e423645ef9af617ba304c36f04a6331a2f7c959005a361a2e7cd7b13c227746c385551aca) (ReplayFast.packedGroup 6 0x316c6b28c85188a2de40388b330dd237cc37e89571c4620742c683bd1a26056a121c9f509d2255412186290f71090e30b8e0717e2263c6b2861513be29cc21c8a270a92389c0cf88131886124c3d689b509aa0a6a0cfce071af6240c49e8dfd163a20742c683bd046e067c2f641db805a27d44f989fd00ee00e40ed877104da27cc2b489f50ee213a412e80a117a604bc12185f7159d090e48b8465052e090c5ed426f93ea137c30185fd040a1904648426d92322f52102c9f512aa180c25d41db93fa02844fb81f70cea027c4b741d39af6349c49e86eb186506f64fa89550d0105d62e281bc81670f344b38df3016500e601c807713ea27cc5e9856901bd04461b883ec81bf191c4978c5c81a7110c6b140b39bf6255c30b8e22807327d44f98039129e039204fc107014a143a038c9f700e208f45bd809e80e304141c9403993ea01dc01689fd13e601c4059888f131e204c62184e912aa301c04c803903f6302c3408778807327dc03b898f0072185c0168d651a4e27cc2e48c85188a2de40198c4d18b6318c6708c0d17f60b2c4fa888b039e16ac6b78489012a0f5c34a899b0cae152c24a89fd00e216f45c68249121a3694059884914e616b45f884e91026301c3d689b518860f0c5818b611be637ec3158e271a260e7c4ef843912aa097459981570f8605d42b080a304ba27dc0a08d2f01a6000c53381d316cd02ce6d2802d1aca349c03b89f313ee17246428c4516f200cc6268c5b18c633846068bfb059627d444581cf0b5635bc244809507ae1a544cd86570a96125401c89fd00e216f45c68249121a35ec48182b90b5a2fc42bc843909d2263c4aa86170a9202cc4fb823d01be27d44aa84e904ba18a43dc823d025e027c0fd848d13ea2554274898f125e12fc23287c701ba184c3ac8b5d022102ce6f98d7d1bf618ac71382050ac2028c05281db03f6074434084bb0d8224bc35e88c3112a02cc456849b061a0e8a0edcdf30c2e27dc24189f513e6222c5fd81410b92316c6228c0d16661ba437e81db12ae388c40e858d1abe0ef46898b8502b508164c789f31afa37cc4fa895509d20974097817503f6302c34084bb0d7a230c4668b8f0f261d643bc8bc3119220ac4c141db9a2602da0e9c7c10de505d6097861713e627dc0a0898f13ea0764684809f0c82299c33183a1141e1ee430a822b053624f40c1895702361cd206fc0a301bd044628e81e8813f27dc0a081df03b22d9c032807902d2117a038c9f70282028433a8193020e027a01cc9fd007237cc30b89f512aa381c0168d6516f21224622809500661a54642899b13ee17246268c5b18c6338424a814100ee0f5c32b854b1a4e30344f98bfb111603946a982cb039e16ac6b784e90b7a36940888b8d049224342d68bf11a32389c0bb8d7b00e203c407a829f114617e43dc8ba90f5224cc32786510c461d6437b407193ea222c60685791206062415c89eb1bf6383c711881d0b1a0ef468980710bd9044605086750326041c04f403993ea00e431489f2807327dc2e48c85188a2de40198c4d18b6318c6708d131a3627d403b89fd0c2e25547038d270912025434a899b187e05041eb8657005a35942a58c0d13e62fec44580e5059636940318d6f007227cc4aa80e5014219d40c98107013d00e65c6817709d216f40ed8d7b0b9e17bc3dc890d0cd2240c5f882b90872289c2a48e27064a0ef411b881d1c46383c6fe893d007230ca06fcb7b16ce0e4a04fc26d013d01c649e80b70073154c30a402d93e600b430b8e071b4a27f403889f5129e38bc5bc8489188a02540198c8507ae1a544cd86571a4e3134606888b19b618a40728d1306b2274c4e68cf303a6028c05280a1171a05dc27485bd02221d3c6bd87cd057a155415f853f039e018c01c8d1b0bde27745f8843901be29cc6c181751ae1074e13083da82eb065c69e8d3f1006201c3e8832281bf27ac51386711c4e194c190402d93e62de415785bd0ac201c44fa894f1c5e01dc66d80e504c2274c4e682f517f627f405180a513ee05041028d270912311404a80330d2a32144cd8c4d181a02845c682bd13ea222c29f8c3f00c600b42e48c5b1a26346c1eb865700720d6431484e91b4a253c0ed8d7104de27f405180a513ee05041028d270912311404a80330d2a32144cd8c4d181a02845c682bd13ea222c29f8c3f07ae195c01c8da51092277c5ff8bf1087227f4050888f109227dc0a085c918b627d44a784e90c521f341ac888b171a02940518da5190a349c6228c0d057e120c1a880df0636074c3038a7302ea37cc5fa82291492364c67188f684df35ec2e785ef0aaa0afc2418d8317e2142406f8a73087209bc1e98c3287c327d427483d38b3e13c415986fd0c321bfc03a8b52840b113c23b82c71869074e4c78d3d1a7e200c159867f100e12c40e9820510c6231a17acbd30ad2191a0edcd131a4e30340ed89f4855f27cc4fa89fd00e2253c66d826106b20f6a143c4c5164904464fa89f70ea627d408889f682ef17d44da82070eca156c573411185be1394187407193e627d403b82f513ee05044c7895513fa2dcc1f082bf08b609741ac80a30ac20d4428484e906e20da40388d7d022205dc3a887770ece20cc4418885077d044658182af0c822d9c0e88111043a28640d781a9050d0abe6be8b0301a50a1e1578286877f))) (q (q (ReplayFast.packedGroup 6 0x17de0cb84588beb35ec2aa8ac68bdf2de45c685bd0c5917b62de82f6808327f405080410ba511666bd84588baf155462b43a3936a263c4098550858b07ac1d14239858a08e2043c59f0a5a021a235c46b052d08c611882b08ba727f41b78d6c83a737ec0cb862b120624f40e945cf8a3616022e2c75d0bd611ea2d5c8e7003a362c11345a78c721eda214c603136e30bc2148ba88b27306c560458d990a2fec38e44298d7210a22c2c13f1a0d15ae29085b5156108264fd85850411153e28b829686fb07fc1be453f83fa27d2295c391052d0c0e4fb86b9136e0c0c58445038ac202ba07bc75d197211b407b83ce89bf35ec2aa8aa0899f02942a341fd860a07f2104c209107910a63018771085113262b0855f1581131e4868db8896315545ff40358ed6157c5c98cd30069126e3d588d0891b238c6c2447d8bf217ec4fa8dbd13ed01c65fd8c4500e218b45898b8c80430064010446b898a12f4263444d988a2fec62c862d13ee27cc2b585cc813b178404e411591ba237c34e811485131d843aa8a2e83b7099c0ed402193ee008451b8a3b05110ba614b864705d10bde5bc8b8d0e710b6617f82f68447113416c822288bf03b418a41a780ca01e40b481a6885b2dec1e2403789ae2dec5b48b4f006d080e2028202884b157c3aa85828837087c1cb84108827081c29c864708f90d1e1a3829687db251444787ad0a721c242b343e193ee07d40a08a5e87bf07d404f409d8c5e0272121c9fb0452090a1b2c9fb08ba0d94058843487a727ec21a8301060d0f36369882112f50e8662289f718b617241d043b1882627da1d1cca108d62fa21d0c6971a1d0e4e2db89a0871b2fec5bc85bd087e27cc6708b27190a18b40688c5a870b120c0a081f501ce06b43cf430786b2175a170cc4517f6103c62689f3087e0c1c170436583d60d92170cce116a2311429f8ce10d6a11b216cc42d106a0b641708b7b1bd90dde27883b0844f27ec15f845d172e089c14c432193fa1d044a442f587fa27f2164c3950a050af64098c06855f27dc62d85c900e22c9a14fc5b70d221092148c6d10da6191a126c0950a85090e1ac82c883c727d44fb87710c0612ec26d8a8e83bf02841bb854e83bb14c428641db820a041c12641d392ae0ed206cc38d01b20414133836f14ce12e41288b7a8393299c0c9419f827a04fa0adc0a103c501c6606807113e904fe5bc8b8d052101565bc8bfb0595007e4fb81f70282007c0108935147a015206fc547014608ba06ecb790e7502ae4fa84e9129e15a46128da1015502ce6e4829a8153349c4cd8cf3092a307467084c9056501de0978dac80e327cc5fd888b0e29018e2d58d6e807308f414a402d805a27644fa80390da61b4406f89f2807300b44fa89d914d227ca016c02d007227d44a7807713e60bd466d402d93ea01c4351813f0aa600b46b28b790912311404a80330d2a32144cd8c4d18b6318c4fb85c919c212540a080391b4a253c03b89fd1c5e0f5c32b854b1a4e30344f98bfb0d22134c3148cdb0596344c031848b0b0e2d5c3e387c9039e065c6b785e11a120a5c4868561014216b45c680a90b6e223c29b4071805a35945bc8489188a02540198695190a266c6268c5b18c627dc2e48ce1092a00e46d289f5129e01dc4fe8e2f07ae195c2a58c0d13e62fec445892f0c52336c1658d1300c609846b780b3005a35944fa8c4516f200cc6268c5b18c632144fb85c919c201dc4f98c0d17f60b2c01c80631ade222c0e7894f19b6098468986290912025434a899b092a05046d289fd1c5e263c1eb86570a9602840fb83891a12378c30a89df17fe2fc421c80dd00e204bc6d64071892a2ffc4fb81411a4e35ec26c84831b0606ac53983e1032e01c206ec61501420e246d2898f1c0e185c632812f0ce236b40ee8a2681672e342de8249121a16b405480dd02b502a65f88c45049235ec48182b900e202cc6c78d911102074a038cbf11af6341c0594047861a2cea01cc03913ea27cc023877104da27cc4fa8629005a01dc4f989f5008e15a43b88bd309d200e41c2894113ea13a44c7894f13a6273448b84650f9a2d7414b87930f2202a2023c02d1aca349c03b89f3188a2de40198c4d181a2fec1658c8513ea222c29f81db0b7a2e3411f85ab1ade122404a8695133612544fe803907ae195c2a589f718b61724124890d0b5a369403885531a2602dc3e182b90c5227cc26989f509d21a442db85071a26200440286630ec21d6c3af8047111e27cc34885b7122e256c6a1848b10b217843ac850c808f2fc46fe862b0b9e10e44fa8691000627dc0a0825d129e274c5e88587008e210407481df03c215247138a1901460f7c533819f0c321f045b3407193ea27cc3148077005a27f44f989f503b60974038815b0bce1a3424540b39bfa18ac2e784390166185c2a440b3999a02ca0adc88f131e204c62184e91b5a324c2b0812e81bb179c0e440719b4a00b46b28d2700ee27cc6228b79006631346068bfb059632144fa888b0a7e076c2de8b8d047e16ac6b78c5b13ee1724124890d1af6240c15c8489012a1a544cd84950b5a2fc41eb86570a9615e421c803913fa090c274898f12aa185c3dc85490c2a24f46fe862b1c4e245c232807103f603744788b5d119e36bc5418759052e09ac35e829b0a561702038c61713ee120c6bd81410b92) (ReplayFast.packedGroup 6 0x15842928bed05aa1cba104c75d13f6149c2be82150b7616e4104831e8b1327f412983db082e028c1688b690a0b07d40528b7b15b203840f0816d1431122e4ca85270ab61b143c0897f08f605045a04007848227cc01f8007076627f4129848b188e0dbc1a8448b807e27cc12080070a0a27f4129848b0ac204ba245c9fb0d4e26543ae848b09a21cc42da86f0891727ec4ca84ab000e18a41078885110624bc2f58b3d09161a3c294450593f626544f9855b0d8a1a9c28b86f082d713a42c385d10d09001e255875d0c5227ec4ca8527096e134c2688b5d041e098c66b883d0d260a6c3ac887510fa08d43d883430c72282c0b58006848327cc23284e909561d7431489fb048203d4081868d0bca17e41bf8c55126224ac27c88830a0a05aa120c03f13f626544f984ab08ca2d7410789fd0eba18a4293824104d624bc702424193f611945ae862904c620f425b86930d7a134c2ad829b062a381433f887510fa2734120859b000e2af2282c72d11d6188227cc52709f219fc2cd85910af913e62ad86c50b1109ae4fd88850766220c4ca84ab08ca2d746b489f7041e13a431489470ab61b14353878112fe145c03e89c3134a0a6c27c826b0a0a1e8c2c387f105a21fd42d082610d1604bc5f985d08e0335944fd8a731946144e69385128d27098c6c646598c8e36ba30fc5df0bba14c61fd86b70cb1083e4e989af130500fe10789f313f6046c4fe803f05a627dc1f78a310a4a0c0c51883ef13f61a9c14d8b6b05d114964fe855d0ac2191444a836f0cfd12162db8866807f27dc01f89b6882f1c544fe421393f6268c621821287031ee45408380869b1a9c6af89a3125e17ac6f88d2f0e3e1af429885c707e2149446e850d110622143948700841f27f44f9848505a6083c2ad855d0ac2191444a836f0cfe12aa107c15905a611e44fd8a350e32046c10a83b30e2a27ec08d8215110a0ecc44184ab132a1d7431489470a4e13a423287130a0a0d342f285f906fe1b9c495820f0e4e144446b434d88ca1a9c14d85170cfe0d3405180a5082d141613587a30fe21a4c541421593f626543ae8629128e149c5e181b30c3e098c2dd85b90d7a17942fc837f126224ac2cb850511ae08541078c9d15d91c66353875d0c52251c6af89a319b624bc2f58df11a5e09841ae871f0d7a171c3dd868f110622141a88529112a1ddc5be471584a622c2349c2610a111216242855b0aba15844fe82d30c8a22541b789f3095619fe33f8296890b1a4c4bb89fd13e627ec35384ab05a618a44a38789125e0e3c24286468d27251c07289f28cff191c4d9456f8d52388a109c9f30c5227ec3ae85eb0d762ddc33f848b0a6216d41f88885110615bc10986930a4a1c042864713993a25dc3e3891c8e13368c64247019122282a35dc9f3125e18a465646a78eba160a1fccae51c460fe2348c9f3125e1bca316c9f309d21f543f083c316061bcc2db862c874f27ac5398d19074d0fe64f786bb07f11986689857288ef344c34843a795ca1adc71186ea874b27f423b815917620e9c1d289f316f63104497871b04c21d2a11fc75d0bd608fa22bc10b08ad0fe633086a707f11bfe35a86bb0d4e0ef433086171c451bde323894f09d2373c5dd46f393e62c0c6a8829a8dd71a9c33083bc8da727346a944cb9bb619f2205ce230da10de612985c706de0ecc1a842f99a26132a11fcdf1079d045e08b823f1a3a0de2162ca47058a27da0fcc40b03f20be2192ce2906491aee71486ba8da338a440e46c19c4e0c9235bce270d751ad66fe8e0e8d5337ec4ab469f9a3a1a7a330ce2f0cc10fee71783fa8d4f38bc3fb4579996e15e2351c6a70af1152e2a585788d3732dc4ee46978d4e2772256c6a713bd071e25681c68ae715cc35446918ae635c2343c79d1ae10f8e1f189fc82cb27640b24307929627f20efc1df13f90bd64ec82f483b7076c4fe4017860e27f2004c8910011004600880168d03109c32b43d793360f5c32b443f97f610fa059c0b313f50ad642f888911060ad233fc9f313f624bc4d1801e87432de41d0465f93e6134c32f433b9a4e0cea338c64718b90a7601e829c80db17640364087810e2032333c02d162627f2328c6b90e262bba327c1ff0c87256c570463d84b2097c1e5440989fe191c20443e3847a0f8a308c9fb06b20afc1838301149d069e26b8141047a2dec0d3433b86760922226c75d0899125e4c7881308ca256c14343d393f6135c22e8243169e0f4a00fc9fb0a4e0dfc6ea84968033006400f438793fa028c1c3452b96f22e3417044d98d722952204cd430f4e102213fc27f107507fe4f9875d03fd102627f852a87ef24bc2044239843a08e214ecc47088d090627c88830c2106ce2688a78835309044fb814109b22e940d481b307ee0a7231cc68f0d261c9231ac81b0f1d18be4a7862917a6191c3c4462d89a6141a089c9f7005a0504089444d8d22134c33343c597f6311460789f5047e11341c2846c834f156424180e703ea069c1e2462b96e6096c5bd4047855a011c07142eb981e16320ffc63517bd04460ff811082cb0bd407c896f01fa0bd20b1c16502c60baa07bcb8d16f2303c36385bd0d6e2edc0dc871d01ee316a311c9bf09190c4618882968c3314d4280456b8bf626fc4718945162906de0db8ce081ef2bcc07b452f8a5e15aa2fec753052d)) (q (ReplayFast.packedGroup 6 0x2de42448b8d0b7a042c335854300ca05cc0038c77190a266c34085551af627cc232802f02fa359c6ae81890c2e344c6938cf318b20c0c35c8067132208fc60785531972307417585f515ea2fc42ca85df1b0629cc2ee86b70dd6388c3548459032e2fec65a40f7932a2d746b44065800e27f415f8359005e27cc63b846500ca049c35c86fb0e9e1d745bc8489171a16f4085866b0a86321468984f31a4e15546bd8da50b1617ac4c88a4f1ace3304197815713a235745fd84b7038e03dc4cd8af504e216542fa8d8309be29cc21c82cd034e381a093c9b70d720fbc3ae892f0bd6264426c8a710e1e17a411d86bd079e2f2c3ac84d30b9d01964fe89f3005e1d3c0328991125e17ac51688ad11c61af4017874f07de1d7435c823f09a6049c32d8c9f0d5615842c083930a3637044e6831480c71dc44db86b90c061c2c27289450f7e169c4e989cd0c8e355c51280630a89042611e82c280cf27f400382bf005e019c23a89450b4e13943a984290c8e1494187831080cf00bc4db86b9060627f40038c77128a0afc2d384e90c061dc427281090c8e1c2c292807d0e2e1c4437b831d112622343eb8a4100ce24944e685d481b727dc22080db036a068a080c3590a2503862778bd9033500be07089f3005e26d4327894513fa00bc20489f7000e05b41308afd04b21e2432e81010a0905b637d861113f903860038c7713e600bc2048235000e1bec4fe802f01c20984308415988be0fda066c5a70cfd023e6f9861707f10146278861d0df900be6898051181e27f40038945057e0d642048c5b0ee605644f9816d17f6185c4978283011e05644fe800718ee10244fb8d1313e6098400b8bfb02da349c6428b790912014460786c70e42266c67985551af611fc34083590ee62e3462d85bd03722bd434b86fb08ae0afc6d281f50506359c527802f065e0cac17f85f5027a2fc421c880d0806360c53982cd1c0e05541f1408f92422a7408089d3139a023c285801d1b161174036408f9ace36940038b79190a27f463b8051181e349c24486c70e42266c67983590ee62e3420489f70b7a27cc62d81b915ea021c2fa8bf10aaa35ec23f86810d2e10e415f833903ea023c0d08d8314e60b342a48e0707f6039c11e83bd07962b6411b80cd10721adc37e85f70465021e62d89f7076e021c33041a18b2a00fc69f852d0c4905b64fe800718ee349c6428b790912014460786c70e42266c6898cf30aaa35ec23f8681081227dc1ac8773171a316c2de815913e606e457a869701ba36940fa8df3042a24bc4c881891ace17a437a85f517e20b545398d830b2a0f84159415993e6038400389fd13ee10241ac82bf067207d41308017070e122c49785eb1322229c11585eb0f8e11943ae89f708f2056464e81a1149e0bfc5a48b4b01d211ec252851b0c8d03864fb89fd000e251437d815908f210240fa8789020207840b6863d01c22d1a0b6c9f702b227f415f8359002e113c0b6817f05b22d2a028c42d13e627f4003840913ee119437d84ab128a0afc1ac8cdb0506264413087c70c8e005c64e851b149e171417e82ff02820142216c9f713e627f40038c7708ca18a415f8359067225142558713085a122c66d892f0bd603944c8844d04c2191c66789750a2e2cfa289c25317c110264f989f50956001c2898c770811144e6428b79091200cc390899b1a2627d44f9888b181a2fec16581cb02be0db434c80070aaa35ec62d89f713fa369463b8359057e349c57a869707361dcc5c6850b0b7a023c2b985f517e2159425b89fd000e31dc1ac877308ca0afc6d285551af61d74314894719b624bc2f58261199e1c646b3803f1b0629cc16a84ab0e260b744ba85170c8d12de255846509d21d74314894719b617ac5bb899104c21f1c3238d0b199e142464e851b14721b9c3ff81910d75122e0ac89ff0ddd10b64fe82ab01461c3433f439d8c0a27d21cdc94701c907762da81dc868713fc573433993fa097c5fb433581f6100a193c4ad197e1a8a174c9a30eba1954697855b0d4d08d64fe89b5102626543d689450eba13fc05c888f0786195411a83ef0ca22f2c32382e9030e0a6a18fc93d0add05f61f78d5f1346351c3ac817d0d4e08fa003c00713e60fbc4fd8995063e001c4fd89f307de046c51884650cb22f2a18fcd6908ca2d7216acdf30c2e187a166ca2713de185c29842a5807e360a0cfcaeb066a067c4814215932a1d746af8df11a8e1af4120855d19d1001e4fd800713ea27cc10a82838eba27dc0fa85eb021a122c232824101da1962120c10d13ee05044ca81a1193a270c4bf423593ee019623c815905a62b741ce839b085a2dec032817f0ab1085600389f513e627dc4fd847902b207d4232811b034203b40758658834317ac4d1875d0a4e327437385c507920684074807d094a227414b42099be61aa20d9c70101ea144a03ac03f064d018e350880505c500fe6938062800f27ec4f984ab0482001c40c8c4716ba27f43ac836f04a61bb40d94007928e27cc3148007070227ec3288303048200fc1d98588807f27ec01f89f30eba001c2f28303128e18a41c081f5091626541078d5f059a03c412084ab0a4e12dc66b89991a16134414b823513fa1ec41a1854d04a60a0c152844109561d744fd8527096e134414b89fd04a600046858995107a0dbc19c80750412) (ReplayFast.packedGroup 6 0x2fc421c811302aa243453980de82273594689800713ee17245bc8489188a02540ea8c5b171a042c54d8bdd190a338413889fd17f617bc687833513f6369402c813510922ffc12689c70d32057c07d832717e210e44c78813188626d43d683c30226243453980de82ab001c4fb85c918b631145fd89f3125e344c4a287ad07862aa409f8c0f19b618a431641139a4e001c4fb85c918b631145fd85ef1a1e27cc2de8b8d1a262de419d8197181e154c08941359aca001c4fb85c916f21224622809503aa316c5c6810b15362f746428ce104e209344e3869902be27ec00c8bfb0bde343c07d8327066a27cc0fa81411af6297c6c1856317e210e406f8a730572363c6c88aeb1b76240c440887b08da000c09f8c0f022718a434840e59aca06ca06fc01913ee0b5416681a71c0d02de5bc86c680b3016426189f280b328d44fd898f02360394621801913ee27f44f981f5028e11e4169805904a6037c1b781870b3a357c1b38dad0d7a038444784dd1ae901664fb8007028e00640fa8a5f08f2008437e8d651a262de42448c45012a0754642899b0b92316c4fe8bfb081e2a6c670827113f603944248059181e2e341d0833517fe09344e38699080236945f884390b7a26d408d89f30c2e349c19d87ad121a0f0c539846d0a9202dc03d40e580b2303c6b28d1316f212240038c45012a0754642899b13ee172462d801913fa2fec2078a9b19c209c412689c70d3227cc0fa81471b4a27ec30b8d7b14be11e451a854b00422e342de86fd07420cd46c18563008210e4072825301be151c0c38df31abe15841b385df170a171c539846d0b0a01ea072c9fd17f627cc6428da51a261724693833b12060ae42a4807b127a30cc00e8dba80f708cc35b86ff0dd6381c7118223041101664fd89f713e6251c072814708f2258c66d82610c5224bc4b6897712ea124402a80df0a8e061c6af818d0ac20d9c35e8bc30a3a381202ac0070922251c07289d30da6336c4fb801903ea1f1c27486470eb214643c0807d0ef6044c51581751686234458184d30fa2141a00cc01913ea251c09a89f2803327d44a3801919b627ca020cd7b18ae067c61e4019800e00b463b89f513e624bc00c862913f6204c4c78c43102626d4003802d13ea18b200cc00713ee00b413089f513e6068c06f8d7b109a17245bc8489188a02540ea8c5b00662a6c5ee8c8519c2222c4fe8c0d00aa073c34f824d084e0bc463b8d65183a15e44fd836f1b4a18a40a08d1301f6100c6c1856317e2159402c81f70696028403d835706be34243318de30c2a29cc1668e0703f200640aa8041035101665fd800713ea27cc6d28d7b005a21344fb85c916f21224622809503aa316c0198a9b17ba3214670888b181a01540e7869f049a109c1788c771aca30742bc8d1301f6100c6c1856317e2159413081a301be27ec4a380e5139a274c31481410c2e04fc02c83811206381c15c84830a920fec1de82370d6e08cc49e8b850b86161c37440df93fa133c06f41a3800e00b463b81a3000e27d44f9892f0c5200b44fd89b51026263c6be862c8347001c4f98c0d00aa32140168c7713f635940d1800713ea27cc0168c7713f6357c1308547030e15841b3898f0b8e35f414d8b030d7a134c26d85070fa9068e00386d31be627d46d28d7b005a21344fb85c916f21224622809503aa316c0198a9b17ba338444581cf0d3e093421382f1183a15e40c489f5128e03944e98d7b1b4a18a468980fb0806360c2b18bf105aa29cc3f387d509461b8c2e187cd05c6282a02cc00713ee17245bc8489188a02540ea8c5b00662a6c5ee824d084e3384178854b181a27d407d84031b06158c5f8856500b20b3206fc0df13f9016653982b909461b8c4818059027d0686077848502ba0ee436b848f0db9066e07786ae812327ec4308090830f27f4169841682f3182c14b4007800e05e44fa894c82db349c34b8d1315e9050e69386370cc1019e68c8a73011d01964df89450f5a0e4c2298d950ace21a408a402f8912042c3358bfb038d001e00389fd005e0d643b9406399b614fc3c4402f800e31dc031802f181227d4003806700ca2f944fe83d301722f9429c83ed097a0cc46b489930869042644787ad128a02e435c89bf0f7e13644e989cd097a0c4c3008915162a085c08f88dd11be2874151869d10d214ba033c063005e01944df80070f7e136440f8c77139a274c4c884ff0d7202e44a2888f0ad60a5c18985e30c02241448a88ad0f4a0cfc10b88dd0f0a0a8c352852e80cb001c63b800700ca27f416383590672018c0178359058e1eb44478067128a26fc27f81090825033e3d68945137e104a033c41d0a5e0cc41254065805e27cc3ae892f0bd6001c031888f00ca1ae44c88cc11755019626e81430725018e00389fd06b21dcc00389fd057e0d645bc8489171a16f4085866b0a8601940b98c77190a266c34085551af600bc4f983ef08ca019c07b8d671aba049c35c86fb0606344c6938cf318b21d746d286170bd6018c4c88a4f181e3304197832b01ba202409e80cf05d617d457a8bf10b2a10e46c18a730a920fec1de82370d6e08cc22c819717f616aa033c00713fa0afc1ac833900ce0424225822918ee019401789f306061ae41f7875d128a17ac61489910d7a0f3c269857b0ac21d6445e873d112a061a033cda51be6)))) (q (q (q (ReplayFast.packedGroup 6 0x534642801900d202740a38c0f0a56055407d84bd139a044a0aacc8516f212240038c45012a16f45c6810b0d2a266c6938c3f1ace12544fe82c706b20ce41eb814d1b4a304c6c586171af617d402a855517e22fec21c85cd007e360c539854901fa381c5138130826b27cc4fd808e82631adc37f86eb08b2388c1248ae518b208bc6f940fd94060ca2008c9fd00220e1c395406393fa018c1b9813100c627cc51a80fd0642018c4f989fd003202744fa894719b619bc30686cf0c8d04c600b89fa81fb00644db8007005a05940ac86cf0db5018e07e806313e604d44f980fd00c6006424b406393fa018c703813113e601a2098c9fb058e0d641c38339140613ea07ec9f301fa31dc4fd808e81fb36944fe8b790912001c6228095171a16f40858695003227cc09880d1190a266c6bd80631c0e00b41eb808f13f6359c2aa83591aba0e1c29584950bea2fc421c8155011e001c6b3802d0032034464285bd188a00fc07e8d0f05ee31641c286fd00f505566c18a7305aa08f401b82268073135c01c40fd9a4e03f417c41478c3218ba098c0631c0e11d44f989fd05a627f403489fb029a0d645d883870672280a07ec59f09e2070a031c06313e603f40988135803202740378c7713f501be4fd80190a7602e43d6888f13fa12f415f856706b20cc45278a6d0eb20a5c14384c500de321a098c9f3011d03f64fe814d00c603f44e6897502620d6416383870672333c0898350826327cc4fd808e8227225400c83191762280c03240fd93e6018c07e8359058e1c6c1a8856101f503f64fd808e81f7006404e853b137e01a42328159097a1b3c180806f0c1d038640985331595018e4fe801900c627cc0688c8501be16f45c6800716f2369463b82e100a3001c6228b790912025400c80d1190a2e34085869507ae35ec2aa808f1ace35741ac899b0c2e12542fa8bf1087227ac1fd83bd046e1adc68c8a271be629cc114845d1b06014403d408f803202742b4808e80cf25144fa82df0666019c31f8b5c81bf00644fd856913e602de04e808f88ca01ae14b8b5d0cb1018e0358c7700c501ae4fd89f300d300642b4806902b1019e4a285a480c70064033806b0e3627f4169835906a2001c22785551b4a27cc6bd8b790912311404a8b8d0b7a042c34a861701a201a46428d6700da05341c380a513360f5c6ae84f105c212542fa8bf100f610e46c189eb14e6289c35b86eb1c462b940318df280f7349c2ca8d1315e901ae03389f313f601a6232801912ea02742b48659052d019e4fe800713e6349c5bc8489188a02545c685bd02161a5400c883702b232140a68d13055614ac4cd83d719e6019c00b871b090e01540528569089e15546938d1315ea27f41698da51af6359c036849509e217d42ca8bf11b0610e45398a2700c6023a033c01913f615a2031c43505fa27e202cc01d0c3a04f202acd7b0aaa05b4426869a8043243425885d68033006401089f313fa01640b28085014217c2010c05918ee0082013c4d3053d0086003802113e6130c64289f70b92316c622801913fa2fec2f78d0f16f22e340858a9b19c2349c31b8489012a07545ee869f0286093421382f103ea050402a888f128a26d402c8da50aaa0f8401384ad09622fc421c80df14e6018c4fe8059057e27dc00c81f5028227cc1ac84ef169a01e418d835104c209645a7849f19b62da427681e100d2059c502406397ae081c0bb80e90566303c50c81ad036216f45bc8d13048e181c263846d07e2359a02ac0590aaa35ec00389f70b922de42448c45012a075462d8b8d02162a6c5ee802113e627f46d28019049a130c6428c7707c233845fd8d270d0230fc0b685ef1a1e050c2fa8bf10872009c6c18a7301bd009e693863706b200fc23b8d67004e08a422e80511a26065a013cd5f0566344c0cb402193e624bc4fe805913ee051c0108c1504c225143a38062804300844fe8059058e0d6420b888f0f5a251400c89fd00ce27644ba896d00b20b1c2278359067227dc0fa814713fa11e427b80e1041a01f4184807906362f5c103885d06a203a41308259004e286408f876902d2124c09840219a2627dc00c806713b207d402c89fd06b20b1c19c8007089e13dc1068e070c2e32142e48c5b188a2fec2f78d0f16f2122404a81d5171a16f40858a9b17ba338434f8c77028617d46bd8555049a109c178816d1b4a2fc421c89eb1a4e18dc0a3847900420f8437e897512ee25b44f9819708ee360c5398a2700f61adc22c86eb00aa388c6078ae5186637cc00e8229045e01ac33d406793fa27dc0a389f30032019c497883703fa1e62033c067136a27f402c82c713e60d6400c89f7128a130c04287ad074a098446881f506a203a418d83190339019e0038c4518b602dc54d89f70b9227cc1cd85ed164e2de4244809503aa2f74689815f00b215546bd8bfb049a109c17885bd171a303c4fe82c706b2369400c84c302b232141d282ab18ee0ce46878e071a4e0cec0b68653028618dc23b8df30bea137c6c1818900cd03e628e855b1785016602c80f9098627ca07cc01913fa0ff407c80fd060d016602c89f3098501666898b790912001c622809503aa09344e389f70b92316c5c6810b15362f7434c89fb00b2263c6d289fd1aca32146708bfb04e2057c2f78d0f01f60cd419381351092204c4da8bff1886) (ReplayFast.packedGroup 6 0x24f41de86a901a5037e2e4803713f6018c232892f1b4a27f42de86171be635944aa8d271af6001c5bc84bf0f8e0dec64282e100e2343c04081d280c711944c78d47021a327403140d588ca18a42748955132a149c3ae80070c6a25f44c186710cfe0a5c0a7892b126222343d48a6d0a22165c3e684c90b9501464cd805081a7388c359823681a30e5c12840a9927a01a2047c4650eba001c12e89950a4e158405280a30d2621c4135834708210216003825d070e2dcc052807b80f6001a040cd65007e360c072407b845221c4208406f944e37cc30b873680d31ad419283bd046e1b4430b8e2280cb35f4246829a80a312540db80a88073134c0894037806e27644fe80070072061c1ab8df705a6053405180a50c760b6c028840701fe1e841be84ca80a300e401b89f513fa001c0c38c7713f627cc12e82d312ea25dc4b1896d07660dbc2ce890f122e274c4e6891907220e042488b9100a2036433481e280a327d42e38d7d1a5e1af4581813509a6160c26d8bc304ea084441783be807300dc4ec8007013200dc4bb896312da00e44f989fd04ba0b4c07f866f029a01441d483ab073e0e546138c4116f627dc22380af091a27ec2b48d7d09522c6c04e875880a300e40038099006e25d44bb89f300a227dc232809d052e36c403289fa807327cc4fa802d006e25dc4ba8007013227f401c806389561d64232854f0069002e005805d8d8e020201bc007006e14f401b800700ba089415d89fa80bb00dc4fb89fd000e19a404c89f300ba0aec4fd405d8eaa157c49789450c66285c6a4874d12a21d8c09b403793fa0b4c003803701fe017420381871bee0df41ab835f0146029431d87a1009609dc13d814d1bb61df4222405d800e00dc4fe825d00ba2dcc1c38017014a0da431d806280cb001c4fe825d002e0da41c38b73014a18ec031c04b000e03fc22d814d1762376c238405d93e600dc4fd800701fe28d44fe825d0132046c02e83a907560e7c1ca842f16f6309c620898f03b227dc6be81fb136e261424686cd0eb236d202ec98f023611940288a8713ed014600389fd01fe05346ed804b05a609746de820309ee07ac069404b800e09741f2804a8073001c3a7866913ed00de4fe8007006e37dc2b0818706ce31dc4f989fb131e171c4fa8947125e12fc4fa80070e9e1f544fb8669004e34ba01bc9f313fa001c12e874f13ee00dc5b98387014a070201bc9f3005a27ec00389910132006201ac5eb125e18a42268baa80331d744fa84ab0eb2160c0868955125e18a423286710702327428b86f0800f018c130800713fa094c0168945003227cc0428789060a0bd200cc06313fa094c01b87ad003215ac4df894504c214ec19f888f09ba00d4070806f013a27ca01ac06313fa094c01b80b904c2006401c83dd0866276412b8034807327f401c89fb058e001c227806304b2097c0a9825304c2251401b833f09ba223c05c87ad005a296c00c89f3028e02740428b6901fa12f44bb89cd07da019402e81950ac216642ab83b08073018c4fe825304c2251401b833f09ba223c00c853b0f5a15ac4df860b0926217440a89f319321e2201bc9fd006e001c0318253005a0594130808513e500de06f855500d22de42448007188a02542de8b8d02161a546bd806313fa094c4a2802d1a4e097c6d28261006e03444f98c8519b6023c4cd83d7181e14ac6b38155187e05b424a803f0bea137c6c1843914e60b3416a8e07048600e201bc0df0aaa01a45bc8489000e311404a85bd171a042c34a8d7b00c627f4129802d1a4e09646d289f30986023c642852b1ace266c1eb8051187e05b424a8e070bea2fc421c80d509e201ec6c18a7305aa090c01b40d593fa037c003806900c6094c4f984c3128a09846d285bd190a336c29580511c0e349c5bc8489188a02545c6810b0d2a266c0478d67092a17d41eb8d7b0aaa30fc0b68bf10872296c2ec822705320b5415b8a73078a0a92034c0fb0aaa001c22789fd05a6018c12c825f02a62de42448c45012a16f45c6810b0d2a35ec1298945005a296c6d282610c2e04c406889f3190a01a466d899b07ae359c0a38c0f0a56357407e829502aa125470380d5007e17d46f984df1b0606241d3413193fa006407d8555000e113c169806304b2097c0a98b790912311404a85bd171a042c34a8d7b04a625146938a5b1b4a098430b89f300d2130c66d8d670bb201b46eb8c85181e14ac09e84f113360f5c61f849502da17d45fd8bf100f610e46c18a730a92051c07e8e071852289c20c8130828f27f400987cf0146091417f870681f727ec04789f280c7018c0b489fd01420d3a031c1690032018c4f9809d18ee03ec0ac806e80c72de42448007188a02542de8b8d02161a540b48da500c600646bd855501a2321463b801713e6266c1eb8159028e359c607852b1aba055424a803f158e137c6c1843914e603ec0b4817513fa0afc1ac83870672057a0bac00718ee00b20b4c9fb13e6023a0afc2cd05aa00e47034159811e27ca089c5b70b01034600c80d113e503ee0898c7701f505562de8b8d1b162de45fd85cc822727ec089413593ea251c2e3862910d9044e4f9808e81f703ec4fe811306b20b1c206871a8227006407d89fb13b2089207dca3513fa018c09a8359058e1c6c1c383510ac227f416383590672001c4f984650b7a)) (q (ReplayFast.packedGroup 6 0x343c5f8803f1a32360c3608a73077a2b94069408393fa001c12e801706d20dc415f835906722dcc22d80ff04b618ac6468ad701c60f941f58ddb0cfa02c422a84690eea0bbc115816f0461011e02a8007010227f45b9856104ba0afc1ac8509072626dc02289f5131e15a404189fd057e001c1ac833916e6097412d862b191a2b5c1f5804708ca27ca041c9f300ca171c4428833110604545c7408180aa27ec4f980758ad202da014c007005201d40148055006e276444d4075857627ea02cc60d097225142468c291b9500a602289f5005201640038cf901fe27f412e802e80b301644fe402f87be03841e54029806e01544db8007005200bc365806b057627ea035c00713fa2d6412e8936805f00a40a0804513ea001c67a89fc8053001c04182bb16f20114607800b171a27d42de802f190a266c34080830aaa37cc0a080370c2e015400380ff1af627f46d2825d0406116c15f83591bb627cc5fd802913fa001c02289f513e60f7c01b8055010201aa014cd670bb235740c4802913fa1764029813d02e2358a014c075000e27f40a089f501fe18ac1ff83850b2600a406540758b1a381c24a89eb0bea2fc468c86c1077a08dc35984651c46049c57285cd00e9020e01b805513f61d1402289f5006e27ec02a800713fa0f7c4f9806b010315a4003809d08ca245c3268b5d1b5d01ae4f9800707be15a44c789b713ce1b6c40c86cd0c99015602289f500aa01ac00389fd057627ec33789f3128a05941ec829105ad01ae022800713ee01544fa814119ea27f202cc00701fe05046ed81f50a1e080c1ef80a3010101564fb804513ea001c4fe820304ba050407f80a905760e1c1ef8ddb011e2de40228c0f001601740ea89f70b9216f44fa8b8d18b6115c5ee86811a4e001c05482bb190a338461f805513fa01ac7038bfb03ea050407f81e106b20afc2aa861713e636941f080371af637cc0c489eb00b201144fe800701520aec0358e070c2e2de4607800b00ba07544fb85c90b7a27d45c68c5b08ae2f743408d27190a338461f80551b4a37cc0c489eb17f615544f9803703ea35ec6898af5010e17d45f88d190d8208546af83bd188a0e84123823708ee02b202ccd67010612542fa8bf11a321b041de82370d66388c5728a731b0600fc1d0880d03021bec02c40ad94ca1aca054c007008a27d44fe89f713e633c40a084c904ba07d407f89fb0b0602a4056811d01c20f6c641812f06c6033415481ed04e60512066c9fb128a00dc4c7892f0c660f644ec87c709d635dc5ae85e10bb6052a056c583131e001c12e8d7d128a34bc056812f08ca00c42c1898f000e09741ec8d5f13b234bc3e386bd0f7613ac16b8508815335944fd8617000e01144fa89fd13ee27cc6788141099203fc12e8da516f2303c005805d03aa17242de8b8d18b6115c5ee868103ea35ec64283df0a1e33845fd80a3092a152c054804513ea27ec01b8282815331141d0803f1b0616b45f8843900d6381c4f580a901c20512054cd65007e35ec6c185ad17e227ec2c180370b7a2e344fb85c918b6349c5bc8df31a32357c30a824714e6240c054406b800e27d407f89f703ea143c051814103c20f7c5a683ff070a039c6008cdd02ce227c47b821914410116035800713fa09741348017112a27cc0228bd30a0214d4232867e808b011401689fd00d6001c15d8269057e0d6419c825d002e2dcc4f98c4516f2122404a8b8d0b7a042c642869507ae266c1b48371070e369407f86170aaa349c6bd89f718b60f842e481411b7a33c40388ddb05c2343c61f816d028618dc2fa8bf1087203344fb81f5000e097464680e707ca0b12066ce0713d6023c6f980370c2e35ec68c86c1077a08dc3598de31c460acc5728a731b061a1c6898196811f0214040c87100960d92022c06b12aa001c4fe82bb04ba0afc1ac8017070e0ce42748045010208a422e88711a2a08840b1817f16ce0a543b4834101ca07ec07484bb13e50206003806b13fa2dcc2b0825d002e225413489f30bd61d744c8803508ca14840c880cd0d8a1b9a022c00700d627f42748b730ac2097400b889506b2255429389f30eba023c1f38229010a01145f085cb0c821ffc040408f93e6018a040c6650d7901ae03589fb01fa00dc4f984ab13f6119407b8141006e27cc255875d000e27f412e806b07ce27ec4a6862908ca2d7406a8907139a020467c8ac106fe037a040c9fb006e26544f984ab08ca2d7410786290eba001c4fe825d0a4e25541c0808f020a037c1ed812f18ea13e4040408f93e62554314838113f600dc4ca84ab08ca2d74107800713fa0974293806b011e0f6c3c3812f010231d207bc0f713ed03f6016800701fe27f412e80e101c903ee4fb81411b4d03964f980070942119407289f308ca001c07f8955028213246788cf916f6332c1ec87c70c9103964fb84e517a617f2070c41b000d037e25589fb16ba1d744ca85270ac22dec349800104d60a5a040c68304c618e2035c9fb13e611940408569013a01aa040cb79091200dc4fd89f300c631141268095005a24bc6af898f000e27f412e8da50b7a185c6f98d651a4e35ec4fb8c5b07c207542e4814119e22e1415984c90b06344c27e89c706c6274421d8d5d171a06240858a9b17ba33cc60e8ac717e2177c06f89d9190a0b840388d0f0102065c2ee89030d82) (ReplayFast.packedGroup 6 0x101c07f89fb00020f9c12a89fd1c0203841cc89f316f6143c0fa807513ed00664fd80290016001c4fb814100360062014c0070002002c4fe80d90155006e4fe81c90679006600c8c8516f200cc244836d181a01740ea899b01ba27d44fb89f31116072c17886170b7a2e3462d8d65000e0004005884d1af627f46d280d91c0e2fec406869f005230746c1854b0b5a2fc421c89eb003607ec3b38777013e18a4703803713ee05044fa895513f6002c369802b000e245c4fa8955138625a44b58daf09221d643268045009a1dec515402b805606ac50c80e917a21f7446b8b430fb21fa413c402b806e27d444584e913ee17244aa8c0d1aca27ec6bd80070c52245c23287b9170a29cc5138069127a240c015897309222d72015c46518b627ec6d78241188a344c09f401b800e002c00089fb13ea13a44f989fd003203646d28c85037a006c1368614803727d427481bd1816381c30b884d1aca316c4fb85c911162de40198c0d01ba072c5c685bd17f62034014805d03aa266c34f8c1d1af6360c2d6848906da0bc42a58bf1087227ac01b89fb131e25540038a73144e01a43698629122e274c1368465127a1f344a08b5d120636bc30987590a3a07a46898883027e29341918c4514ae1fa421186ba803332145bc803309120db4606805d03aa266c06e89f513ee27cc44581cb05e216f45c6814118b635944fd8001000e002c12a884d1af627f46d280d917f6203434f8029183a360c2a585ad17e210e401581fb013e00640d5801b143236ac06b8c4716c603445bd40199c0e185c4f589f5111627ec01b898f09d227dc2e48c5b12aa30346b28d7b125e18a449387b91a261f1c5c2801914e63114513858500d100ae4fe836f006e27d44aa800704aa00ac4fa84e91816354c01b898f12aa001c497862908ca19c44938941149a2d742ad86350fc61f546bf859710e60162015c68914ae1b6c623810d0b3a01aa00dc023003627dc003861b0b7e01e406b8871052a0e0c12840018016000463b89fa8003002c01582e7000200dc0038255131e01041c489f5135615444f98955095e27dc4e1814103ee13a42e884bb0e861cfc132402b805631dc005402b8002001c0158b1313f900ae4fe89f5005600dc00089fb13e6001c0058255014224dc5ad8047040a07ec675809f020a0c1a023c4e70fce36bc262402b93ee00044fe81f7000e028433a809f060d0006015800b0002010463b89fa8083001c02189f28057002c63b802b13f601d44f9402b801631dc000800b13f627cc4c78d7d13ee07d40a083e1000e03fc12a89fd04060f7c0f084c9125e332c6ed8cf103d6228c051858300561af4697873106c6342c20b8281050a0b4411583d5104e348a000c00b18ee00042af89f50eda002c17384e912aa001c12a89fb131e27f45b1812f02f627cc6be878c8003002c02080010ad2019a020cc7713f500060058c77000100a66898334800300dc4fd898f13ea13a4003800b04aa27f41b7802900aa27cc00085610ab62a342ce8b63025e299c5ac8ceb18161d6436b8daf0f261b643f1818308620ee42d4400193f6263c4f98d7d13ea222c02a8da51be635ec6428b790b7a2e34085848906da19ac0ea899b181a00a417082f11aca002c42689f70b92316c622835b1a1e1a7c60e854b0312001c4fe84e912aa0954023806b03f6027c0208641020a299c3dc85d316f6105c35e800106ce171c07c8b0305360e7426985ff053e0a5c3ea8390808300dc4fd8d6513ee05042e48c5b190a16f45c686171be635ec5bc81e117f61d8408b85830b2a344c6c183c70b5a010448185df0572177436083bd1abe08dc30a8062808f00dc4c789f509d22554248804712fd01ae4fe89f509d2302c0de81a100b20a6c623837880c70c7c3594055801627f41b7800713f6263c4fa84e912aa09544e189f31afa01543208107020a299c3dc85d316f6105c2ce86bd17c60d9c03e85c70a1a0a6c3ed802680ab27cc4fd89f7028227d4274895500aa15843c38c0b09761d6445d806280ab27cc4fd805512d6270c4fe898f1afa001c4fa84e912aa002c5b58d5f125e1af425f87e30f8e1d5c2d781fb19d601f40ae809f01462f8c57f405593e627ec4fb814113ea13a44aa849100d615843ac87870f26015425d406b93ea27cc24889fb131e35f427489550016011c01b89f313f6263c6be89c313ee050402240638f262e3a02cc9f509d2255460581bd0eae068435e87e3053617041c88daf0259015645d8b8e808f311c40d881916ba105c54f839109a20d9c3dc87d5053e377a022c9f50922263c4aa80070c522dac6bf8daf052e146444e8b0300fa05aa014c9fb13ea018c4f9400b801600a408e80550d9601144fa89b70ed6157c00389fd04ba128402c40298016001c02289f501fe27f412e8029045211741c3845b057e0d6400b8b73010a1dd419c8369065a0bec6688df9176605246ed402980aa27ec03a89f2801700dc02a89b7000e002c01486cb00d60aec4fd4029801601144fa8007162627f2005c00b00aa00dc00382bb0e8a27ea005c04513ea015401b800713fa09740408b730ac20afc1ac85090726011c04189f31b4a37cc2aa8d7b16f2002c363805d005205cc642899b0d02359c6ae81890c2e381c4f58b8d18b216f422b89451852119457c812719c2311424a87390bea))) (q (q (ReplayFast.packedGroup 6 0xb4c01489fb000e002c0a68001001e004c00c839f08de24244c78add1a2227cc409891b1222357c088802d0e920dd424e89f703f62b4c56183b3016500660078013000e002c0008019001e004c06080bf017a02ec017802913f6001c0a6800104c207c46fc8031007a02942b080a303c233444f98761131e160c697836306e20d42018c00f002602ec05e8007017e07c4488802f005227ec0a6800104c237340ec89f3084a011200cc9f5005a1d244fb8c370fc1003e51a802f005227ec003800b029a00041308019000e0f94017826107e629ec00783a916f637dc0034019805a1eb4447894500960e541cf83a9075602e44ad8b7b1b9a00644df80af0232156c645401993ee155c00c89f2802700bc003800b04c2011c009802d0062017402781e717d230e46ad404f829a07940f78c391ab6013a02ec0130062001c01789f513ee05343c3805c8063004c005802d008e00bc0008007029a098401e803103c207ec02f835f06ae075c4fb805c80bf002c0098417005901764fa891b157613a2027ca090cfa1122018c1e717d230e42534013808e00bc0a6800104c2223c02780310c8a0d24044835f0025013e0238007029a00bc6ed8c3904c20d441b48d630cfa2fa42244047808e27dc51a800713e600044df802f005227ec0a682611026263c0278395073e0ea41d58b7b1b9a02bc5ca806509ba2c32027c14d05b5011e0058443005227ec003814d00020984233898f087a204c1ca83a907562dec6e68b95008e00b46fb8006808f0534003872309921d844f985831a5d01164fd8813131e3224210403993e60a24331402f805e002c00380ff1bee00b201ac9f50faa1f9c3f287b9004e1f12017c001136a00a44fd800b000e27cc07f89f5005a00d401784d3053e1f5201ac00b000e03fc0c3802c805f001c4f985610766171c07f89f5020a041c24c898f060a00bc00389f301fe1d3a017c9f713e600bc081892f0de500be14d8067071e35f2014c007001605340008261058e26d41ac844f0052041408380ff13ea00b40ad80350ac2028c5bd81cd03a20d4431d82391422087410d804f112a1ebc0ee88d31a2e238c50e86bd00061ccc28682990ee201f401781a4806b001c005802901fe00b41ac80468053001c01483a907562dec325402998ee001c005802d009600041638359111e05345d8844f08b6098401a8a35005200040038945008a0ebc04c8039029a32f45d840398eb200dc087846b0aed00a650e84dd0c960d4401e85611bb616cc01481e113e61d842c188310071011626680068087287400088d91bb22b8a01ac945099a1082009c1f11bc1003e082800f002633ea017c06100be288a015c9fd01360d8443f401b8276006a014c097016a011200cc755128a00043d6855f111e1e2c2e38d2f131d002e003800b0ac200d44fd80290032002c2b0800713fa09743f58028803300bc07f8018805300d44fd800b0ac200ac00080070abe1574447801901fe00a4287855703f627dc58789bf0a76107438286010bf6118201ac00b0ac22dcc003400b93fa001c005801909420172005c04313fa001c01a825d0056000402e8019001627dc28f841d111e033a02ec001008626d43d688130786268c4f986a7125e13f2021c019000200ac4fe8007006a27ec1ac8043021227dc6de817f030227cc37d82bf05d9010e00089fd000e27ec12e838706b20534227864b058e02941a8863b063210f201ac001037627ec01a86bf0002001c14e86d4806b000401a89fb037500de000888f00b900d60008007007a192a015c06b005605340038001006a00642648aa4806b27cc035802b000e010c000803500c60064164834c806b27cc3ae806b0056010c00089fb0bd6018c57b8037112a077401a406b800e010c4fa80ff00560b2400089f300d61584325855713f627dc20e82e880d7001c4fa802b008603fc16489f3125e17ac3ae814d1bb6095403585271346229c115879513fa357c0ff82e902fa1af415b836313ee366c2e5828503ea1d241f4847301b501ae63b89fa808731dc02189f280d300042af876e808727ec00380430031019e28a800080c727f40038b130031017600080f5033500ae63b802b0031016631b884d0b29015613086c907b501363e487c7122e1382023c26700fd01160458a08804327ec6b38595004100ce4fa8629128e0e0200fcbff031e16b200dc1330531006600f89fb0002006c4fa841d128e00644f9401b8036007e4fa8c770002169c1a1401b93f627f44fa8001000e26d44ca8813003627dc00089fb102606ec00389f5003e0114109401f8b4e0d0c000401b857a25fc01989190dbe1b9437086c307e2006c3ac80911bd627ca00dc6e10dca1b7c00089fb10262654293800704ba27d41f882dd07ce27cc2bf837f003e15c400d404593fa076c260404183f62aba012c9f7000e039c1e08024806f001c4f9822907ce27f4080892f096500ce0008007120e301a017c001011a10da015c0070052101c12a800113f6204c4ca89b501fe27f45f2897f037627dc0a781f5158202940518cd1042a27ca014c001136a27ec05c8642803727ec00080391b36124c13f40198bd6268c4fa892f0c5211341c0814a8017001c67c80ff005d001632383d880030064000800b006e001c00289f718ee1d144fd4019801631dc003800b0032) (ReplayFast.packedGroup 6 0x316c2de800b000e2de40384017802e27f4000802713f60d6415f800704ba096c1a8844718ee0c0460d8dbf16f6003c527815101c608ac2b5804707d6014c01540178002009c4fd89fd057e005c001800113fa009c4fd8359000e09741a8844706020b045bd82ad0c8e20840264017800227f401389fb000e097402b8301002d015e000862313fa009c4fd8359057e293c160822b0b62114c029c8e10d7a27f4000802713f60d6444782bf000e150422380a716f60e4c0c282ad143a138c235402993fa000c0298b8d001631140038b7917f6103c00c830b059630345898057005227ea02bcb8d04d2001a02ac001136a168a029c00b188a2de42de843e8007000c4fe404f84c209545aa404393e62afc314801500cd00d601e8c84803f007c25889fa806706241388400805f359c4fd8555080100ae1dd82b08027004c4fa89f3000e130c0158007175a27f2009c9f3125e001c31489fd0136004a016c9f317f60c5c13e89f511163034165830b055d009e016804f000e009c07f89f512aa003c4f9830510262fd44da87ad111e0f0c019803500862b2c50e860b02ba343458a402d809e001c01380ff13ea255400789f3060a2fd40a780ef068a2f4433181fb037e34242b0802d009e26d4003802701fe27d43d689f3060a198c3af8ba712aa0d14149802f0eb614a44698bf5029e07ec5e880e908c615b2016c88f0b6e00cc01a853702f1009e4f9804f17ea053c1d1802d004e014c4fe402793e600b426980f301e2013c5fa814f074613742db80270ac22a2c6538730804f00b426e804f07462fd40a789f3111e03cc078881319d6374460589f5001e1de401387d51b5d014e1fe8193014209bc4fb402d80aa27cc40989b5131e1eb4029805713fa028c05283c3053635f403d802c80af204c02a898f000e27f45b9825d00ed0156003804f13e6179c4718ba7136a01543b08945162a0714497891910b50156003804f11c60e8c4da87ad08fa251446d4053800e09744fe404f800627f2024c00b0ccd011e07580ed13d100be07880ef0569008e01780230d81005656f80148027004c003404580160e82012c02513e900360a0800c80870e044fa404193b234aa01cc059007d00ce06280c70eb227d427180c3153e00d4313401d803a0a12017c02f077900c60058c4516f2122404a402f804608da014c3a30001008e00189fc803b08ac6544019803a00ac00e801913b227f45d689f5111627ca00ec9fd004627cc554888b13ea001c0148001003a31dc016c9fb131e310a011c00113e62bcc65c89fd004631dc014402393f6124c01140298032001c48c890f122e27cc49780010f5a222c4fa8c1f18421ab45798cb9136a27344e989fd111e1e940148c1f184227cc35686b1000213d401140299552010c3da824f0942261c6824023800226d43d689f3111627d4003801d09a9006600c89f5111627ca00cc019000e27cc4a28a9d04c227f41b0809b07b500664fe8019003a2714000401d84ba311c6108c1f0272014c6c5801d102627ec1ac845b002e01b41b884551ac500666c5801d003200044fe8003180e2e9c4c989fb06b20afc0364019804627f40018018804727dc02b89fc8033066419b8bac802b198c3b0803900820782007c00b0059003607f83d11671000e4f9800d001e000c04d8055125e25143a3400f801e27ca009c94f00aa2482007c00d125e000c59689f514ee003c130894f1241003e1698d290005003600182d31bfd000e00689f513e618a4003800f13f6133451a8007000200344fa800f13f6002c01686f90026000c4f989b500ce040c49786f2800728d4003800f13f600544f9800b001a00b437c8001029a26d41ac844f058e27d412e80030b6e01a426d802713ca2abc29b812100fa07ec4fb87cf013e15d431d8019153e244c339849a8033198c3b081e1020a2d9c122821d045a0124011818a802b1584325401383ba1584325400f93e6004c0518561000200f408d898f001a27d40a68007146a003c5578583002a07ec3bb87670ec21d7c11581e116ce087410f885108562a4a00ac013014a001c0518561000200f4005800d005a27d40a68a35155e160c0fd876103c20414147400f802a00044da800d13ea003c00c810300cd0066019829a802b002c51a800d005a004c4fa85610236263c000852310ca077437c8c75030d004e005800d005a37dc003400f925e2d8459b400d801e0004009800d103e182c5c189fb04560d64167400d8026028c1558015001a001c007801913ee016c4f986310052031426882e48053004c1558015001a001c051801913ee016c4f9863101fe0a5c5ba81610b1d006600980a3055600540068001136a001c07f814d0a7602bc01480130146053451a800701fe02bc00c4029898a0a5c30087030252016a00cc00109c62c32009c01913f6046c51a8001002614ec4da800701fe05343d6888f10ba00a42498b0f0a060e4a014c56b000100660008359058e0534003825d06720d4431d83191761004e4a28007029a27dc2648001136a1eb4334801313e633c400c89fb131e046c1e185831a5d004e4fb8007040611e4169800104ba223c3d681f501fe05340078b55067e047c276803b08420ebc50e80e9024a286409181f3033a0f2404981af06360fc461c8353002627ea00cc0070c12004e05281c0801f)) (q (ReplayFast.packedGroup 5 0x97400d83551be6251405c800b188a00c4240801703aa00a44fb85c917ba109c32b8d2701ce0ffc00680151ace303c62d85bd0c2e2de40958beb00760cfc3e3891b1212344c6d2801d000e0004006801513f626d427582a7007a111a00ecc851b7a143c024801919c201443b08561171a00dc5fd865f008a092401c802f05e62434039801f0312315c2ee80230d5224f43e1838502ad006e00489f501fe001a007c001001a005463b89fa801b00244fa801713ee001c000800d029e2a9c4b08b39158203fc0fa8761121e245c48c890713fa09741ef80a3001e30b40738025094213b4025833f05160b141ab82a106d60d4400d8001004d006e4fd823908a2298c064830d1a160072007c001001e009c63b89fa801f001c483890f001a2a9c00489f5029e005c4fb8b39000224646ec89fd04ba245c0f381eb0ec207d426489b5067e082c01383ad09ba1af414d89fb01d204943dd82b70406176415f8a19003631fa006c001001e003463b89fa801b005c4fb800913ea0004003800d03d607d407f800f13f626d43d6888f121e27f448b87ef04ba0d64276803b075a03a409182bf080a0fd41a8836901f5000e001806e805b000c1e6402380060ed200ac003174d00460018040801f000c5fa4009801227cc31480f101ea040c34840098012005400740098022005c4fb89f30c5224bc0298141000e33c42648dd50012005c1004009802a000400489470f5a223c27481dd0fe2324c50e824f0ffa01546828cd30cf22a1200acc77008d0046023801713ee0504027800b0b92316c6228001136a001c5fd801500ae03fc2648043002217bc0ee89fd1a1e22541ac803509690056703800b188a00c4240801703aa00a44fb85c917ba109c689869900a637cc0268d670c2e2de401189eb005a00044da800b188a00c4240801703aa00a44fb85c917ba109c34c89f30c52014c6f9804d1ace050400380ff0992010c00a80110be62e341c68da5006500b60168271066a00bc00f841e804700044da801713ee0504003802301fe1324021801103ba223a011c047009e003c0ef804d1ace002c018801703aa00a44fb85c917ba344c6228b79005a09c419a801f181a2fec0298df3003236945f8802280af2fec00c800b002e27dc2e48c5b0b7a31145bc8c0d001e10540ef8b8c8023011c027800100220a32011c029001627dc2e48c5b188a17bc5938d13066a00044da86171c0e329468c802308162b940398709027d014e0298c77008d014e00089b5001e1eb44aa80531426236433b866d114222941ae4053800e003c25089fc809f001c0278000809b00040134047800227ec013402b802e) (ReplayFast.packedGroup 3 0x989c50002003400a89fb18ee003c7038001001a00546b38009181e27d40058c450062120400b81d5005227dc2e48bdd084e316c2de89b5000e2de432b89fd040e380c35e8003128a0004006801513f626d4003802d007a27cc22380110009000e6428dbd16260f7c0158019028233843b08b8d17f6343c2648ac1092a092408b803f014600bc486801f000627ec1ac800704ba00244fa801713ee0f9c114845d19f205142e584510715000e6f9841f0006359c00b8c5b001631144fb85c90012303c2de801916f209246d280728007000c010837718ad003e00489f5002e27dc0fa800913ea001c000800f13fa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808a40400900000000000a000000004000000008020000820100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808a40400900000000000a000000004000000008020000820100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808a40400900000000000a000000004000000008020000820100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 53, 59, 77, 87, 122, 157, 159, 204, 207, 218, 226, 229, 231, 235, 243] 0x808a40400900000000000a000000004000000008020000820100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
